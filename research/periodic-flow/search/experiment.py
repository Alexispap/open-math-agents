"""Reproducible, parity-restricted integer search. Run in this directory."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from fractions import Fraction
import csv, subprocess, sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
for d in (here, here.parent, here.parent/'src', here.parents[1]/'direct3'/'src'):
    if (d/'point.py').exists():
        sys.path.insert(0,str(d))
        break
import point

def dot(a,b):
    return sum(i*j for i,j in zip(a,b))

def real(p,mask):
    return bool(sum(c*((mask>>i)&1) for i,c in enumerate(p))%2)

def span(m):
    for (x,y,z),(a,b,c),(r,s,t) in combinations(m,3):
        if x*(b*t-c*s)-y*(a*t-c*r)+z*(a*s-b*r): return True
    return False

def input_array(n,mask,waves):
    a={}
    for x,y,z,i,j,k in waves:
        p=(x,y,z)
        r=(i*n,j*n,k*n)
        zero=(0,0,0)
        a[p]=r+zero if real(p,mask) else zero+r
        a[(-x,-y,-z)]=r+zero if real(p,mask) else zero+tuple(-v for v in r)
    return a

class Fast:
    def __init__(self):
        self.p=subprocess.Popen(['./fast'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def __call__(self,n,L,A,mask,waves):
        encoded=' '.join(str(x) for w in waves for x in w)
        print(n,L,A,mask,len(waves),encoded,file=self.p.stdin)
        line=self.p.stdout.readline().strip()
        if line=='fallback':
            # Reference arithmetic for exceptional cases. Clip diagnostics are
            # conservative: a value exactly equal to the cap is flagged too.
            a=input_array(n,mask,waves)
            point.check(a,point.width(n),n,A)
            u={p:tuple(x*n*n for x in v) for p,v in a.items()}
            energy=lambda: sum(x*x for v in u.values() for x in v)
            e0=eMax=energy()
            clip=False
            for _ in range(n):
                u=point.step(u,point.width(n),L*n,n**3,n**15)
                clip |= any(abs(x)==n**15 for v in u.values() for x in v)
                eMax=max(eMax,energy())
            return sum(v[0] for v in u.values()),n**3,energy()/e0,eMax/e0,int(clip),'python'
        a,b,c,d=line.split()
        return int(a),int(b),float(c),float(d),0,'cpp'
    def close(self):
        self.p.stdin.close()
        assert self.p.wait()==0

def generate(family,rand):
    pos=[p for p in product((-1,0,1),repeat=3) if p>(0,0,0)]
    vec=pos+[tuple(-x for x in v) for v in pos]
    while True:
        mask=rand.randint(1,7)
        count=rand.choice([3,3,4,4,5])
        ks=sorted(rand.sample(pos,count))
        if not span(ks): continue
        vectors=[]
        for p in ks:
            options=[v for v in vec if dot(p,v)==0 and (family=='open' or v[0]==0 or (family=='node' and not real(p,mask)))]
            if not options: break
            vectors.append(rand.choice(options))
        if len(vectors)<count:continue
        if family!='pressure' and not span(vectors):continue
        if family=='pressure' and not any(p[0] and real(p,mask) for p in ks):continue
        costs=[sum(map(abs,v)) for v in vectors]
        amps=[rand.randint(2,7) for _ in ks]
        total=dot(costs,amps)
        while total<48:
            i=rand.randrange(count)
            amps[i]+=1
            total+=costs[i]
        if total!=48 or max(c*a for c,a in zip(costs,amps))>25: continue
        return mask,tuple(p+tuple(a*x for x in v) for p,v,a in zip(ks,vectors,amps))

def main():
    rand=Random(1536857)
    engine=Fast()
    with open('trials.csv','w',newline='') as f,open('seeds.csv','w',newline='') as g:
        out=csv.writer(f,lineterminator='\n')
        src=csv.writer(g,lineterminator='\n')
        out.writerow(['id','A','L','N','K','numerator','denominator','value','energy_ratio','max_energy_ratio','cap_hit','evaluator'])
        src.writerow(['id','family','mask','initial','waves'])
        seeds={}
        def evaluate(i,n,L=16,A=96):
            mask,waves=seeds[i]
            w,q,e,m,c,code=engine(n,L,A,mask,waves)
            out.writerow([i,A,L,n,point.width(n),w,q,w/q,e,m,c,code])
            return abs(w/q) if not c and m<1.005 else 0
        # Maximize the measured component at a common observation time,
        # not over arbitrary changes of initial amplitude.
        finalists=[]
        for family in ('pressure','node','open'):
            ids=[]
            unique=set()
            while len(ids)<4096:
                trial=generate(family,rand)
                if trial in unique:continue
                unique.add(trial)
                mask,waves=trial
                index=len(seeds)
                ids.append(index)
                seeds[index]=trial
                start=sum(2*w[3] for w in waves if real(w[:3],mask))
                src.writerow([index,family,mask,start,' '.join(str(x) for w in waves for x in w)])
            g.flush()
            scores={i:evaluate(i,125) for i in ids}
            print(family,'125',max(scores.values()),flush=True)
            for n,count in ((343,128),(729,12),(1331,2)):
                ids=sorted(ids,key=scores.get,reverse=True)[:count]
                observed={i:evaluate(i,n) for i in ids}
                # Prefer results stable on the two most recent spatial cutoffs.
                scores={i:min(observed[i],scores[i]) for i in ids}
                print(family,n,sorted(observed.items(),key=lambda z:-z[1])[:3],flush=True)
                f.flush()
            winner=max(ids,key=scores.get)
            finalists.append(winner)
            for n in (27,64,216,512): evaluate(winner,n)
            f.flush()
            print('finalist',winner,seeds[winner],flush=True)
        for i in finalists:
            print('finer',i,2197,evaluate(i,2197),flush=True)
            f.flush()
    engine.close()

if __name__=='__main__':main()
