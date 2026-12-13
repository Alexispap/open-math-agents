"""Look for persistent large N * abs(gap) with mean correction e_2/N.
All initial modes are odd, making the unperturbed readout exactly zero.
"""
from csv import writer
from fractions import Fraction
from random import Random
from itertools import product
from subprocess import Popen, PIPE
from experiment import dot, span, input_array, point

DIRECTIONS=list(product((-1,0,1),repeat=3))
P=[k for k in DIRECTIONS if k>(0,0,0) and (k[0]+k[1])%2==0]
V={k:[v for v in DIRECTIONS if any(v) and not dot(k,v)] for k in P}

def seed(rng):
    while True:
        kset=sorted(rng.sample(P,rng.choice((3,4,5))))
        if not span(kset):continue
        vs=[rng.choice(V[k]) for k in kset]
        if not span(vs):continue
        price=[sum(map(abs,v)) for v in vs]
        a=[rng.randint(2,7) for _ in vs]
        while dot(a,price)<48: a[rng.randrange(len(a))]+=1
        if dot(a,price)==48:
            return tuple(k+tuple(x*y for y in v) for k,v,x in zip(kset,vs,a))

def run():
    proc=Popen(['./mean'],stdin=PIPE,stdout=PIPE,text=True,bufsize=1)
    rng=Random(291108)
    with open('odd.csv','w',newline='') as f,open('oddseeds.csv','w',newline='') as g:
        out=writer(f,lineterminator='\n')
        src=writer(g,lineterminator='\n')
        src.writerow(['id','waves'])
        out.writerow(['id','N','L','A','numerator','denominator','N_gap','energy_ratio','max_energy_ratio'])
        pool=set()
        inputs={}
        while len(pool)<2048:
            v=seed(rng)
            if v in pool:continue
            pool.add(v)
            inputs[len(pool)]=v
            src.writerow([len(pool),' '.join(str(x) for k in v for x in k)])
        for factor,L in [(1,12),(8,96)]:
            A=96*factor+1
            prev={i:0 for i in inputs}
            for n,keep in [(125,100),(343,16),(729,5),(1331,2),(2197,1),(3375,1)]:
                scores={}
                for i in prev:
                    v=tuple(w[:3]+tuple(j*factor for j in w[3:]) for w in inputs[i])
                    print(n,L,A,3,len(v),2,*[x for w in v for x in w],file=proc.stdin,flush=True)
                    r=proc.stdout.readline().strip().split()
                    if r==['fallback']:
                        out.writerow([i,n,L,A,'skipped','','','',''])
                        continue
                    w,q,e,m=r
                    q,w=int(q),int(w)
                    assert q==n**3
                    val=Fraction(abs(w)*n,q)
                    out.writerow([i,n,L,A,w,q,float(val),e,m])
                    if float(m)<=1.00001:
                        scores[i]=float(val) if not prev[i] else 0.6*float(val)+0.4*prev[i]
                prev={i:scores[i] for i in sorted(scores,key=scores.get,reverse=True)[:keep]}
                print(A,n,len(scores),list(prev.items())[:2],flush=True)
                f.flush()
            for i in prev:
                n=125
                v=tuple(w[:3]+tuple(j*factor for j in w[3:]) for w in inputs[i])
                a=input_array(n,3,v)
                assert point.point(n,L,A,a)==0
                a[point.origin]=(0,1,0,0,0,0)
                print(n,L,A,3,len(v),2,*[x for w in v for x in w],file=proc.stdin,flush=True)
                w,q,*_=proc.stdout.readline().strip().split()
                assert Fraction(int(w),int(q))==point.point(n,L,A,a)
                print('Reference matched',A,i,flush=True)
    proc.stdin.close()
    assert proc.wait()==0

if __name__=='__main__':run()
