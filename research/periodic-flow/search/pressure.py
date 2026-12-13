"""Refinement in the pressure-driven family, reporting every signed trial."""
from experiment import Fast,point
import csv

def waves(b,c,d):
    return ((0,0,1,0,b,0),(1,-1,0,0,0,c),(1,1,0,0,0,-d))

def main():
    calc=Fast()
    with open('pressure.csv','w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['A','L','N','K','b','c','d','numerator','denominator','value','energy_ratio','max_energy_ratio','cap_hit','evaluator'])
        def ev(params,n,scale):
            L,b,c,d=(scale*x for x in params)
            A=2*(b+c+d)
            w,q,e,m,h,code=calc(n,L,A,2,waves(b,c,d))
            out.writerow([A,L,n,point.width(n),b,c,d,w,q,w/q,e,m,h,code])
            return abs(w/q) if not h and m<=1.005 else 0
        # Simultaneous scaling of A and L is a separate experiment, not evidence
        # of divergence at a fixed budget.
        shortlist=[(l,b,c,48-b-c) for l in (7,10,13,16,19,22,25,28)
                   for b in range(8,41) for c in range(2,(48-b)//2+1)]
        for scale in [1,8]:
            s={k:ev(k,125,scale) for k in shortlist}
            print(scale,125,max(s,key=s.get),max(s.values()),flush=True)
            for n,keep in [(343,96),(729,12),(1331,2),(2197,1)]:
                keys=sorted(s,key=s.get,reverse=True)[:keep]
                new={k:ev(k,n,scale) for k in keys}
                # Winner must have high values at two successive cutoffs.
                s={k:0.6*new[k]+0.4*s[k] for k in keys}
                print(scale,n,max(new,key=new.get),max(new.values()),flush=True)
                f.flush()
            champion=next(iter(s))
            print('winner',champion,'scale',scale,flush=True)
            for n in (27,64,216,512,1024):
                print(scale,n,ev(champion,n,scale),flush=True)
            f.flush()
    calc.close()
if __name__=='__main__':main()
