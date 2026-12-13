"""Dyadic combinations requested for the three exact initial fields."""
from experiment import Fast,point
from fractions import Fraction
import csv

def seeds():
    with open('seeds.csv') as f:
        for r in csv.DictReader(f):
            i=int(r['id'])
            if i in (166,7785,8671):
                a=list(map(int,r['waves'].split()))
                yield i,(int(r['mask']),tuple(tuple(a[j:j+6]) for j in range(0,len(a),6)))

def main():
    calc=Fast()
    finalists=dict(seeds())
    assert len(finalists)==3
    vals={}
    with open('dyadic.csv','w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['id','A','L','N','K','numerator','denominator','value','energy_ratio','max_energy_ratio','cap_hit','evaluator','previous_N','score_exact','score','score_ge_one'])
        for n in (32,64,128,256,512,1024,2048,4096):
            for i,(mask,v) in finalists.items():
                w,q,e,m,h,code=calc(n,16,96,mask,v)
                x=Fraction(w,q)
                score=(n//2)*(x-vals[i])**2 if i in vals else None
                vals[i]=x
                out.writerow([i,96,16,n,point.width(n),w,q,w/q,e,m,h,code]+
                             ([n//2,str(score),float(score),int(score>=1)] if score!=None else ['']*4))
                print(i,n,w/q,'prev_N * difference^2',float(score) if score!=None else '-',flush=True)
                f.flush()
    calc.close()
if __name__=='__main__':main()
