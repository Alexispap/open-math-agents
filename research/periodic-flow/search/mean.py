"""One changing coefficient. Compare exactly with the corresponding zero-mean runs."""
import csv, subprocess
from fractions import Fraction
from experiment import point,input_array
from pressure import waves

def main():
    calc=subprocess.Popen(['./mean'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    pairs=[('166',96,16,19,14,15),('high',768,152,184,96,104)]
    base={}
    for name,file in [('166','trials.csv'),('high','pressure.csv')]:
        with open(file) as f:
            for row in csv.DictReader(f):
                if (name=='166' and row['id']=='166') or (name=='high' and
                   [int(row[k]) for k in ['L','b','c','d']]==[152,184,96,104]):
                    base[name,int(row['N'])]=int(row['numerator'])
    with open('mean.csv','w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['id','A_plus_one','L','N','K','b','c','d','axis','baseline','perturbed','denominator','difference_exact','difference','energy_ratio','max_energy_ratio'])
        for n in (125,343,729,1331,2197):
            for name,A,L,b,c,d in pairs:
                v=waves(b,c,d)
                seq=' '.join(str(x) for w in v for x in w)
                for axis in (1,2,3):
                    print(n,L,A+1,2,3,axis,seq,file=calc.stdin)
                    w,q,e,m=calc.stdout.readline().strip().split()
                    w,q=int(w),int(q)
                    assert q==n**3
                    if n==125:
                        a=input_array(n,2,v)
                        a[point.origin]=tuple(int(i==axis-1) for i in range(6))
                        assert point.point(n,L,A+1,a)==Fraction(w,q)
                    w0=base[name,n]
                    delta=Fraction(abs(w-w0),q)
                    out.writerow([name,A+1,L,n,point.width(n),b,c,d,axis,w0,w,q,delta,float(delta),e,m])
                    print(name,n,axis,delta,float(delta),flush=True)
                    f.flush()
    calc.stdin.close()
    assert calc.wait()==0
if __name__=='__main__':main()
