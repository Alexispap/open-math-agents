"""Refine the winner. Restrict exact convolution to the additive lattice
x=y=z mod 2. Initial waves all have odd entries. Cross-check at N=3375.
"""
from subprocess import Popen,PIPE,run
from pathlib import Path
from csv import DictReader,writer
from fractions import Fraction

def build():
    s=Path("mean.cpp").read_text()
    s=s.replace("kx+ky even","kx,ky,kz equal mod 2").replace("(x+y)%2) continue", "(x+y)%2 || (x+z)%2) continue")
    s=s.replace("if((i+j)%2==0)", "if((i+j)%2==0 && (i+l)%2==0)")
    s=s.replace("(x+y)%2==0);","(x+y)%2==0 && (x+z)%2==0);")
    s=s.replace("n<=4096","n<=9261").replace("L>=1 && L<=A","L>=1 && L<=96 && L<=A").replace("<<46", "<<47").replace("<<22","<<21")
    s=s[:s.index("// n,L <=")]+"""// n<=9261, L<=96, k<=10. Starting components <=2^47. Each intermediate
// numerator is bounded by 300*(10^18*2^47+2*9261*60*2^94) < 2^125.
// At most 6*9261*2^94 in energy. 64-bit path only sums <=9261*60*2^42.
// At n>=27 the cap lies above our allowed range.
"""+s[s.index("template<class Acc>"):]
    Path("refined.cpp").write_text(s)
    run(["clang++","-O3","-std=c++17","refined.cpp","-o","refined"],check=True)

def main():
    build()
    with open("oddseeds.csv") as f:
        waves=list(map(int,next(row["waves"] for row in DictReader(f) if row["id"]=="1470").split()))
    with open('odd.csv') as f:
        check={int(r["A"]):int(r["numerator"]) for r in DictReader(f) if r["id"]=="1470" and r["N"]=="3375"}
    proc=Popen(['./refined'],stdin=PIPE,stdout=PIPE,text=True,bufsize=1)
    with open("refine.csv","w",newline='') as f:
        out=writer(f,lineterminator='\n')
        out.writerow(["id","N","L","A","numerator","denominator","N_gap","energy_ratio","max_energy_ratio"])
        for n in [3375,4913,6859,9261]:
            for factor in (1,8):
                A=96*factor+1
                L=12*factor
                data=[x if j%6<3 else x*factor for j,x in enumerate(waves)]
                print(n,L,A,3,len(waves)//6,2,*data,file=proc.stdin,flush=True)
                w,q,e,m=proc.stdout.readline().strip().split()
                q,w=int(q),int(w)
                assert q==n**3
                if n==3375:assert check[A]==w
                val=Fraction(abs(w)*n,q)
                out.writerow([1470,n,L,A,w,q,float(val),e,m])
                print(A,n,w,q,float(val),m,flush=True)
                f.flush()
    proc.stdin.close()
    assert proc.wait()==0
if __name__=="__main__":main()
