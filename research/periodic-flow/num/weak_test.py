"""Exact arithmetic rejection of individual unforced trial fields.
See Search.md for the weak identity. SymPy manages bivariate polynomials over QQ.
The only floating-point input is a vector of exact binary64 coefficients.
"""
from fractions import Fraction as F
import hashlib, json, math, sys
import numpy as np
from sympy.polys.rings import ring
from sympy import QQ

R,s,e=ring("s,e",QQ)
z=R.zero
q=1-e**2
L=32
S=QQ(9,25)
d=L**2*s**2+45**2*(1-s)**2
def D(f):return s*(1-s)*f.diff(s)
def N(f):return f.diff(e)
def integral(f,start):
    return sum((c*(1-start**(i+1))*QQ(2,(i+1)*(j+1)) for (i,j),c in f.items() if j%2==0), QQ.zero)
def leg(x,n):
    ps=[R.one,x]
    for k in range(1,n):ps.append(((2*k+1)*x*ps[-1]-k*ps[-2])*QQ(1,k+1))
    return ps[:n+1]
def dot(a,b):
    # Re(a conjugate b)
    return a[0]*b[0]+a[1]*b[1]

def components(data,ds,de,vel2,flat=False):
    it=iter(QQ(*float(x).as_integer_ratio()) for x in data)
    def basis(i,j):
        A=leg(2*s-1,i+1)
        if flat:
            A=[a-A[-1]*QQ(3+k*(k+1),3+(i+1)*(i+2)) for k,a in enumerate(A[:-1])]
            assert all(D0.diff(s).evaluate(s,1)==0 for D0 in [s**3*a for a in A])
        else: A=A[:-1]
        return [(a*b,k) for a in A for k,b in enumerate(leg(e,j))]
    def mean(i,j,l):
        P=basis(i,j)
        def pair():
            gamma=e
            if flat:
                gamma=e*(1-s*leg(2*s-1,i+1)[-1]*QQ(2,3+(i+1)*(i+2)))
                assert (s**2*gamma).diff(s).evaluate(s,1)==0
            psi=next(it)*gamma+s*sum((next(it)*p for p,k in P if k%2),z)
            T=s*sum((next(it)*p for p,k in P if k%2),z)
            return s*(1-s)*psi,s*(1-s)*T
        re,c=pair()
        im,ci=pair() if l else (z,z)
        A=(-N(q*re),-N(q*im))
        B=(-D(re)-2*re,-D(im)-2*im)
        g=l*4*L**2*s**2/S
        return (2 if l else 1),A,B,(c,ci),(g*im,-g*re),(z,z)
    def wave(i,j,m,l):
        P=basis(i,j)
        def poly():return s**2*(1-s)*q**2*sum((next(it)*p for p,k in P),z)
        def parity(r):
            a=[(next(it)*p,k) for p,k in P]
            return tuple(s**2*(1-s)*q**2*sum((p for p,k in a if k%2==v),z) for v in (r,1-r))
        if l:
            ar,br,ai,bi=poly(),poly(),poly(),poly()
            A,B=(ar,ai),(br,bi)
        else:
            A,B=parity(0),parity(1)
        u,v=[(D(a)+2*a-N(q*b))*QQ(1,19*m) for a,b in zip(A,B)]
        g=-l*4*L**2*s**2*QQ(1,19*m)/S
        return (4 if l else 2),A,B,(-v,u),(z,z),(g*A[0],g*A[1])
    out=[mean(ds,de,0),wave(ds,de,1,1)]
    if vel2:
        i=max(ds-2,1)
        j=max(de-2,2)
        out.extend([wave(i,j,2,2),wave(i,j,2,0),mean(i,max(3,de-2),2)])
    assert next(it,None) is None
    return out

def products(modes):
    M20,M21,C20,C21=z,z,z,z
    for mult,A,B,T,Bc,Tc in modes:
        assert (Tc==(z,z) or Bc==(z,z))
        M20+=mult*dot(T,A)
        M21+=mult*dot(T,B)
        C20+=mult*dot(Tc,A)
        C21+=mult*(dot(Tc,B)+dot(T,Bc))
    return modes[0][3][0],M20,M21,C20,C21

def weak(fields,t,start=QQ.zero):
    T,M20,M21,C20,C21=fields
    u=-t-D(t)*QQ(1,2)
    v=-(D(D(t))+D(t)+q*N(N(t))-4*e*N(t)-2*t)
    a=L**3*s**2*u.exquo((1-s)**4)+L*v.exquo((1-s)**2)
    b=L**2*s*(D(t)-t).exquo((1-s)**3)
    c=L**2*s*N(t).exquo((1-s)**3)
    f0=integral(q*(T*a+q*c*M21-b*M20),start)
    f1=integral(q*(q*c.exquo(d)*C21-b.exquo(d)*C20),start)
    norm=integral(L**3*s**2*q*(t*t).exquo((1-s)**4),start)
    return [F(str(a)) for a in (f0,f1,norm)]

def atan_bounds(n):
    lo=sum(F((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(16))
    return lo,lo+F(1,33*n**33)
def pi_bounds():
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    return 16*a-4*d,16*b-4*c
def bound(a,b,c):
    pl,ph=pi_bounds()
    assert c>0 and pl>3 and ph<4
    lo,hi=sorted([a+b*pl,a+b*ph])
    m=max(0,lo,-hi)
    r=2*pl*m*m/c
    return math.isqrt(r.numerator//r.denominator)
def main(stem):
    with open(stem+".json") as f:meta=json.load(f)
    p=meta["params"]
    assert (p["L"],p["rc"],p["S"])==(32,45,0.36)
    x=np.load(stem+".npy",allow_pickle=False)
    assert x.dtype==np.dtype(float) and x.shape==(meta["dim"],)
    fields=products(components(x,p["ds"],p["de"],p["vel2"],p.get("flat",False)))
    def trial(radius):
        start=QQ(radius,radius+L)
        t=(s-start)**2*(1-s)**4*d**2*e
        a,b,c=weak(fields,t,start)
        h=bound(a,b,c)
        print(stem,"cutoff",radius,"lower",h,flush=True)
        return dict(radius=radius,a=str(a),b=str(b),c=str(c),H_lower=h)
    trials=[trial(r) for r in (0,1024,32768,1048576)]
    with open(stem+".weak.json","w") as f:
        json.dump(dict(ds=p["ds"],de=p["de"],vel2=p["vel2"],flat=p.get("flat",False),sha256_le_f64=hashlib.sha256(
            x.astype("<f8").tobytes()).hexdigest(),trials=trials),f,indent=2)
if __name__=="__main__":
    for stem in sys.argv[1:]:main(stem)
