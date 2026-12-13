"""One rational Fourier trial. All updates are integer operations.
The maximum over all inputs is NOT computed. See Point.md for the theorem.
"""
from fractions import Fraction
from itertools import product
from math import cos, exp

zero = (0,)*6
origin = (0,0,0)

def width(n):
    k = 0
    while (2*k+3)**3 <= n:
        k += 1
    return k

def check(a, k, n, budget):
    assert all(type(p) is tuple and len(p)==3 and all(type(j) is int for j in p) for p in a)
    assert all(abs(j) <= k for p in a for j in p)
    assert sum(abs(z) for w in a.values() for z in w) <= budget*n
    for p,w in a.items():
        assert len(w)==6 and all(type(z) is int for z in w)
        assert all(sum(p[i]*w[i+d] for i in range(3))==0 for d in (0,3))
        assert a.get(tuple(-j for j in p),zero)==w[:3]+tuple(-z for z in w[3:])

def step(u, k, s, q, cap):
    def store(x,d):
        v = min(abs(x)//d,cap)
        return -v if x<0 else v
    out = {}
    if origin in u:
        out[origin] = tuple(store(z,1) for z in u[origin])
    # Compute one member of each conjugate pair. No cyclic wrapping.
    for p in product(range(-k,k+1),repeat=3):
        if p<=origin:
            continue
        x,y,z = p
        r = x*x+y*y+z*z
        b = [0]*6
        for (i,j,l),v in u.items():
            w = u.get((x-i,y-j,z-l))
            if w is None:
                continue
            a = x*v[0]+y*v[1]+z*v[2]
            c = x*v[3]+y*v[4]+z*v[5]
            # -i (p dot v) w
            for m in range(3):
                b[m] += a*w[m+3]+c*w[m]
                b[m+3] += c*w[m+3]-a*w[m]
        old = u.get(p,zero)
        t = []
        for d in (0,3):
            dot = sum(p[i]*b[d+i] for i in range(3))
            for i in range(3):
                num = r*(s*q*old[d+i]+b[d+i])-p[i]*dot
                t.append(store(num, r*(s+r)*q))
        if any(t):
            out[p] = tuple(t)
            out[(-x,-y,-z)] = tuple(t[:3])+tuple(-j for j in t[3:])
    return out

def point(n, L, budget, a):
    """The input is N times the initial Fourier array."""
    assert all(type(x) is int for x in (n,L,budget))
    assert n>=1 and 1<=L<=budget
    k = width(n)
    check(a,k,n,budget)
    q = n**3
    u = {p:tuple(z*(q//n) for z in v) for p,v in a.items()}
    for j in range(n):
        u = step(u,k,L*n,q,q*n**12)
    return Fraction(sum(v[0] for v in u.values()),q)

def wave(axis, component, coefficient):
    d = tuple(int(axis==j) for j in range(3))
    c = tuple(coefficient*int(component==j) for j in range(6))
    return {d:c, tuple(-x for x in d):c}

def drift(n):
    assert n%2==0
    return {**wave(1,0,n//2),origin:(0,128*n,0,0,0,0)}

def cycle(n):
    return {**wave(1,0,12*n), **wave(2,1,16*n), **wave(0,2,20*n)}

def scalar(n):
    # Independent calculation at the mode (0,1,0) for drift().
    q = n**3
    x,y = q//2,0
    def trunc(t):
        return (-1 if t<0 else 1)*min(n**15,abs(t)//(n+1))
    for j in range(n):
        x,y = trunc(n*x+128*y),trunc(n*y-128*x)
    return Fraction(2*x,q)

if __name__ == '__main__':
    print("Drift  U = (exp(-t) cos(y-128t), 128, 0)")
    print("Exact terminal first component at zero, approximately", exp(-1)*cos(128))
    for n in (32,64,128,256):
        a = point(n,1,129,drift(n))
        assert a == scalar(n)
        if n == 128:
            assert 6*10**18 < a < 7*10**18
        print(n,a,float(a),flush=True)
    for n in (512,2048,8192,32768,131072,524288):
        a = scalar(n)
        print(n,a,float(a),flush=True)
    print("Cyclic field  U0 = (24 cos(y), 32 cos(z), 40 cos(x)), t=1/16")
    for n in (27,64,125,128,216,343,512):
        a = point(n,16,96,cycle(n))
        print(n,width(n),a,float(a),flush=True)
