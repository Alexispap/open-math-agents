"""Diagnostic comparison of direct differentiated residual with the weak identity."""
import sys
import json
from fractions import Fraction
from profile_search import Space, product, np

class Diagnostic(Space):
    def pressure(self,*args): return None

def check(stem,k):
    with open(stem+".json") as f:meta=json.load(f)
    with open(stem+".weak.json") as f:proof=json.load(f)
    p=meta["params"]
    test=proof["trials"][k]
    cutoff=test["radius"]
    a0=cutoff/(32+cutoff)
    x=np.load(stem+".npy",allow_pickle=False)
    grid=Diagnostic(32,smin=a0,flat=p.get("flat",False),**{k:p[k] for k in ("ds","de","L","rc","S","vel2")})
    values={k:tuple(np.einsum("tri,i->tr",v,x[sl],optimize=False)[:,:,None] for v in parts)
            for k,(sl,*parts) in grid.modes.items()}
    y=values[(0,0)][2].copy()
    for (m,l),(v,w,b) in values.items():
        y+=product(grid.q,w,values[(-m,-l)][0])
    s,e=grid.s,grid.e
    d=32**2*s**2+45**2*(1-s)**2
    t=(s-a0)**2*(1-s)**4*d**2*e
    wt=grid.wt[2]**2/(2*np.pi)
    c=np.sum(wt*t*t)
    f=np.sum(wt*t*y[2])
    a,b,norm=(float(Fraction(test[k])) for k in ("a","b","c"))
    print(stem, cutoff, "relative error", abs(f/(a+b*np.pi)-1), abs(c/norm-1))
    np.testing.assert_allclose(c,norm,rtol=1.e-10)
    # The unnormalized pairing can be of order 1e-16 at the outermost cutoff.
    # Measure errors in the same H units as the reported bounds.
    scale=np.sqrt(2*np.pi/norm)
    np.testing.assert_allclose(f*scale,(a+b*np.pi)*scale,rtol=1.e-9,atol=1.e-5)
if __name__=="__main__":
    for stem in sys.argv[1:]:
        for k in range(4):check(stem,k)
