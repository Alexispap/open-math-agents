"""Floating point check of the approach to a proposed terminal time.
Uses the same rotational Galerkin equation as gradient.py.
"""
from csv import writer
from math import ceil
import numpy as np

levels = (2,3,4,6,8,12,16,24,32)
# One member of each conjugate pair. Coefficients multiply exp(i k.x).
cases = {
  'odd1470':(96, [((1,-1,-1),8j,(9,0,9)), ((1,-1,1),8j,(8,0,-8)), ((1,1,1),8j,(-7,7,0))]),
  'pressure166':(16,[((0,0,1),1j,(0,19,0)), ((1,-1,0),1,(0,0,14)), ((1,1,0),1,(0,0,-15))])
}

def cross(a,b):
    return np.array([a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]])

def simulate(name,M,K,R=96):
    L, waves=cases[name]
    assert M>3*K and R>2*K
    axes=(1,2,3)
    shape=(M,)*3
    axis=np.rint(np.fft.fftfreq(M)*M).astype(int)
    k=np.stack(np.meshgrid(axis,axis,np.arange(M//2+1),indexing='ij'))
    sq=(k*k).sum(axis=0)
    band=(np.abs(k).max(axis=0)<=K) & (sq>0)
    kk=k[:,band]
    k2=sq[band]
    weights=np.where(kk[2,:]==0,1.,2.)
    pad=np.zeros(k.shape,dtype=complex)
    for p,s,w in waves:
        assert np.dot(p,w)==0
        for sign in (-1,1):
            if sign*p[2]>=0:
                pad[(slice(None),)+tuple(sign*j for j in p)] = (s if sign==1 else np.conj(s))*np.array(w)
    U=pad[:,band]
    pad.fill(0)
    def physical(A):
        pad[:,band]=A
        return np.fft.irfftn(pad,s=shape,axes=axes,norm='forward')
    def f(A):
        vel=physical(A)
        curl=physical(1j*cross(kk,A))
        B=np.fft.rfftn(cross(vel,curl),axes=axes,norm='forward')[:,band]
        return B-kk*((kk*B).sum(axis=0)/k2)-k2*A
    def energy(u):
        return (weights*np.sum(np.abs(u)**2,axis=0)).sum()
    energy0=prev=energy(U)
    assert energy0==sum(2*abs(s)**2*np.dot(w,w) for p,s,w in waves)
    t=0
    steps=0
    for j in levels:
        goal=(1-1/j**2)/L
        count=ceil((goal-t)*L*8*K)
        dt=(goal-t)/count
        for _ in range(count):
            a=f(U)
            b=f(U+0.5*dt*a)
            c=f(U+0.5*dt*b)
            d=f(U+dt*c)
            U+=dt/6*(a+2*b+2*c+d)
            cur=energy(U)
            assert cur<=prev*(1+1e-10)
            prev=cur
        steps+=count
        t=goal
        assert np.abs((U*kk).sum(axis=0)).max()<1e-9
        if name=='odd1470': assert np.abs(U.real).max()<1e-9
        # The coarser time-integration grid does not fix the sampling grid.
        sample=np.zeros((R,R,R//2+1),dtype=complex)
        speed2=np.zeros((R,R,R))
        for component in U:
            sample[tuple(kk)]=component
            speed2+=np.fft.irfftn(sample,s=(R,)*3,axes=(0,1,2),norm='forward')**2
        vmax=float(np.sqrt(speed2.max()))
        yield [name,L,K,M,R,j,t,steps,vmax,vmax/j,cur/energy0]

if __name__=='__main__':
    with open('speed.csv','w',newline='') as f:
        out=writer(f,lineterminator='\n')
        out.writerow(['seed','L','K','fft_size','sample_size','j','time','steps','sample_max_speed','max_over_j','energy_ratio'])
        for M,K in ((32,10),(48,15)):
            for name in cases:
                for row in simulate(name,M,K):
                    out.writerow(row)
                    f.flush()
                    print(*row,flush=True)
