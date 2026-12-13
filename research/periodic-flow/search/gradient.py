"""Independent, floating-point, dealiased RK4 diagnostic for odd seed 1470.
Computes H*abs(partial_y u_x(0,H)) on the 2π-torus. No certified error bound.
"""
import numpy as np
from itertools import product
from csv import writer
from math import sqrt

def trial(M, K, scale, steps):
    assert M>3*K
    H=1/(12*scale)
    dt=H/steps
    d=(1,2,3)
    shape=(M,M,M)
    axis=np.rint(np.fft.fftfreq(M)*M).astype(int)
    k=np.stack(np.meshgrid(axis,axis,np.arange(M//2+1),indexing='ij'))
    r=(k*k).sum(axis=0)
    band=(np.abs(k).max(axis=0)<=K) & (r>0)
    # Store only retained modes, with negative z recovered by conjugation.
    kk=k[:,band]
    k2=r[band]
    weights=np.where(kk[2,:]==0,1.,2.)
    pad=np.zeros(k.shape,dtype=complex)
    for p,w in [((1,-1,-1),(9,0,9)),((1,-1,1),(8,0,-8)),((1,1,1),(-7,7,0))]:
        assert np.dot(p,w)==0
        sign=p[2]
        pad[(slice(None),)+tuple(sign*j for j in p)] = 1j*sign*scale*np.array(w)
    U=pad[:,band]
    assert np.sum(weights*np.sum(np.abs(U)**2,axis=0))==776*scale**2
    pad.fill(0)
    def cross(a,b):
        return np.array([a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]])
    def physical(A):
        pad[:,band]=A
        return np.fft.irfftn(pad,s=shape,axes=d,norm='forward')
    def f(A):
        vel=physical(A)
        curl=physical(1j*cross(kk,A))
        B=np.fft.rfftn(cross(vel,curl),axes=d,norm='forward')[:,band]
        return B-kk*((kk*B).sum(axis=0)/k2)-k2*A
    def energy(u):
        return (weights*np.sum(np.abs(u)**2,axis=0)).sum()
    energy0=prev=energy(U)
    for j in range(steps):
        k1=f(U)
        k2r=f(U+0.5*dt*k1)
        k3=f(U+0.5*dt*k2r)
        k4=f(U+dt*k3)
        U+=dt/6*(k1+2*k2r+2*k3+k4)
        cur=energy(U)
        assert cur<=prev*(1+1e-10)
        prev=cur
    assert np.abs((U*kk).sum(axis=0)).max()<1e-9
    assert np.abs(U.real).max()<1e-9
    ans=H*abs((weights*kk[1]*U[0].imag).sum())
    return float(ans),float(cur/energy0)

if __name__=='__main__':
    with open('gradient.csv','w',newline='') as f:
        out=writer(f,lineterminator='\n')
        out.writerow(['A','L','K','size','steps','derivative_over_L','energy_ratio'])
        for M,K,m in [(24,7,6),(32,10,6),(32,10,12),(40,13,6),(48,15,6),(60,19,6)]:
            for scale in [1,8]:
                r=[96*scale+1,12*scale,K,M,K*m,*trial(M,K,scale,K*m)]
                out.writerow(r)
                print(*r,flush=True)
                f.flush()
