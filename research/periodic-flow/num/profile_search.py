"""Small numerical reconstruction experiment for Alpöge--Buckmaster, Appendix C.
No formal verification. Python 3, NumPy only. Only velocities have fixed moment
constraints. Pressures are eliminated by weighted least squares in each mode.
"""
import os
for key in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[key] = "1"
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
import json, argparse, time

def nodes(n):
    x,w=leggauss(n)
    b=(-1.)**np.arange(n)*np.sqrt((1-x*x)*w)
    dx=x[:,None]-x[None,:]
    D=(b[None,:]/b[:,None])/(dx+np.eye(n))
    D-=np.diag(D.sum(1))
    return x,w,D

def vec(a,b,c):
    return np.stack((a,b,c))

def product(q,a,b):
    # basis n, sin(theta) e_theta, sin(theta) e_phi
    return vec(q*(a[1]*b[2]-a[2]*b[1]),a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def modes_sum(x,y):
    return (x[0]+y[0],x[1]+y[1])

def tensor(s,e,ds,de,parity=None,flat=False):
    a=legvander(2*s-1,ds+int(flat))
    if flat:
        i=np.arange(ds+2)
        r=3+i*(i+1)
        a=a[:,:-1]-a[:,[-1]]*(r[:-1]/r[-1])
    b=legvander(e,de)
    if parity is not None: b=b[:,parity::2]
    return (a[:,:,None]*b[:,None,:]).reshape(len(s),-1)

class Space:
    def __init__(self,n,ds,de,S,L,rc,vel2=False,smin=0.,flat=False):
        self.flat=flat
        self.n,self.ds,self.de,self.S,self.L,self.rc=n,ds,de,S,L,rc
        x,w,D=nodes(n)
        self.D=D
        self.radial_scale=2/(1-smin)
        s,e=np.meshgrid(smin+.5*(1+x)*(1-smin),x,indexing='ij')
        self.s,self.e=s.reshape(-1,1),e.reshape(-1,1)
        s,e=self.s,self.e
        q=self.q=1-e*e
        R=self.R=L*s/(1-s)
        self.omega=2*np.pi/S
        self.rphase=2*self.omega*R**2/(R**2+rc**2)
        self.wt=vec(1+0*s,np.sqrt(q),np.sqrt(q))*np.sqrt(
            np.pi*(1-smin)*np.outer(w,w).reshape(-1,1)*L**3*s**2/(1-s)**4)
        self.modes={}
        self.div={}
        self.blocks={}
        self.nparam=0
        self.mean(ds,de)
        self.wave(ds,de)
        if vel2:
            self.wave(max(1,ds-2),max(2,de-2),m=2,l=2)
            self.wave(max(1,ds-2),max(2,de-2),m=2,l=0)
            self.mean(max(1,ds-2),max(3,de-2),l=2)
        ks=list(self.modes)
        self.outputs=sorted({modes_sum(i,j) for i in ks for j in ks if min(modes_sum(i,j))>=0})
        self.proj={key:self.pressure(key,ds+4,de+5) for key in self.outputs}

    def d(self,u,axis=0):
        v=u.reshape(self.n,self.n,-1)
        if axis: v=v.swapaxes(0,1)
        v=(self.D@v.reshape(self.n,-1)).reshape(v.shape)
        if axis: v=v.swapaxes(0,1)
        return v.reshape(u.shape)*(1 if axis else self.radial_scale)  # radial chain rule
    def eta(self,u):
        return self.d(u,1)
    def V(self,u,l):
        return (self.s*(1-self.s))*self.d(u)+(1j*l*self.rphase)*u
    def curl(self,w,m,l,k):
        # If field = R^(-k) w, result = R^(k+1) curl(field).
        a,b,c=w
        D=lambda z:self.V(z,l)+(1-k)*z
        return vec(-self.eta(self.q*c)-1j*m*b,1j*m*a/self.q-D(c),D(b)+self.eta(a))
    def add(self,m,l,U):
        # Basic coefficients for m>=0, l>=0. All their symmetry images are retained.
        w=self.curl(U,19*m,l,0)
        lapneg=self.curl(w,19*m,l,1)/self.R**2
        linear=vec(*(0.5*(self.V(a,l)+a)-1j*l*self.omega*a for a in U))+lapneg
        div=(self.V(U[0],l)+2*U[0]-self.eta(self.q*U[1])+1j*19*m*U[2])/self.R
        N=U.shape[-1]
        sl=slice(self.nparam,self.nparam+N)
        self.nparam+=N
        self.blocks[(m,l)]=sl
        self.div[(m,l)]=div
        self.modes[(m,l)]=(sl,U,w/self.R,linear)
        if m and l:
            def flip(v,p):
                return np.array(p)[:,None,None]*v.reshape(3,self.n,self.n,-1)[:,:,::-1,:].reshape(v.shape)
            # Proper rotation by pi about the first Cartesian axis on both velocity and curl.
            self.modes[(-m,l)]=(sl,*(flip(v,[1,-1,-1]) for v in (U,w/self.R,linear)))
        if m or l:
            for i,j in [(m,l),(-m,l)] if m and l else [(m,l)]:
                self.modes[(-i,-j)]=(sl,*(v.conj() for v in self.modes[i,j][1:]))
    def mean(self,ds,de,l=0):
        s,e,q=self.s,self.e,self.q
        P=s*tensor(s[:,0],e[:,0],ds,de,1,self.flat)
        gamma=e
        if self.flat:
            gamma=e*(1-2*s*legvander(2*s[:,0]-1,ds+1)[:,[-1]]/(3+(ds+1)*(ds+2)))
        z=np.zeros_like(P)
        psi=s*(1-s)*np.column_stack((gamma,P,z))
        T=s*(1-s)*np.column_stack((0*e,z,P))
        U=vec(-self.eta(q*psi),-self.V(psi,l)-2*psi,T)
        if l: U=np.concatenate((U,1j*U),-1)
        self.add(0,l,U)
    def wave(self,ds,de,m=1,l=1):
        s,e,q=self.s,self.e,self.q
        P=s**2*(1-s)*q**2*tensor(s[:,0],e[:,0],ds,de,flat=self.flat)
        z=np.zeros_like(P)
        if l:
            a=np.column_stack((P,z,1j*P,z))
            b=np.column_stack((z,P,z,1j*P))
        else:
            # Reflection symmetry and reality imply conjugated even/odd parity.
            par=(np.arange(P.shape[1])%(de+1))%2
            a=np.column_stack((P*np.where(par,1j,1),z))
            b=np.column_stack((z,P*np.where(par,1,1j)))
        c=1j/(19*m)*(self.V(a,l)+2*a-self.eta(q*b))
        self.add(m,l,vec(a,b,c))
    def pressure(self,key,ds,de):
        m,l=key
        s,e,q=self.s,self.e,self.q
        H=s*(1-s)**2*(q if m else 1)*tensor(s[:,0],e[:,0],ds,de,None if m else 0)
        if not m: H=np.column_stack(((1-s)**2,H))
        G=(vec(self.V(H,l),-self.eta(H),1j*19*m*H/q)/self.R*self.wt).reshape(-1,H.shape[-1])
        return np.linalg.qr(G,mode="reduced")[0]
    def moments(self):
        # Fixed, nonzero linear moments of the mean and of the 19th harmonic envelope.
        x,w=leggauss(12)
        def grid(r0,r1,z0,z1):
            r,z=np.meshgrid((r0+r1+(r1-r0)*x)/2,(z0+z1+(z1-z0)*x)/2)
            R=np.hypot(r,z).ravel()
            return R/(self.L+R),z.ravel()/R,np.outer(w,w).ravel()/4
        s,e,qw=grid(16,24,15,30)
        T=np.sum((qw*s**2*(1-s)*np.sqrt(1-e*e))[:,None]*tensor(s,e,self.ds,self.de,1,self.flat),axis=0)
        s,e,qw=grid(40,50,4,9)
        A=np.sum((qw*s**2*(1-s)*(1-e*e)**2)[:,None]*tensor(s,e,self.ds,self.de,flat=self.flat),axis=0)
        P=np.zeros((3,self.nparam))
        P[0,self.blocks[(0,0)].stop-len(T):self.blocks[(0,0)].stop]=T
        a=self.blocks[(1,1)].start
        P[1,a:a+len(A)]=A
        P[2,a+2*len(A):a+3*len(A)]=A
        return P
    def value(self,x,jac=False,alpha=1.):
        nparam=self.nparam
        actual={k:tuple(np.einsum("tri,i->tr",v,x[sl],optimize=False)[:,:,None] for v in parts)
                  for k,(sl,*parts) in self.modes.items()}
        grad=np.zeros(nparam)
        hess=np.zeros((nparam,nparam))
        norms={}
        raw=0.
        for key in self.outputs:
            out=actual[key][2].copy() if key in actual else np.zeros((3,self.n**2,1),complex)
            if jac:
                J=np.zeros((3,self.n**2,nparam),complex)
                if key in actual: J[:,:,self.modes[key][0]]=self.modes[key][3]
            for i in self.modes:
                j=(key[0]-i[0],key[1]-i[1])
                if j not in self.modes: continue
                out+=alpha*product(self.q,actual[i][1],actual[j][0])
                if jac:
                    sl,U,W,_=self.modes[i]
                    J[:,:,sl]+=alpha*(product(self.q,W,actual[j][0])+product(self.q,actual[j][1],U))
            Q=self.proj[key]
            h=2**((key[0]>0)+(key[1]>0))
            out=(self.wt*out).ravel()
            raw+=h*np.vdot(out,out).real
            r=out-Q@(Q.conj().T@out)
            norms[key]=h*np.vdot(r,r).real
            if jac:
                J=(self.wt*J).reshape(-1,nparam)
                # Re(P) least squares, subtraction of the pressure projection by Gram algebra.
                cols=np.flatnonzero(np.any(J!=0,axis=0))
                J=J[:,cols]
                g=Q.conj().T@J
                grad[cols]+=h*(J.conj().T@r).real
                hess[np.ix_(cols,cols)]+=h*((J.conj().T@J).real-(g.conj().T@g).real)
        return sum(norms.values()),grad,hess,{str(k):float(np.sqrt(v)) for k,v in norms.items()},np.sqrt(raw)
    def diag(self,x):
        M=np.zeros((self.n**2))
        D=0
        for k,(sl,U,_,_) in self.modes.items():
            W=np.einsum("tri,i->tr",U,x[sl],optimize=False)
            M+=np.sqrt(abs(W[0])**2+self.q[:,0]*(abs(W[1])**2+abs(W[2])**2))
        for k,Dv in self.div.items():
            D=max(D,np.max(np.abs(Dv@x[self.blocks[k]])))
        return {"max_div_per_mode":float(D),"sampled_peak_envelope":float(np.max(M))}

def optimize(space,target,steps,seed=0):
    P=space.moments()
    # Direct nullspace parameterization keeps all constraints throughout.
    N=space.nparam
    x=P.T@np.linalg.solve(P@P.T,target)
    Z=np.linalg.qr(P.T,mode="complete")[0][:,3:]
    if seed:
        rng=np.random.default_rng(seed)
        x+=Z@rng.normal(size=N-3)*np.linalg.norm(x)/np.sqrt(N)
    log=[]
    lam=.02
    for it in range(steps):
        f,g,H,_,_=space.value(x,True)
        A=Z.T@H@Z
        b=Z.T@g
        D=np.diag(np.maximum(np.diag(A),1e-8*np.max(np.diag(A))))
        for j in range(12):
            dx=-Z@np.linalg.solve(A+lam*D,b)
            y=x+dx
            F=space.value(y)[0]
            ratio=(f-F)/max(1e-100, -2*g@dx-dx@H@dx)
            if ratio>.02: break
            lam*=5
        log.append({"step":it,"H":float(np.sqrt(f)),"damping":float(lam),"ratio":float(ratio)})
        if it%5==0:print(it,np.sqrt(f),lam,ratio,flush=True)
        if F>=f: break
        x=y
        lam=max(1e-10,lam*(.4 if ratio>.7 else 2 if ratio<.25 else 1))
        if f-F<1e-10*f: break
    return x,log

def main():
    parser=argparse.ArgumentParser()
    for key,v in dict(n=20,ds=4,de=6,L=32.,rc=45.,S=.36,steps=25,amp=150.,wave=12.,seed=0).items():
        parser.add_argument("--"+key,type=type(v),default=v)
    parser.add_argument('--vel2',action='store_true')
    parser.add_argument('--flat',action='store_true')
    parser.add_argument('--out',default="trial")
    a=parser.parse_args()
    t=time.time()
    kw=dict(ds=a.ds,de=a.de,L=a.L,rc=a.rc,S=a.S,vel2=a.vel2,flat=a.flat)
    if a.n < max(a.ds+10,a.de+8):raise ValueError("insufficient grid")
    s=Space(a.n,**kw)
    print("assembled",s.nparam,s.outputs,time.time()-t,flush=True)
    target=np.array([a.amp,a.wave,0.])
    x,log=optimize(s,target,a.steps,a.seed)
    np.save(a.out+'.npy',x)
    report=dict(params=vars(a),history=log,dim=s.nparam,results=[])
    for space in (s,Space(2*a.n,**kw)):
        f,g,H,parts,raw=space.value(x)
        row=dict(mesh=space.n,H=float(np.sqrt(f)),Hraw=float(raw),by_mode=parts,
                  moments=(space.moments()@x).tolist(),**space.diag(x))
        print(row,flush=True)
        report["results"].append(row)
    report["seconds"]=time.time()-t
    with open(a.out+'.json','w') as f:json.dump(report,f,indent=2)
    print("done in",report["seconds"],flush=True)
if __name__=="__main__":main()
