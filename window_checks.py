"""Finite checks of the new calculations in version 5. Python 3.11+ and NumPy.
The interpolation and separation proof in the paper applies to arbitrarily
large dimensions. The tests below concern only the specified finite cases.
"""
import math
from itertools import product
import numpy as np
from numpy.linalg import norm, eigvalsh, qr, svd
from check_transport import adj, basis
from nodes import seed

rng = np.random.default_rng(13201226)
def close(a, b):
    np.testing.assert_allclose(a,b,atol=3e-9,rtol=2e-8)
def rnd(*shape):
    return rng.standard_normal(shape)+1j*rng.standard_normal(shape)
def herm(n):
    a = rnd(n,n)
    return (a+adj(a))/2
def traceless(n):
    a = herm(n)
    return a-np.trace(a)*np.eye(n)/n
def outer(a):
    return np.outer(a,a.conj())
def cost2(a):
    eye=np.eye(a.shape[0])
    D=np.kron(a,eye)-np.kron(eye,a.conj())
    return D@D

def two_ranges():
    pauli = [np.eye(2),np.array([[0,1],[1,0]]),
             np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
    cases = trials = 0
    for r, extra, p in product([2,3,4],[0,2],[2.1,3,5]):
        d=2*r+extra
        f0=np.eye(r)/math.sqrt(r)
        fs=[f0]
        for i in range(1,r):
            a=np.zeros((r,r),complex)
            a[:i,:i]=np.eye(i)
            a[i,i]=-i
            fs.append(a/math.sqrt(i*(i+1)))
        fs.extend(F for F in basis(r) if not np.any(F.diagonal()))
        assert len(fs)==r*r
        close(np.einsum('aij,bij->ab',np.conj(fs),fs),np.eye(r*r))
        t=(1+r)/2
        alpha=1/(4*r)
        b=2**(p-2)
        delta=alpha/(b-1)
        C=np.zeros((d*d,d*d),complex)
        for i,S in enumerate(pauli):
            for j,F in enumerate(fs):
                E=np.zeros((d,d),complex)
                E[:2*r,:2*r]=np.kron(S,F)/math.sqrt(2)
                coeff=(-alpha if i==3 else alpha)
                if i in (0,3) and j==0: coeff+=alpha*r*t
                if i in (1,2) and j!=0: coeff+=delta
                C+=coeff*cost2(E)
        ev=eigvalsh(C)
        close(ev[0],0)
        close(ev[-1],(b-1/r**2)/(b-1))
        def q(z):
            return (-.5*np.trace(C@np.kron(z,z.conj()))).real
        for _ in range(4):
            z=traceless(d)
            P=z[:r,:r]
            R=z[r:2*r,r:2*r]
            B=z[:r,r:2*r]
            formula=(np.trace(P@R)+norm(B)**2+
                     t/2*(np.trace(P)**2+np.trace(R)**2))/(2*r)
            close(q(z), formula+2*delta*(norm(B)**2-abs(np.trace(B))**2/r))
        for m in range(1,r+1):
            V=np.eye(d)[:,:m]/m**.25
            W=np.eye(d)[:,r:r+m]/m**.25 if m>t else V
            gap=sum(q(V@F@adj(V)-W@F@adj(W)) for F in basis(m))
            close(gap, -max(m-t,0)/(2*r))
            for _ in range(6):
                G=herm(m)
                G=G@G
                G/=norm(G@G)**.5
                V=qr(rnd(d,m))[0]@G
                W=qr(rnd(d,m))[0]@G
                gap=sum(q(V@F@adj(V)-W@F@adj(W)) for F in basis(m))
                assert gap>=-max(m-t,0)/(2*r)-1e-8
                trials+=1
        cases+=1
    print(cases,'signed operator reconstructions, padded and full supports,',
          trials,'random rank tests and all indicated equality ranks passed')

def windows():
    tests=0
    for d in range(9,110):
        A=1-4/d
        for _ in range(20):
            x=rng.exponential(size=d)
            x=2*x/x.sum()
            w=rng.exponential(size=d)
            w*=d/w.sum()
            u=d*x/2
            i=np.argmin(u+2*A*w)
            assert 1-(1-A)*u[i]>0
            assert A*u[i]*w[i]**2 <= 1-(1-A)*u[i]+1e-10
            tests+=1
    ranks=0
    for R in range(3,501):
        for k in range(1,R):
            n=R-k
            r,N=(R,1) if n<4 else (max(3,k//(n//4)+2),n//4)
            assert k<=(r-1)*N and r*N<=R and (r+1)*N<=R+1
            assert r*n<=12*R
            ranks+=1
    print(tests,'weighted window selections and',ranks,'replication budgets passed')

def real_coords(d,theta):
    # Real cosine/sine basis with the parity of d-1.
    rows = []
    if d%2: rows.append(np.ones_like(theta))
    for k in range(1+(d%2),d,2):
        rows.extend([2**.5*np.cos(k*theta),2**.5*np.sin(k*theta)])
    return np.stack(rows)/math.sqrt(d)
def grid():
    count=0
    for d in range(4,14):
        a=np.arange(d)*math.pi/d
        p=real_coords(d,a)
        q=real_coords(d,a+math.pi/(2*d))
        close(p.T@p,np.eye(d))
        close(q.T@q,np.eye(d))
        F=np.abs(p.T@q)
        assert F.min()>=1/d-1e-10 and F.max()<1
        # Orthogonally project a random Hermitian matrix off the evaluation
        # span. There is one relation between the two normalized grids.
        mat=np.stack([outer(v).ravel() for v in np.c_[p,q].T])
        assert np.linalg.matrix_rank(mat)==2*d-1
        Y=herm(d).ravel()
        Y=Y-np.linalg.pinv(mat)@(mat@Y)
        close(mat@Y,0)
        Y=Y.reshape(d,d)
        for h in [.025,.45,1]:
            total=0
            for x in p.T:
                for y in q.T:
                    U=outer(x)+outer(y)
                    c=abs(x@y)
                    s,t=1-c,1+c
                    a,b=2+h,t-s
                    coeff=(t**(a-1)-s**(a-1)-b**(a-1))/(s*t*b)
                    # Independent evaluation through the three spectral weights.
                    plus=x+np.sign(x@y)*y
                    minus=x-np.sign(x@y)*y
                    ps=outer(minus)/norm(minus)**2
                    pt=outer(plus)/norm(plus)**2
                    weights=np.array([np.trace(B@Y) for B in (np.eye(d)-ps-pt,ps,pt)]).real
                    gaps=np.subtract.outer([0,s,t],[0,s,t])
                    val=.5*weights@abs(gaps)**a@weights
                    close(val, coeff*np.trace(U@U@Y)**2)
                    assert coeff>=h/2-1e-8
                    total+=val
                    count+=1
            assert total>=(2*h/d**2)*norm(Y.real)**2-1e-8
    print(count,'evaluation-pair comparisons and all tested frame bounds passed')

def local():
    P=seed()
    U=np.linalg.cholesky(P)
    close(U@adj(U),P)
    tests=0
    for r in range(4,14):
        l=r-3
        S=np.eye(r,dtype=complex)
        S[:3,:3]=U
        for i in range(l):
            x=i*math.pi/l
            g=np.cos(x); h=np.sin(x)
            b=l*(-1)**i*np.array([g*g,g*h,h*h])@U
            v=rnd(3)
            v-=np.vdot(b,v)*b/norm(b)**2
            v/=norm(v)
            S[3+i,:3]=v
            w=S[3+i]
            b=np.pad(b,(0,l))
            close(np.vdot(b,w),0)
            close(norm(w)**2,2)
            T=np.outer(w,b.conj())
            C=outer(w)
            H=outer(b)
            O=np.zeros_like(H)
            K=np.block([[O,-C,-T],[C,T-adj(T),-H],[adj(T),H,O]])
            assert np.linalg.matrix_rank(K)==2
            # Perturb just the missing longitudinal coefficient. Rank must rise.
            D=C+.07*H/norm(H)
            Kbad=np.block([[O,-D,-T],[D,T-adj(T),-H],[adj(T),H,O]])
            assert svd(Kbad,compute_uv=False)[2]>1e-6
            tests+=1
        T=math.sqrt(r)*S
        X=outer(S.flatten()).reshape(r,r,r,r)
        inv=np.linalg.inv(T)
        Y=np.einsum('ai,iujv,bj->aubv',inv,X,inv.conj()).reshape(r*r,r*r)
        close(Y,outer(np.eye(r).flatten())/r)
        close(np.trace(Y)**2,1)
    print(tests,'transverse jets, rank-raising perturbations and 10 inverse congruences passed')

def repetition():
    trials=0
    for r,N in product([3,4,5],[1,2,3,4]):
        T=rnd(r,r)
        P=np.eye(r+1)[:,1:]@T/math.sqrt(2)
        Q=np.eye(r+1)[:,:r]@T/math.sqrt(2)
        V=np.kron(P,np.eye(N))/math.sqrt(r*N)
        W=np.kron(Q,np.eye(N))/math.sqrt(r*N)
        G=adj(V)@V
        close(adj(W)@W,G)
        close(norm(G)**2,norm(adj(T)@T)**2/(4*r*r*N))
        D=outer(V.flatten())-outer(W.flatten())
        D=D.reshape(r+1,N,r,N,r+1,N,r,N)
        D=D.transpose(0,2,4,6,1,3,5,7).reshape((r+1)*r,(r+1)*r,N*N,N*N)
        check=(outer(P.flatten())-outer(Q.flatten()))/r
        close(D,np.einsum('ij,kl->ijkl',check,outer(np.eye(N).flatten())/N))
        trials+=1
    # The finite family below is a complex projective 2-design. A uniform
    # coordinate vector is used with probability 1/(N+1), otherwise use
    # all independent cube-root phases with uniform moduli.
    designs=0
    for N in range(1,6):
        F,G=herm(N),herm(N)
        def v(z):
            return (z.conj()@F@z)*(z.conj()@G@z)
        mass=sum(v(z) for z in np.eye(N))/N
        mass+=N*sum(v(np.exp(2j*np.pi*np.array(t)/3)/math.sqrt(N))
                    for t in product(range(3),repeat=N))/(3**N)
        close(mass,(np.trace(F@G)+np.trace(F)*np.trace(G))/N)
        designs+=1
    print(trials,'repeated Gram and tensor identities,',designs,'finite fourth moments passed')

if __name__=='__main__':
    two_ranges()
    windows()
    grid()
    local()
    repetition()
