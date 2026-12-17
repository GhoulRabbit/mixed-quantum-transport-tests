"""Finite checks for Sharp pure-state tests, revision 2. Python 3.11+ and NumPy.
Run with python check_transport.py. No optimizer or network needed.
Numerical examples check identities and trial plans. The universal bounds are proved in the paper.
"""
import numpy as np
from numpy.linalg import eigh, eigvalsh, norm, svd
from math import sqrt

rng = np.random.default_rng(13021218)
def adj(x): return x.conj().T
def rnd(n,m): return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def herm(n):
    a=rnd(n,n)
    return (a+adj(a))/2
def iso(n,k):
    return np.linalg.qr(rnd(n,k))[0]
def hs(a,b): return np.vdot(a,b).real
def basis(n):
    for i in range(n):
        b = np.zeros((n,n),complex)
        b[i,i]=1
        yield b
        for j in range(i):
            b = np.zeros_like(b)
            b[i,j]=1/sqrt(2)
            yield b+adj(b)
            yield 1j*(b-adj(b))
def eq(x,y,atol=5e-9): np.testing.assert_allclose(x,y,atol=atol,rtol=2e-9)
def zero(n): return np.zeros((n,n),complex)
def obs(a,p):
    l,u = eigh(a)
    gaps=np.abs(l[:,None]-l[None,:])**p
    def apply(x): return u@(gaps*(adj(u)@x@u))@adj(u)
    def form(z):
        d=(adj(u)@z@u).diagonal().real
        return -d@gaps@d/2
    return apply,form
def formtrace(q,v,w,level=1):
    n,m=v.shape
    d=n//level
    def delta(b):
        x=v@b@adj(v)-w@b@adj(w)
        return x.reshape(d,level,d,level).trace(axis1=1,axis2=3)
    return sum(q(delta(b)) for b in basis(m))
def sylvester(p,c):
    e,u=eigh(p)
    return u@(2*(adj(u)@c@u)/(e[:,None]+e[None,:]))@adj(u)
def polar():
    worst=0.
    for d in (2,3,5):
        for m in range(1,d+1):
            for k in (1,2):
                n=d*k
                for p in (1.4,2.,2.8,4.3):
                    a=herm(d)
                    _,q=obs(a,p)
                    act,_=obs(np.kron(a,np.eye(k)),p)
                    s=rng.random(m)
                    s/=norm(s)
                    v=iso(n,m)*np.sqrt(s)
                    w=iso(n,m)*np.sqrt(s)
                    # A common change of frame tests the non-diagonal Gram version.
                    r=iso(m,m)
                    v,w=v@r,w@r
                    x,y,z=v@adj(w),v@adj(v),w@adj(w)
                    actual=hs(x,act(x))-(hs(y,act(y))+hs(z,act(z)))/2
                    rule=formtrace(q,v,w,k)
                    eq(actual,rule)
                    worst=max(worst,abs(actual-rule))
    print('Polar identities with ordinary and ancillary inputs passed, max abs err %.2g'%worst)
def dual():
    # Use the sharp unassisted threshold 3/2 for levels -1,0,1 at order four.
    a=np.diag([-1.,0.,1.])
    act,_=obs(a,4)
    def c(x): return act(x)+1.5*(6*x-2*np.trace(x)*np.eye(3))
    count=0
    for m in (1,2,3):
        for _ in range(12):
            u=iso(3,m)
            p=iso(m,m)
            s=.1+rng.random(m)
            p=(p*(s/norm(s)))@adj(p)
            def compressed(x):return adj(u)@c(u@x@adj(u))@u
            h=sylvester(p,compressed(p))
            def slack(x):return compressed(x)-(h@x+x@h)/2
            mat=np.array([[hs(b,slack(z)) for z in basis(m)] for b in basis(m)])
            eq(slack(p),0.)
            ev=eigvalsh(mat)
            assert ev[0]>-1e-9
            eq(hs(p,compressed(p)),np.trace(h@p@p).real)
            count+=1
    print('Self-cost potentials on %d full or compressed supports passed'%count)
def lift(x,u,b):
    a=2*u+b
    l=zero(a)
    l[:2*u,:2*u]=np.kron(np.eye(u),x)
    if b:l[-1,-1]=x[0,1]
    return np.block([[zero(a),l],[adj(l),zero(a)]])
def odd_even():
    count=0
    for a in range(2,13):
        u,b=divmod(a,2)
        s=u+b
        v=np.zeros((2*a,s,2),complex)
        w=np.zeros_like(v)
        for i in range(u):
            v[2*i:2*i+2,i,:]=w[2*i:2*i+2,i,:]=np.eye(2)
            v[a+2*i:a+2*i+2,i,:]=np.eye(2)
            w[a+2*i:a+2*i+2,i,:]=-np.eye(2)
        if b:
            v[a-1,-1,0]=w[a-1,-1,0]=1
            v[-1,-1,1]=1
            w[-1,-1,1]=-1
        v,w=[z.reshape(-1,2) for z in (v,w)]
        eq(adj(v)@v,a*np.eye(2))
        eq(adj(w)@w,adj(v)@v)
        ep=1/8
        for z in list(basis(2))+[herm(2) for _ in range(4)]:
            h=lift(z,u,b)
            y=(v@z@adj(v)-w@z@adj(w)).reshape(2*a,s,2*a,s).trace(axis1=1,axis2=3)
            eq(y,2*h)
            inertia=u*np.linalg.matrix_rank(z)+b*int(abs(z[0,1])>1e-9)
            ev=eigvalsh(h)
            assert np.sum(ev>1e-8)==np.sum(ev< -1e-8)==inertia
            for p in (2.25,3.,4.,5.5):
                neg=0.
                for phase in (1.,1j):
                    x=np.array([1.,phase])/sqrt(2)
                    y=np.array([1.,-phase])/sqrt(2)
                    l=np.zeros(2*a,complex)
                    r=np.zeros_like(l)
                    l[:2]=l[a:a+2]=x/sqrt(2)
                    r[:2]=y/sqrt(2)
                    r[a:a+2]=-y/sqrt(2)
                    op=np.outer(l,r.conj())+np.outer(r,l.conj())
                    _,q=obs(op,p)
                    neg+=3*q(h)/(4*(2**(p-2)-1))
                eq(neg,-3*abs(z[0,1])**2)
        def target(z):return np.trace(z).real**2-3*abs(z[0,1])**2+ep*hs(z,z)
        def restricted(h):return target(h[:2,a:a+2])
        scale=(2*a*a)**(-.25)
        eq(formtrace(restricted,v*scale,w*scale,s),2*(-1+4*ep)/a**2)
        count+=1
    print('Sharp odd and even examples passed for a = 2,...,12 at four orders')


def profile():
    checked=0
    for r in (2,3,4,6):
        for d in (2*r,2*r+1):
            def project(h):
                return (h[:r,:r]-h[r:2*r,r:2*r])/sqrt(2)
            def q(h):
                x=project(h)
                return t*np.trace(x).real**2-hs(x,x)+(r+1)*(hs(h,h)-hs(x,x))
            for m in sorted({1,2,r-1,r,r+1,2*r}):
                l=min(r,m)
                for t in (1.,1.25,(1.+r)/2,r):
                    floor=-2*max(0,l-t)
                    v=np.eye(d)[:,:l]/l**.25
                    w=np.eye(d)[:,r:r+l]/l**.25
                    eq(formtrace(q,v,w),2*(t-l))
                    for _ in range(4):
                        sig=rng.random(m)
                        sig/=norm(sig)
                        v,w=[iso(d,m)*np.sqrt(sig) for j in (1,2)]
                        v0,w0=v.ravel(),w.ravel()
                        D=np.outer(v0,v0.conj())-np.outer(w0,w0.conj())
                        n=r*m
                        x=(D[:n,:n]-D[n:2*n,n:2*n])/sqrt(2)
                        E2=hs(D,D)-hs(x,x)
                        partial=x.reshape(r,m,r,m).trace(axis1=0,axis2=2)
                        value=t*hs(partial,partial)-hs(x,x)+(r+1)*E2
                        a=svd(x,compute_uv=False)
                        assert sum(a)**2<=hs(D,D)+1e-8
                        assert a[0]**2<=2*l+1e-8
                        assert 2*a[0]*sum(a[1:])<=E2+1e-8
                        assert l*hs(partial,partial)>=a[0]**2-l*E2-1e-8
                        assert value>=floor-1e-8
                        if _==0: eq(value,formtrace(q,v,w))
                        checked+=1
    print('Rank profiles and intermediate trace inequalities passed on %d samples'%checked)

def sparse():
    # The two shifts share all but one of the long-block coordinates.
    for n in range(1,10):
        r=n+1
        d=n+3
        v=np.eye(d)[:,[0]+list(range(2,n+2))]
        w=np.eye(d)[:,[1]+list(range(3,n+3))]
        def delta(y):return v@y@adj(v)-w@y@adj(w)
        columns=list(basis(r))
        assert np.linalg.matrix_rank(np.array([delta(x).ravel() for x in columns]))==r*r
        c=1/sqrt(n)
        def signal(x):return np.trace(x).real**2-2*c*norm(x[0,1:])**2
        def retrieve(z):
            y=zero(r)
            y[0,0]=z[0,0]
            y[0,1:]=z[0,2:2+n]
            y[1:,0]=y[0,1:].conj()
            for i in range(n):
                for j in range(n):
                    y[i+1,j+1]=z[i+2,j+2]+(y[i,j] if i*j else 0)
            return y
        sig=np.ones(r)
        sig[0]=sqrt(n)
        eq(formtrace(lambda z:signal(retrieve(z)),v*np.sqrt(sig),w*np.sqrt(sig)),0.)
        aa=zero(d)
        aa[0,1]=aa[1,0]=1
        rows=[]
        for i in range(n+2):
            for phase in (1.,1j):
                b=zero(d)
                vals=phase*np.eye(n+2)[i]
                b[0,2:]=vals[1:]
                b[1,2:]=vals[:-1]
                b+=adj(b).copy()
                eq(adj(v)@b@v,adj(w)@b@w)
                h=aa@b+b@aa
                cmat=adj(v)@h@v-adj(w)@h@w
                eq(cmat[0,1:],vals[:-2]-vals[2:])
                eq(cmat[1:,1:],0.)
                rows.append([hs(x,cmat) for x in columns])
        assert np.linalg.matrix_rank(np.array(rows))==2*n
        for m in range(1,r+1):
            z=rnd(r,m)
            s=z@adj(z)
            full=formtrace(lambda h:signal(retrieve(h)),v@z,w@z)
            eq(full,hs(s,s)-2*c*s[0,0].real*np.trace(s[1:,1:]).real)
            assert full>1e-10
    print('Shift embeddings and observable polarizations passed in dimensions 4,...,12')

if __name__=='__main__':
    polar()
    dual()
    odd_even()
    profile()
    sparse()
    print('All checks passed.')
