"""Independent tests of the translation of the integer table to the polar problem."""
from four import *
import numpy as np
from numpy.linalg import eigvalsh,norm
def adj(z):return z.conj().T
def compressed_four():
    f=np.array(M,dtype=float)
    f/=norm(f)
    H=np.zeros((9,3,3),dtype=complex)
    for i,b in enumerate(A):
        for j,k,a,c in b:H[i,j,k]=a+1j*c
    def q(X,m):
        return sum(f[i,j]*np.trace(np.kron(h,np.eye(m))@X@np.kron(g,np.eye(m))@X)
                   for i,h in enumerate(H)for j,g in enumerate(H)).real
    def rnd(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
    rng=np.random.default_rng(278)
    z=np.array([0.7,2.1,-1.8,-1.1])
    V=z[:,None]**np.arange(4)
    T1,T2=V[:,1:],V[:,:-1]
    Vp=(T2+1j*T1)/2**.5
    Vm=(T2-1j*T1)/2**.5
    eq=np.testing.assert_allclose
    eq(adj(Vp)@Vp,adj(Vm)@Vm)
    def direct(Z,pol,deg):
        m=Z.shape[1]
        pmat=np.column_stack([np.pad(Z,((i,deg-i),(0,0))).ravel()for i in range(deg+1)])
        p=pmat@pol;u=pmat@pol.conj()
        D=np.outer(p,p.conj())-np.outer(u,u.conj())
        D4=D.reshape(4,m,4,m)
        c=np.zeros((3,m,3,m),complex)
        for i in range(3):
            for j in range(3):
                c[i,:,j,:]=1j*D4[i,:,j+1,:]+(c[i-1,:,j+1,:] if i and j<2 else 0.)
        X=c.reshape(3*m,3*m)
        def kron(y):return np.kron(y,np.eye(m))
        eq(kron(Vp)@X@adj(kron(Vp))-kron(Vm)@X@adj(kron(Vm)),kron(V)@D@adj(kron(V)),atol=1e-10)
        return X
    for d in [1,2,3]:
        for m in [1,2,3]:
            for j in range(5):
                a=rnd(4-d,m);b=rnd(d+1,1)[:,0]
                X=direct(a,b,d)
                eq(adj(X),X,atol=1e-10)
                assert q(X,m)>-1.e-10
                if d==1:
                    g=direct(np.eye(3,1),b,d)[0,0]
                    v=np.einsum("aij,ji->a",H,a@adj(a))
                    eq(q(X,m), (v@f@v).real*abs(g)**2)
    for rev in [0,1]:
        for i,j,k in product(range(5),range(5),range(3)):
            perm=np.eye(2)[::-1]if rev else np.eye(2)
            L=perm@np.array([[2,0],[i-2-1j*(j-2),(2*k)**.5]])
            z1=np.pad(L,((0,1),(0,0))).ravel()
            z2=np.pad(L,((1,0),(0,0))).ravel()
            Z=np.array([z1,z2]).T
            g=rng.normal(size=3)
            t=np.array([[g[0],g[2]],[g[2],g[1]]])
            X=Z@t@adj(Z)
            aa,b,c,d,e,w=np.array(point(i,j,k,rev),float)/norm(np.array(M,dtype=float))
            eq(q(X,2),g@np.array([[aa,b,c],[b,d,e],[c,e,w]])@g,atol=1e-9)
    print("45 direct polynomial pairs and all 150 tensor interpolation nodes verified")
if __name__=='__main__':compressed_four()
