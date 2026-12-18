"""Independent direct checks of the sharp coefficient for two shifts."""
import numpy as np
import math
rng=np.random.default_rng(130318)
def gamma(m,e):
    if m == 1: return 2*(1+e)
    return e+math.sqrt((1+e)*(e+1/(m-1)))
def randomized(n,m):
    z=rng.normal(size=(n+1,m))+1j*rng.normal(size=(n+1,m))
    return z / np.linalg.norm(z)
def base(n,m,e):
    z=np.zeros((n+1,m),dtype=complex)
    z[0,0]=1
    if m==1: z[-1,0]=1
    else:
        h=m-1
        a=((1+e)/(h*(1+e*h)))**.5
        z[1:m,1:m]=np.eye(h)*math.sqrt(a)
    u,_=np.linalg.qr(randomized(n,m= n+1)[:m,:m])
    return z@u
def gap(z,e,c):
    s=z@z.conj().T
    return np.linalg.norm(s)**2 + e*np.trace(s).real**2-2*c*s[0,0].real*(np.trace(s).real-s[0,0].real)
def direct(z,e,c):
    # Complex matrix units give the same Hilbert--Schmidt sums as a real Hermitian basis.
    xx=np.einsum('ij,kl->ikjl',z,z.conj())
    sig=np.einsum('iijk->jk',xx)
    return np.linalg.norm(sig)**2+e*np.linalg.norm(xx)**2-2*c*np.linalg.norm(xx[0,1:])**2
def squared(z,e):
    m=z.shape[1]
    s=np.linalg.norm(z[0])**2
    w=z[1:].conj().T@z[1:]
    if m==1:return (1+e)*(s-np.trace(w).real)**2
    h=m-1
    a=((1+e)/(h*(1+e*h)))**.5
    p=np.outer(z[0].conj(),z[0])/s if s>0 else np.diag([1]+[0]*(m-1))
    y=w-a*s*(np.eye(m)-p)
    return np.linalg.norm(y)**2+e*np.trace(y).real**2+2*s*(1-a)*np.trace(p@w).real
cnt=ng=nm=0
err=0.
for n in (1,2,3,4,5,8,11,16):
 for e in (0,1.e-6,.1,1,9):
    prev=math.inf
    for m in range(1,n+2):
        c=gamma(m,e)
        assert 0<c<prev
        prev=c
        z=base(n,m,e)
        assert np.linalg.matrix_rank(z)==m and abs(gap(z,e,c))<1.e-11
        assert gap(z,e,c+1.e-6)<-1.e-6
        ng+=1
        zz=randomized(n,m)
        zx=zz.copy();zx[0]=0
        zt=zz.copy();zt[1:]=0
        for w in (z,zz,zx,zt,randomized(n,m),randomized(n,m)):
            g=gap(w,e,c)
            v=squared(w,e)
            err=max(err,abs(v-g),abs(g-direct(w,e,c)))
            assert g>=-1.e-11 and err<1.e-11
            cnt+=1
    c=(gamma(n,e)+gamma(n+1,e))/2
    z=base(n,n+1,e)
    a=((1+e)/(n*(1+e*n)))**.5
    expected=-(gamma(n,e)-gamma(n+1,e))*n*a/(1+n*a*a)
    traced=direct(z,e,c)/(np.linalg.norm(z.conj().T@z)**2)
    assert abs(traced-expected)<1.e-11 and traced<0
    nm+=1
print(f'{cnt} comparisons of original coefficient sums, Gram forms and completed squares. Maximum discrepancy {err:.2e}.')
print(f'{ng} equality cases, {ng} negative controls after increasing the coefficient by 1e-6.')
print(f'{nm} normalized boundary tests including m=1 transitions. Epsilon zero is a check of the scalar limit only.')