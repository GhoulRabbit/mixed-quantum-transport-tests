"""Numerical checks of the interpolation, moments and tangent terms in the version 4 interpolation proof.

Run python nodes.py next to four.py with NumPy installed. The polynomial
identity and the limiting argument are proved in the paper.
"""
import numpy as np
from numpy.linalg import norm, matrix_rank, cholesky
from numpy.polynomial.polynomial import polyfromroots
from four import rows

def adj(X):
    return X.conj().T

def close(left, right):
    np.testing.assert_allclose(left, right, atol=2e-9, rtol=2e-9)

def seed():
    # Recover the rank-three Gram matrix independently by a linear solve.
    T = np.array([[rows[min(i,j)][abs(i-j)] for j in range(9)]
                  for i in range(9)], dtype=float)
    z = np.r_[1., -np.linalg.solve(T[1:,1:], T[1:,0])]
    P = np.diag(2*z[[0,1,4]]).astype(complex)
    for i,j,k in ((1,0,2),(2,0,5),(2,1,7)):
        P[i,j] = z[k]+1j*z[k+1]
        P[j,i] = P[i,j].conjugate()
    return P

def moment(X):
    return np.einsum('abij,cdji->abcd', X, X, optimize=True)

def outer(C):
    return np.einsum('ai,bj->abij', C, C.conj())

def change(L, X):
    return np.einsum('xa,yb,abij->xyij', L, L.conj(), X, optimize=True)

def shift(X):
    r, _, m, _ = X.shape
    Y = np.zeros((r+1,r+1,m,m), complex)
    Y[1:,:r] += 1j*X
    Y[:r,1:] -= 1j*X
    return Y.transpose(0,2,1,3).reshape((r+1)*m,(r+1)*m)

def target(l, eps, rng):
    r = l+3
    nodes = np.cos((np.arange(l)+.5)*np.pi/l)
    F = polyfromroots(nodes)
    L = np.zeros((r,r))
    for j in range(3):
        L[j:j+l+1,j] = F
    P = seed()
    U = cholesky(P)
    close(U @ adj(U), P)
    Z = np.zeros((r,r),complex)
    Z[:3,:3] = U
    orthog = []
    for i,t in enumerate(nodes):
        Li = polyfromroots(np.delete(nodes,i)) if l>1 else np.ones(1)
        L[:l,i+3] = Li / (Li @ t**np.arange(l))
        v = t**np.arange(3) @ U
        b = v / norm(v)
        a = rng.normal(size=3)+1j*rng.normal(size=3)
        a -= np.vdot(b,a)*b
        a /= norm(a)
        close(np.vdot(a,b),0)
        Z[3+i,:3] = eps*a
        Z[3+i,3+i] = eps
        orthog.append((a,b))
    C = L @ Z
    assert matrix_rank(C)==r
    assert matrix_rank(shift(outer(C)),tol=1e-9)==2
    S = Z @ adj(Z)
    close(moment(outer(Z)),np.einsum('cb,ad->abcd', S, S))
    A = np.diag(np.r_[np.ones(3),np.full(l,1/eps)])
    L0 = A @ np.linalg.inv(L)
    close(change(L0,outer(C)),outer(A @ Z))
    for i,t in enumerate(nodes):
        a,b = orthog[i]
        n = t**np.arange(r)
        close(n @ C, Z[i+3])
        derivative = np.r_[0.,np.arange(1,r)*t**np.arange(r-1)]
        du = (derivative @ L[:,:3]) @ U
        close(abs(np.vdot(du,b)),norm(du))
        v = C.T @ n/eps
        for w,alpha in ((a,1.),(b,0.)):
            w = np.pad(w,(0,l))
            M = np.outer(v,w.conj())
            B = np.outer(w,w.conj())
            H = np.outer(v,v.conj())
            close(np.trace(B @ M),alpha)
            close(np.trace(B @ H),alpha**2)
            close(np.trace(M @ M),alpha**2)
            close(norm(M)**2,2.)
            close(norm(H)**2,4.)
    return l

def edge_terms(rng):
    # At t=0 both families below have limiting old block x y u(x)u(y)*.
    # The scalar factor of the second family vanishes at zero. Its nc, nn
    # blocks may survive but both mixed traces with cc vanish.
    U = cholesky(seed())
    a = U[1]-np.vdot(U[0],U[1])/norm(U[0])**2 * U[0]
    a /= norm(a)
    eta = a @ np.linalg.inv(U)
    c = np.r_[0.,eta]
    A = np.outer(a,a.conj())
    for eps in (1e-2, 1e-3, 1e-5):
        B = np.zeros((4,2,3),complex)
        B[:3,0,:] = U
        B[1:,1,:] = U
        g = np.array([[2*eps**2,eps],[eps,1.]])
        X = np.einsum('xai,ab,ybj->xyij',B,g,B.conj())
        assert matrix_rank(shift(X),tol=1e-9)==2
        T = np.einsum('b,bij->ij',c.conj(),X[0])/eps
        D = X[0,0]/eps**2
        close(np.trace(A @ T),0.)
        close(np.trace(A @ D),0.)
        assert norm(T)>1e-2 and norm(D)>1e-2
        # Vanishing summand with g(x,y)=x+y. Evaluation alone is zero,
        # but after division by eps the derivative is a nonzero Hermitian block.
        h = rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))
        Z = outer(h)
        Y = np.zeros_like(X)
        Y[:3,1:] += eps*Z
        Y[1:,:3] += eps*Z
        assert matrix_rank(shift(Y),tol=1e-9)==2
        close(Y[0,0],0)
        R = Y[0,1]/eps
        close(R,adj(R))
        close(np.trace(R @ R),norm(R)**2)
        assert norm(R)>.01

if __name__ == "__main__":
    rng = np.random.default_rng(1835)
    tests = 0
    for l in range(1,8):
        for scale in (.125,.03125,.0078125):
            tests += target(l,scale,rng)
    edge_terms(rng)
    print("21 Gram targets and",tests,"node tests passed for dimensions 5 through 11")
    print("Scalar-factor and vanishing-summand boundary examples passed")
