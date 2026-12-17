"""Integer certificate for the four-level example of Sharp pure-state tests.
Python 3.10 or newer. Run with python four.py. No dependencies or input files.
All arithmetic, including the box selection rule, uses integers.
"""
from math import comb
from itertools import product
from functools import lru_cache

# Upper triangular rows of the form matrix, with unused corner M[0,0].
rows = [
    [0,178494,-1337018,4873,-286947,149763,48756,243092,-7078],
    [569343,-497552,4537,-383099,562178,9244,-110242,-1367],
    [1123764,-8710,-69133,-460310,-10503,-63131,1930],
    [15306,-8250,-13721,918,3604,-13851],
    [1627892,-364439,49214,163636,-11794],
    [595712,41911,-151361,5559],
    [73840,-17123,-22447],
    [653914,-6967],
    [19329],
]
def determinant(a):
    a=[list(r) for r in a]
    n=len(a)
    prev=sign=1
    for i in range(n-1):
        if a[i][i]==0:
            j=next((j for j in range(i+1,n) if a[j][i]),None)
            if j is None: return 0
            a[i],a[j]=a[j],a[i]
            sign=-sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                v=a[i][i]*a[j][k]-a[j][i]*a[i][k]
                assert v%prev==0
                a[j][k]=v//prev
        prev=a[i][i]
    return sign*a[-1][-1]
def pos(a):
    return all(determinant([r[:m] for r in a[:m]])>0 for m in range(1,len(a)+1))
def form():
    a=[[rows[min(i,j)][abs(i-j)] for j in range(9)]for i in range(9)]
    c=[r[1:]for r in a[1:]]
    assert pos(c)
    den=determinant(c)
    z=[den]
    for j in range(8):
        d=[list(r)for r in c]
        for i in range(8): d[i][j]=-a[i+1][0]
        z.append(determinant(d))
    M=[[den*x for x in r]for r in a]
    M[0][0]=-sum(u*v for u,v in zip(a[0],z))
    assert all(sum(u*v for u,v in zip(r,z))==0 for r in M)
    # Realification of the Hermitian matrix with traces 2z against the basis.
    x=[[2*z[0],z[2],z[5]],[z[2],2*z[1],z[7]],[z[5],z[7],2*z[4]]]
    y=[[0,-z[3],-z[6]],[z[3],0,-z[8]],[z[6],z[8],0]]
    assert pos([r+[-i for i in s] for r,s in zip(x,y)]+[s+r for r,s in zip(x,y)])
    return M
M=form()
# Each (row, column, real, imaginary) specifies a nonzero entry.
def units(n):
    for i in range(n):
        yield [(i,i,1,0)]
        for j in range(i):
            yield [(i,j,1,0),(j,i,1,0)]
            yield [(i,j,0,1),(j,i,0,-1)]
A=list(units(3))
def real_test():
    B=[u for u in A if u[0][3]==0]
    def pair(x,y):
        return sum(M[i][j]*(a*c-b*d) for i,f in enumerate(A)
            for j,g in enumerate(A)for l,p,a,b in f for q,r,c,d in g
            if (p,q,1,0) in x and (r,l,1,0) in y)
    C=[[pair(x,y) for x in B] for y in B]
    assert C==list(map(list,zip(*C))) and pos(C)
def dot(a,b):return sum(x*y*m for x,row in zip(a,M)for y,m in zip(b,row))
def point(i,j,k,rev):
    # Four times the reduced matrix at the interpolation nodes.
    x=i-2
    y=j-2
    S=[[(4,0),(2*x,2*y)],[(2*x,-2*y),(x*x+y*y+2*k,0)]]
    if rev:S=[r[::-1] for r in S[::-1]]
    def tr(f,i,j):
        a=b=0
        for l,p,c,d in f:
            if 0<=l-i<2 and 0<=p-j<2:
                u,v=S[p-j][l-i]
                a+=u*c-v*d
                b+=u*d+v*c
        return a,b
    a=[tr(f,0,0)[0] for f in A]
    b=[tr(f,1,1)[0] for f in A]
    c=[tr(f,0,1)[0] for f in A]
    e=[tr(f,0,1)[1] for f in A]
    ab,cc,ee=dot(a,b),dot(c,c),dot(e,e)
    # Symmetric matrix on (g00,g11,g01), stored by upper triangle.
    return (dot(a,a),cc+ee,2*dot(a,c),dot(b,b),2*dot(b,c),2*(cc+ab-ee))
T4=[[36,0,0,0,0],[-39,144,-108,48,-9],[26,-128,240,-128,26],
    [-9,48,-108,144,-39],[0,0,0,0,36]]
T2=[[2,0,0],[-1,4,-1],[0,0,2]]
def check_interp(T):
    n=len(T)-1
    for k,j in product(range(n+1),repeat=2):
        lhs=sum(T[k][i]*comb(n,j)*i**j*(n-i)**(n-j)for i in range(n+1))
        assert lhs==T[0][0]*n**n*(k==j)
dims=(5,5,3)
cells=list(product(*(range(n) for n in dims)))
@lru_cache(None)
def lines(axis):
    return [tuple(cells.index(idx[:axis]+(i,)+idx[axis+1:])for i in range(dims[axis]))
            for idx in cells if idx[axis]==0]
def transform(arr,T,axis):
    out=[None]*75
    for line in lines(axis):
        for idx,row in zip(line,T):
            nz=[(arr[t],w)for t,w in zip(line,row) if w]
            if len(nz)==1:
                a,w=nz[0]
                out[idx]=tuple(x*w for x in a)
            else:
                out[idx]=tuple(sum(a[j]*w for a,w in nz) for j in range(6))
    return out
def positive(q):
    a,b,c,d,e,f=q
    return a>0 and a*d>b*b and (a*d-b*b)*f+2*b*c*e-a*e*e-d*c*c>0
def splitmat(n):
    L=[[comb(i,j)*2**(n-i) if j<=i else 0 for j in range(n+1)]for i in range(n+1)]
    return (L,[r[::-1]for r in L[::-1]])
halves=[splitmat(n-1)for n in dims]
def verify(rev):
    arr=[point(i,j,k,rev)for i,j,k in cells]
    for axis,T in enumerate([T4,T4,T2]):arr=transform(arr,T,axis)
    stack=[(arr,0)]
    leaves=depth=0
    while stack:
        b,h=stack.pop()
        if all(map(positive,b)):
            leaves+=1; depth=max(h,depth);continue
        assert h<40, 'no certificate at this depth'
        axis=(0,1,2,0,1)[h%5]
        for T in halves[axis]:
            stack.append((transform(b,T,axis),h+1))
    return leaves,depth
if __name__=='__main__':
    assert __debug__, 'run without -O'
    real_test()
    check_interp(T4);check_interp(T2)
    print('Schur complement, positive kernel matrix, real restriction and interpolation verified')
    for rev in (False,True):
        print('chart',int(rev),'(boxes, maximum depth)',verify(rev))
