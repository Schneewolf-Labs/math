import random, itertools
n=8
def A(x):  # class 30: I2 + swap(2,3)+swap(4,5)+swap(6,7)
    y=x&3
    for a,b in ((2,3),(4,5),(6,7)):
        y|=((x>>a)&1)<<b | ((x>>b)&1)<<a
    return y
# matrices as list of column images (col j = image of e_j)
def apply(M,x):
    r=0
    for j in range(n):
        if x>>j&1: r^=M[j]
    return r
Acols=[A(1<<j) for j in range(n)]
# solve LA=AL over F2: unknowns L[j] bits -> 64 vars; build basis by brute linear algebra
basis=[]
def commutes(M): return all(apply(M,Acols[j])==A(M[j]) for j in range(n))
# commuting algebra is a subspace; find it via kernel of linear map vec(L) -> vec(LA+AL)
def vecmap(v):
    M=[(v>>(8*j))&255 for j in range(n)]
    out=0
    for j in range(n):
        out|=(apply(M,Acols[j])^A(M[j]))<<(8*j)
    return out
# gaussian elimination for kernel
rows=[]  # images of unit vectors
imgs=[vecmap(1<<k) for k in range(64)]
# kernel of 64x64 matrix: columns = imgs
piv={}; comb={}
kernel=[]
for k in range(64):
    v=imgs[k]; c=1<<k
    while v:
        h=v.bit_length()-1
        if h in piv:
            v^=piv[h][0]; c^=piv[h][1]
        else:
            piv[h]=(v,c); break
    if v==0: kernel.append(c)
print("dim commutant algebra =",len(kernel))
def tomat(v): return [(v>>(8*j))&255 for j in range(n)]
def invertible(M):
    rows=list(M); r=0
    basis={}
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h in basis: v^=basis[h]
            else: basis[h]=v; break
        if v==0: return False
    return True
Fix=[x for x in range(256) if A(x)==x]
W=sorted({x^A(x) for x in range(256)})
print("|Fix|",len(Fix),"|W|",len(W), "W subset Fix", set(W)<=set(Fix))
fb=[1|0,2,0b1100,0b110000,0b11000000]  # basis of Fix: e0,e1,e2+e3,e4+e5,e6+e7
def coords(x):  # x in Fix -> 5-bit coords
    return (x&1)|((x>>1)&1)<<1|((x>>2)&1)<<2|((x>>4)&1)<<3|((x>>6)&1)<<4
def restrict(M): return tuple(coords(apply(M,b)) for b in fb)
random.seed(1); gens=set()
cnt=0
while len(gens)<40:
    v=0
    for k in kernel:
        if random.random()<.5: v^=k
    M=tomat(v)
    if invertible(M): gens.add(restrict(M))
def compose(P,Q):  # P∘Q on 5-dim, col form
    def ap(P,x):
        r=0
        for j in range(5):
            if x>>j&1: r^=P[j]
        return r
    return tuple(ap(P,Q[j]) for j in range(5))
I=tuple(1<<j for j in range(5))
seen={I}; frontier=[I]; gens=list(gens)
while frontier:
    nf=[]
    for g in frontier:
        for h in gens:
            k=compose(h,g)
            if k not in seen: seen.add(k); nf.append(k)
    frontier=nf
print("|restriction image| =",len(seen))
Wc={coords(w) for w in W}
def ap5(P,x):
    r=0
    for j in range(5):
        if x>>j&1: r^=P[j]
    return r
print("all preserve W:", all({ap5(g,w) for w in Wc}==Wc for g in seen))
# |P| = stabilizer of a 3-dim subspace in GL(5,2)
gl5=1
for i in range(5): gl5*= (32-2**i)
print("|GL5|",gl5,"|P| expected", gl5//155)
