#!/usr/bin/env python3
"""Stand-alone check of WOWII conjecture 399c on graph6 strings (stdin), from the register wording:
gamma_2 <= (2/3) WP(G) + 2|M|; WP(G) = largest k with k + d_k <= n for the nondecreasing degree
sequence d_1 <= ... <= d_n (register def 113); M = vertices of minimum local independence
lambda(v) = alpha(G[N(v)]) (def 4); gamma_2 = 2-domination number (def 90)."""
import sys
from fractions import Fraction
from itertools import combinations
def g6(s):
    b=[ord(c)-63 for c in s.strip()]; n=b[0]; bits=[]
    for x in b[1:]: bits += [(x>>k)&1 for k in (5,4,3,2,1,0)]
    adj={v:set() for v in range(n)}; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k+=1
    return n,adj
def connected(n,adj):
    seen={0}; st=[0]
    while st:
        u=st.pop()
        for w in adj[u]:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen)==n
def gamma2(n,adj):
    for k in range(0,n+1):
        for D in combinations(range(n),k):
            Ds=set(D)
            if all(v in Ds or len(adj[v]&Ds)>=2 for v in range(n)): return k,D
def alpha(S,adj):
    S=sorted(S)
    for k in range(len(S),0,-1):
        for I in combinations(S,k):
            if all(b not in adj[a] for a,b in combinations(I,2)): return k
    return 0
for line in sys.stdin:
    s=line.strip()
    if not s: continue
    n,adj=g6(s); assert connected(n,adj) and n>2
    d=sorted(len(adj[v]) for v in adj)
    WP=max([k for k in range(1,n+1) if k+d[k-1]<=n], default=0)
    lam={v:alpha(adj[v],adj) for v in adj}; lmin=min(lam.values()); M=[v for v in adj if lam[v]==lmin]
    g2,D2=gamma2(n,adj); rhs=Fraction(2,3)*WP+2*len(M)
    print(s,f"n={n} m={sum(d)//2} degs={d} WP={WP} lambda={[lam[v] for v in range(n)]} M={M} gamma_2={g2} {D2} RHS={rhs}","VIOLATION" if g2>rhs else "ok")
    if '-v' in sys.argv:
        for v in range(n): print("   ",v,sorted(adj[v]))
