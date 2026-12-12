#!/usr/bin/env python3
"""Stand-alone check of WOWII conjecture 402 on graph6 strings (stdin), written from the source statement:
gamma_2 <= 2*( isolates(G[A_delta]) + |{v : |N(v) ∩ A_Delta| = 1}| + gamma_t )."""
import sys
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
def gammat(n,adj):
    for k in range(1,n+1):
        for D in combinations(range(n),k):
            Ds=set(D)
            if all(len(adj[v]&Ds)>=1 for v in range(n)): return k,D
for line in sys.stdin:
    s=line.strip()
    if not s: continue
    n,adj=g6(s); deg={v:len(adj[v]) for v in adj}
    assert connected(n,adj) and n>2
    dmin=min(deg.values()); dmax=max(deg.values())
    Ad={v for v in adj if deg[v]==dmin}; AD={v for v in adj if deg[v]==dmax}
    iso=sum(1 for v in Ad if not (adj[v]&Ad))
    one=sum(1 for v in adj if len(adj[v]&AD)==1)
    g2,D2=gamma2(n,adj); gt,Dt=gammat(n,adj)
    rhs=2*(iso+one+gt)
    print(s, f"n={n} m={sum(deg.values())//2} degs={sorted(deg.values())} A_delta={sorted(Ad)} A_Delta={sorted(AD)} isolates={iso} one={one} gamma_t={gt} {Dt} gamma_2={g2} {D2} RHS={rhs}", "VIOLATION" if g2>rhs else "ok")
    if '-v' in sys.argv:
        for v in range(n): print("   ",v,sorted(adj[v]))
