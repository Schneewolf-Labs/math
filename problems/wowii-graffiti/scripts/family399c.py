#!/usr/bin/env python3
"""Infinite family H_k against WOWII 399c: cocktail-party graph on pairs {x_i,y_i} (i<k; x_i,y_i
non-adjacent, all other pairs of Q adjacent), u_i adjacent to x_i and y_i, pendant p adjacent to x_0.
n = 3k+1. Claim: WP = k+2, M = {p}, gamma_2 = k+2, so RHS = (2/3)(k+2)+2 < gamma_2 for k >= 5.
Prints graph6 so the stand-alone checker check399c.py can recompute everything."""
import sys
def H(k):
    n=3*k+1; X=lambda i:i; Y=lambda i:k+i; U=lambda i:2*k+i; p=3*k
    E=set()
    Q=[X(i) for i in range(k)]+[Y(i) for i in range(k)]
    for a in Q:
        for b in Q:
            if a<b and not (b-a==k): E.add((a,b))
    for i in range(k): E.add((X(i),U(i))); E.add((Y(i),U(i)))
    E.add((X(0),p))
    return n,E
def g6(n,E):
    bits=[]
    for j in range(1,n):
        for i in range(j): bits.append(1 if (i,j) in E else 0)
    while len(bits)%6: bits.append(0)
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,bits[t:t+6])),2)) for t in range(0,len(bits),6))
for k in map(int,sys.argv[1:]):
    n,E=H(k); print(g6(n,E))
