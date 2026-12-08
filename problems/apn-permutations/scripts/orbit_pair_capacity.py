import re
txt=open(''+__import__('os').path.join(__import__('os').path.dirname(__file__),'..','literature','bbl2020.txt')+'').read().split('\n')
def section(a,b): return ' '.join(txt[a-1:b])
# class lists: n=6 starts at "For n = 6" ... ; locate headings
idx={n:next(i for i,l in enumerate(txt) if re.search(rf'For n = {n}, we have the', l)) for n in (6,7,8)}
end8=next(i for i,l in enumerate(txt) if i>idx[8] and 'Algorithm 1' in l)
def items(start,stop):
    s=' '.join(txt[start+1:stop])
    s=re.sub(r'\s+',' ',s)
    parts=re.split(r'(?:(?<=\s)|^)(\d{1,2})\.\s+B\s*=',s)
    out={}
    for i in range(1,len(parts),2):
        out[int(parts[i])]='B ='+parts[i+1]
    return out
def poly(s):  # "X 7 + X 3 + 1" -> bitmask
    m=0
    for t in s.split('+'):
        t=t.strip()
        if t=='1': m|=1
        elif t=='X': m|=2
        else:
            e=re.fullmatch(r'X\s*(\d+)',t); m|=1<<int(e.group(1))
    return m
def blocks(expr):
    bl=[]
    for tok in re.split(r'⊕',expr):
        tok=tok.strip()
        mI=re.fullmatch(r'I\s*(\d+)',tok)
        if mI: bl+= [3]*int(mI.group(1)); continue   # I_k = k copies of Comp(X+1)
        mc=re.search(r'Comp\(([^)]*)\)',tok); bl.append(poly(mc.group(1)))
    return bl
def matrix(bl):  # BBL: ones on subdiagonal, coefficients in last column; blocks on low bits first
    cols=[]; off=0
    for p in bl:
        d=p.bit_length()-1
        for j in range(d):
            if j<d-1: c=1<<(off+j+1)
            else: c=sum(((p>>i)&1)<<(off+i) for i in range(d))
            cols.append(c)
        off+=d
    return cols
def ap(M,x):
    r=0
    for j,c in enumerate(M):
        if x>>j&1: r^=c
    return r
def rank(vs):
    basis={}
    for v in vs:
        while v:
            h=v.bit_length()-1
            if h in basis: v^=basis[h]
            else: basis[h]=v; break
    return len(basis)
def analyse(n,item):
    m=re.match(r'B = (.*?)\s+A = (.*)$',item.strip())
    if m: Bx,Ax=m.group(1),m.group(2)
    else:
        m=re.match(r'B = A = (.*)$',item.strip()); Bx=Ax=m.group(1)
    Ax=Ax.rstrip('. ').replace('.',''); Bx=Bx.rstrip('. ')
    A=matrix(blocks(Ax)); B=matrix(blocks(Bx)); N=1<<n
    assert len(A)==n and len(B)==n, (Ax,Bx)
    seen=set(); pairs=0; cells=set(); counts={}
    for x in range(N):
        if x in seen: continue
        orb=[x]; y=ap(A,x)
        while y!=x: orb.append(y); y=ap(A,y)
        seen.update(orb)
        L=len(orb); pairs+=L*(L-1)//2
        for i in range(L):
            for j in range(i+1,L):
                a=orb[i]^orb[j]; counts[a]=counts.get(a,0)+1
    rA=rank([ap(A,1<<j)^(1<<j) for j in range(n)]); rB=rank([ap(B,1<<j)^(1<<j) for j in range(n)])
    cap=((1<<rA)-1)*((1<<rB)-1)
    # finer per-row check: each input diff a in Im(I+A) holds <= 2^rB - 1 pairs
    rowviol=max(counts.values(),default=0) > (1<<rB)-1
    return pairs,cap,rowviol,rA,rB
tables={6:(idx[6],idx[7]),7:(idx[7],idx[8]),8:(idx[8],end8)}
# Table 1 verdicts (transcribed from bbl2020.txt lines ~1105-1140)
yes={6:{5},7:{1,4,5,7,8,9,10},8:set()}
open_={6:set(),7:{16,22,23},8:{22,30}}
for n,(a,b) in tables.items():
    its=items(a,b)
    print(f"n={n}: parsed {len(its)} classes")
    for k in sorted(its):
        try: pairs,cap,rowv,rA,rB=analyse(n,its[k])
        except Exception as e: print("  parse fail",k,its[k][:80],e); continue
        excl = pairs>cap or rowv
        tag = 'YES(BBL)' if k in yes[n] else ('OPEN(BBL)' if k in open_[n] else '')
        if excl or tag:
            print(f"  class {k:2d} {tag:9s} pairs={pairs:5d} cap={cap:6d} rowviol={rowv} rkA={rA} rkB={rB} -> {'EXCLUDED' if excl else 'not excluded'}")
