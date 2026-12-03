#!/usr/bin/env python3
"""Emit split BB4 kernel certificates and slim-tree assembly from untrusted JSONL.

Every ghost certificate is checked independently. Tree reductions only compare
live table entries against already proved nonhalters. Prefix modules use separate
fourth-action checks; large certificate closures are split into <=64-local checks.
"""
import argparse
import gzip
import json
from pathlib import Path
import time
import bb4_survey as survey
import bb4_tnf2 as tnf

ROOT=Path(__file__).resolve().parents[3]
HEADER='import SchneewolfMath.BusyBeaver.BB4Check\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'

def action(a):
    if a is None:return 'none'
    w,d,q=a
    return f'({str(bool(w)).lower()}, .{"R" if d==1 else "L"}, '+('none' if q is None else f'some {q}')+')'

def table(p,partial=True):
    aa=[('none' if a is None else 'some '+action(a)) if partial else action(a or (0,-1,None)) for a in p]
    rows=[f'(if b then {aa[i+1]} else {aa[i]})' for i in range(0,8,2)]
    return 'fun q b => if q.val = 0 then '+rows[0]+' else if q.val = 1 then '+rows[1]+' else if q.val = 2 then '+rows[2]+' else '+rows[3]

def key(p):
    result=0
    for a in reversed(p):
        digit=0 if a is None else 1+((2*a[0])+(a[1]==1))*5+(0 if a[2] is None else a[2]+1)
        result=result*21+digit
    return result

def li(xs):return '['+','.join(map(str,xs))+']'

def hash_local(row):
    q,h,l,r,w=row
    v=q
    for x in [h,*l,*r]:v=v*65537+x
    return v

def local(row):
    q,h,l,r,w=row
    return f'⟨{q},{h},{li(l)},{li(r)},{w}⟩'

def emit_certificate(index,row,lines):
    prefix=f'c{index}'
    p=survey.parse(row['machine'])
    if row['kind']=='hard':
        num=row['index']
        lines.append(f'noncomputable def {prefix} : VerifiedNonhalting4 := ⟨BB4Hard.M{num}, BB4Hard.m{num}_nonhalting⟩\n')
        return prefix
    cert=row['certificate']; width=cert['width']-1
    symbols={0}
    for q,h,l,r,w in cert['configs']:symbols.update([h,w,*l,*r])
    for g in cert['left']+cert['right']:symbols.update(g)
    remap={s:2*i+s%2 for i,s in enumerate(sorted(symbols))}
    assert remap[0]==0 and max(remap.values())<65537
    rows=[[q,remap[h],[remap[x] for x in l],[remap[x] for x in r],remap[w]] for q,h,l,r,w in cert['configs']]
    rows.sort(key=hash_local)
    assert len({hash_local(r) for r in rows})==len(rows)
    left=[li([remap[x] for x in g]) for g in cert['left']]
    right=[li([remap[x] for x in g]) for g in cert['right']]
    lines.append(f'noncomputable def {prefix}M : Machine 4 := {table(p,False)}\n')
    def raw(rs):
        if not rs:return '.empty'
        m=len(rs)//2
        return f'(.node {local(rs[m])} {raw(rs[:m])} {raw(rs[m+1:])})'
    proof_nodes=[]
    def trees(rs,suffix):
        name=prefix+'t'+suffix
        if len(rs)<=64:
            lines.append(f'noncomputable def {name} : GhostNGram.LocalTree 4 := {raw(rs)}\n')
            proof_nodes.append((name,None))
        else:
            m=len(rs)//2
            l=trees(rs[:m],suffix+'l');r=trees(rs[m+1:],suffix+'r')
            lines.append(f'noncomputable def {name} : GhostNGram.LocalTree 4 := .node {local(rs[m])} {l} {r}\n')
            proof_nodes.append((name,(local(rs[m]),l,r)))
        return name
    tree=trees(rows,'')
    lines.append(f'noncomputable def {prefix}S : GhostNGram.Certificate 4 := ⟨['+','.join(left)+'],['+','.join(right)+f'],{tree}⟩\n')
    for name,parts in proof_nodes:
        lines.append(f'theorem {name}_closed : every (GhostNGram.checkLocal {prefix}M {prefix}S {width}) {name}.values = true := by\n')
        if parts is None:lines.append('  decide +kernel\n')
        else:
            a,l,r=parts
            lines.append(f'  exact ghost_closed_node _ {a} {l} {r} (by decide +kernel) {l}_closed {r}_closed\n')
    lines.append(f'noncomputable def {prefix} : VerifiedNonhalting4 := ⟨{prefix}M,\n  GhostNGram.check_neverHalts {prefix}M {prefix}S {width}\n    (ghost_check_of_parts _ _ _ (by decide +kernel) {tree}_closed)⟩\n')
    return prefix

def database(entries):
    if not entries:return '.empty'
    m=len(entries)//2;k,name=entries[m]
    return f'(.node {k} {name} {database(entries[:m])} {database(entries[m+1:])})'

def selected(node):
    p,intro,cfg,depth=node
    v,q,cfg=survey.run(p,107,cfg)
    if v!='query':return None
    children=[]
    for a in tnf.choices(4,intro,8-depth,depth==0):
        if a[2] is None:continue
        child=list(p);child[q]=a
        children.append((a,(tuple(child),max(intro,a[2]+1),cfg,depth+1)))
    return q,children

def statement(node,pname):
    return f'SubtreeBound4 {8-node[3]} {node[1]} {str(node[3]==0).lower()} {pname}'

def equality_proof():
    return 'by\n        funext q b\n        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl'

def assemble(name,node,pname,childnames,lines):
    q,children=selected(node)
    lines.append(f'theorem {name} : {statement(node,pname)} := by\n')
    lines.append(f'  have query : firstQuery {pname} 107 initial = some ({q//2}, {str(bool(q%2)).lower()}) := by decide +kernel\n')
    lines.append('  apply subtree4_of_children\n  · intro h; rw [query] at h; cases h\n')
    lines.append('  · intro q b h hf a ha\n    rw [query] at h\n    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)\n')
    actions=[action(a) for a,_ in children]
    if not actions:
        lines.append('    contradiction\n');return
    lines.append('    change a ∈ ['+','.join(actions)+'] at ha\n')
    lines.append('    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha\n')
    lines.append('    rcases ha with '+' | '.join(['rfl']*len(actions))+'\n')
    for (a,child),(childname,cp) in zip(children,childnames):
        lines.append(f'    · have eq : defineAction {pname} {q//2} {str(bool(q%2)).lower()} {action(a)} = {cp} := {equality_proof()}\n')
        lines.append(f'      simpa only [eq] using {childname}\n')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates',type=Path,required=True)
    parser.add_argument('--output',type=Path,default=ROOT/'SchneewolfMath/BusyBeaver/BB4')
    parser.add_argument('--sample',action='store_true')
    parser.add_argument('--only',type=int,help='emit one frontier module for profiling')
    parser.add_argument('--tree-depth',type=int,default=5)
    args=parser.parse_args();args.output.mkdir(parents=True,exist_ok=True)
    records={}
    for file in sorted(args.certificates.glob('*.jsonl.gz')):
        for line in gzip.open(file,'rt'):
            row=json.loads(line)
            if row['kind'] in ('ngram','hard'):records[row['machine']]=row
    if args.sample:
        row=max((r for r in records.values() if r['kind']=='ngram'),key=lambda r:len(r['certificate']['configs']))
        lines=[HEADER,'namespace SchneewolfMath.BusyBeaver.BB4Sample\n']
        emit_certificate(0,row,lines);lines.append('end SchneewolfMath.BusyBeaver.BB4Sample\n')
        (args.output/'Sample.lean').write_text(''.join(lines));print('sample',row['machine'],flush=True);return
    frontier=[]; parents=[]
    def expand(node):
        sel=selected(node)
        if node[3]>=3 or sel is None:
            index=len(frontier);frontier.append(node)
            return f'SchneewolfMath.BusyBeaver.BB4.Part{index:03d}.bound',f'SchneewolfMath.BusyBeaver.BB4.Part{index:03d}.seed'
        index=len(parents);parents.append(None)
        children=[expand(c) for _,c in sel[1]]
        parents[index]=(node,children)
        return f'root{index}_bound',f'root{index}'
    root=((None,)*8,1,(0,0,0,0),0)
    rootname,rootp=expand(root)
    stats=[]
    for index,node in enumerate(frontier):
        if args.only is not None and index != args.only: continue
        p,intro,cfg,depth=node;rows=[]
        def leaf(partial,verdict,detail):
            name=survey.verify.machine_string(partial)
            if name in records:rows.append(records.pop(name))
        tnf.visit(4,107,list(p),intro,cfg,leaf,lambda *args:None)
        ns=f'SchneewolfMath.BusyBeaver.BB4.Part{index:03d}'
        lines=[HEADER,f'namespace {ns}\n']
        entries=[]
        for j,row in enumerate(rows):
            name=emit_certificate(j,row,lines);entries.append((key(survey.parse(row['machine'])),name))
        lines.append('noncomputable def db : CertificateDB4 := '+database(sorted(entries))+'\n')
        def emit_tree(node,suffix=''):
            pname='seed' if not suffix else 'p'+suffix
            bname='bound'+suffix
            lines.append(f'noncomputable def {pname} : PartialMachine 4 := '+table(node[0])+'\n')
            sel=selected(node)
            if node[3]>=args.tree_depth or sel is None or not sel[1]:
                lines.append(f'theorem {bname} : {statement(node,pname)} :=\n  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)\n')
            else:
                children=[emit_tree(child,suffix+'_'+str(j)) for j,(_,child) in enumerate(sel[1])]
                assemble(bname,node,pname,children,lines)
            return bname,pname
        emit_tree(node)
        lines.append(f'end {ns}\n')
        text=''.join(lines);(args.output/f'Part{index:03d}.lean').write_text(text)
        stats.append(dict(module=f'Part{index:03d}',certificates=len(rows),bytes=len(text)))
        print(json.dumps(stats[-1]),flush=True)
    if args.only is not None: return
    assert not records,len(records)
    lines=[f'import SchneewolfMath.BusyBeaver.BB4.Part{i:03d}\n' for i in range(len(frontier))]
    lines+=['import SchneewolfMath.BusyBeaver.Champions\n','\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n\nnamespace SchneewolfMath.BusyBeaver\n']
    for i in reversed(range(len(parents))):
        node,children=parents[i]
        lines.append(f'noncomputable def root{i} : PartialMachine 4 := '+('emptyPartial' if i==0 else table(node[0]))+'\n')
        assemble(f'root{i}_bound',node,f'root{i}',children,lines)
    lines.append('theorem bb4 : BB 4 107 := ⟨⟨champion4, champion4_halts⟩, subtree4_upper root0_bound⟩\n')
    lines.append('end SchneewolfMath.BusyBeaver\n')
    (args.output.parent/'BB4.lean').write_text(''.join(lines))
    (args.output/'manifest.json').write_text(json.dumps(dict(modules=stats),indent=2)+'\n')
    print('GENERATED',len(frontier),'modules',flush=True)

if __name__=='__main__':main()
