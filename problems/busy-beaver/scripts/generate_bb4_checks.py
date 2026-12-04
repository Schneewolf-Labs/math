#!/usr/bin/env python3
"""Emit packed BB4 certificates and cost-partitioned kernel proofs.

Certificate closure, bounded tree reductions, and partition assembly have
separate file budgets. Large certificates share packed data and import only
the closure facts each proof batch needs. No generated verdict is trusted.
"""
import argparse
import gzip
import json
from pathlib import Path
import re
import bb4_survey as survey
import bb4_tnf2 as tnf

ROOT=Path(__file__).resolve().parents[3]
HEADER='import SchneewolfMath.BusyBeaver.BB4Partition\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'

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

def pack(values,bits):
    result=0
    for value in reversed(values):result=(result<<bits)|value
    return result

def machine_code(p):
    digits=[]
    for a in p:
        w,d,q=a or (0,-1,None)
        digits.append((2*w+(d==1))*5+(0 if q is None else q+1))
    result=0
    for digit in reversed(digits):result=result*20+digit
    return result

def emit_certificate(index,row,lines,chunk=64):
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
    bits=max(1,max(remap.values()).bit_length())
    rows=[[q,remap[h],[remap[x] for x in l],[remap[x] for x in r],remap[w]] for q,h,l,r,w in cert['configs']]
    rows.sort(key=hash_local)
    assert len({hash_local(r) for r in rows})==len(rows)
    def packed_local(row):
        q,h,l,r,w=row
        return q+4*pack([h,w,*l,*r],bits)
    size=2+(2+2*cert['width'])*bits
    def preorder(rs):
        if not rs:return []
        m=len(rs)//2
        return [packed_local(rs[m])]+preorder(rs[:m])+preorder(rs[m+1:])
    def local_term(row):return f'(unpackLocal4 {cert["width"]} {bits} {packed_local(row)})'
    lines.append(f'noncomputable def {prefix}M : Machine 4 := unpackMachine4 {machine_code(p)}\n')
    proof_nodes=[]
    def trees(rs,suffix):
        name=prefix+'t'+suffix
        if len(rs)<=chunk:
            data=pack(preorder(rs),size)
            lines.append(f'noncomputable def {name} : GhostNGram.LocalTree 4 := unpackTree4 {cert["width"]} {bits} {len(rs).bit_length()} {len(rs)} 0x{data:x}\n')
            proof_nodes.append((name,None))
        else:
            m=len(rs)//2
            l=trees(rs[:m],suffix+'l');r=trees(rs[m+1:],suffix+'r')
            lines.append(f'noncomputable def {name} : GhostNGram.LocalTree 4 := .node {local_term(rs[m])} {l} {r}\n')
            proof_nodes.append((name,(local_term(rs[m]),l,r)))
        return name
    tree=trees(rows,'')
    windows=[]
    for side in ['left','right']:
        data=pack([remap[x] for g in cert[side] for x in g],bits)
        windows.append(f'(unpackWindows {len(cert[side])} {cert["width"]} {bits} 0x{data:x})')
    lines.append(f'noncomputable def {prefix}S : GhostNGram.Certificate 4 := ⟨{windows[0]}, {windows[1]}, {tree}⟩\n')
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

def cert_work(row):
    if row['kind']=='hard':return 1
    c=row['certificate']
    return len(c['configs'])*(len(c['left'])+len(c['right'])+2)*c['width']

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates',type=Path,required=True)
    parser.add_argument('--output',type=Path,default=ROOT/'SchneewolfMath/BusyBeaver/BB4')
    parser.add_argument('--only',type=int)
    parser.add_argument('--certificate-work',type=int,default=60000)
    parser.add_argument('--check-work',type=int,default=40000)
    parser.add_argument('--tree-nodes',type=int,default=32)
    parser.add_argument('--module-nodes',type=int,default=256)
    parser.add_argument('--join-nodes',type=int,default=24)
    args=parser.parse_args()
    if (args.output/'merged-manifest.json').exists():
        parser.error('merged layout: generate split sources into a separate --output directory, then use merge_bb4_modules.py')
    args.output.mkdir(parents=True,exist_ok=True)
    records={}
    for file in sorted(args.certificates.glob('*.jsonl.gz')):
        for line in gzip.open(file,'rt'):
            row=json.loads(line)
            if row['kind'] in ('ngram','hard'):records[row['machine']]=row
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
    expand(root)
    stats=[]
    for index,node in enumerate(frontier):
        if args.only is not None and index != args.only:continue
        prefix=f'Part{index:03d}';ns=f'SchneewolfMath.BusyBeaver.BB4.{prefix}'
        modules=[]
        def write(suffix,body,imports=()):
            name=prefix+suffix
            source=''.join(f'import SchneewolfMath.BusyBeaver.BB4.{m}\n' for m in sorted(set(imports)))
            source+=HEADER+f'namespace {ns}\n'+''.join(body)+f'end {ns}\n'
            (args.output/(name+'.lean')).write_text(source)
            modules.append(dict(module=name,bytes=len(source.encode())))
            return name
        nodes=[];rows=[]
        def tree(node):
            t=dict(node=node,id=len(nodes),children=[],size=1)
            nodes.append(t);sel=selected(node)
            if sel is None:
                name=survey.verify.machine_string(node[0])
                if name in records:rows.append(records.pop(name))
            else:
                for a,c in sel[1]:
                    child=tree(c);t['children'].append((a,child));t['size']+=child['size']
            return t
        top=tree(node)
        # Independently checked certificates, packed by estimated closure work.
        certificate_modules=[];entries=[];batch=[];batchwork=0;batchindex=0
        def flush():
            nonlocal batch,batchwork,batchindex
            if batch:
                certificate_modules.append(write(f'Cert{batchindex:03d}',batch))
                batchindex+=1;batch=[];batchwork=0
        for j,row in enumerate(rows):
            work=cert_work(row);name=f'c{j}'
            entries.append((key(survey.parse(row['machine'])),name))
            if work<=args.certificate_work and (row['kind']=='hard' or len(row['certificate']['configs'])<=256):
                if batchwork+work>args.certificate_work:flush()
                emit_certificate(j,row,batch,chunk=16);batchwork+=work
                continue
            flush()
            # Large certificates share one data module; proof batches release
            # kernel reduction caches between modules. Import only actual proof
            # dependencies, so independent branches can compile concurrently.
            lines=[];emit_certificate(j,row,lines,chunk=8)
            source=''.join(lines);at=source.index('theorem ')
            final=source.index(f'noncomputable def {name} :')
            data=write(f'C{j:05d}Data',[source[:at]])
            blocks=re.split(r'(?=^theorem )',source[at:final],flags=re.M)
            c=row['certificate'];unit=(len(c['left'])+len(c['right'])+2)*c['width']
            checks=[];cost=0;ci=0;owners={}
            def check_flush():
                nonlocal checks,cost,ci
                if not checks:return
                names={re.match(r'theorem (\w+)',b)[1] for b in checks}
                references=set(re.findall(r'\b(c\d+t[lr]*_closed)\b',''.join(checks)))
                imports=[data]+[owners[r] for r in references-names]
                mod=write(f'C{j:05d}Check{ci:03d}',checks,imports)
                for name in names:owners[name]=mod
                ci+=1;checks=[];cost=0
            for block in blocks:
                if not block:continue
                # Bound primitive reduction work; proof composition is cheap.
                amount=unit*(1 if 'exact ghost_closed_node' in block else 8)
                if checks and cost+amount>args.check_work:check_flush()
                checks.append(block);cost+=amount
            check_flush()
            certificate_modules.append(write(f'C{j:05d}Done',[source[final:]],[owners[name+'t_closed']]))
        flush()
        dbmodule=write('DB',['noncomputable def db : CertificateDB4 := '+database(sorted(entries))+'\n'],certificate_modules)
        # Choose bounded Boolean reductions first, then pack several disjoint
        # blocks into a file by total node cost, independently of tree depth.
        cuts=[]
        def cut(t):
            if t['size']<=args.tree_nodes:cuts.append(t);t['cut']=True
            else:
                for _,c in t['children']:cut(c)
        cut(top)
        source_for={};body=[];group=[];cost=0;ti=0
        def tree_flush():
            nonlocal body,group,cost,ti
            if body:
                mod=write(f'Tree{ti:03d}',body,[dbmodule]);ti+=1
                for t in group:source_for[t['id']]=mod
                body=[];group=[];cost=0
        for t in cuts:
            if body and cost+t['size']>args.module_nodes:tree_flush()
            ident=t['id'];seed=f'p{ident}'
            body.append(f'noncomputable def {seed} : PartialMachine 4 := unpackPartial4 {key(t["node"][0])}\n')
            body.append(f'theorem b{ident} : {statement(t["node"],seed)} :=\n  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)\n')
            group.append(t);cost+=t['size']
        tree_flush()
        # Reassemble arbitrary checked blocks through the proved partition
        # checker. Batches are separated at depth boundaries for acyclic imports.
        ji=0
        for depth in range(7,-1,-1):
            waiting=[t for t in nodes if t['node'][3]==depth and t['id'] not in source_for]
            # Descendants inside a checked cut need no separate theorem.
            waiting=[t for t in waiting if t['size']>args.tree_nodes]
            for offset in range(0,len(waiting),args.join_nodes):
                group=waiting[offset:offset+args.join_nodes];body=[];imports=[]
                for t in group:
                    ident=t['id'];seed=f'p{ident}';parts=[]
                    for _,c in t['children']:
                        k=key(c['node'][0]);cid=c['id'];imports.append(source_for[cid])
                        payload=f'⟨{8-c["node"][3]},{c["node"][1]},false,p{cid},b{cid}⟩'
                        parts.append((k,payload))
                    body.append(f'noncomputable def {seed} : PartialMachine 4 := unpackPartial4 {key(t["node"][0])}\n')
                    body.append(f'noncomputable def d{ident} : SubtreeDB4 := '+database(sorted(parts))+'\n')
                    body.append(f'theorem b{ident} : {statement(t["node"],seed)} :=\n  checkPartition4_sound d{ident} _ _ _ _ (by decide +kernel)\n')
                mod=write(f'Join{ji:03d}',body,imports);ji+=1
                for t in group:source_for[t['id']]=mod
        write('',[f'noncomputable def seed : PartialMachine 4 := p0\n',f'theorem bound : {statement(node,"seed")} := b0\n'],[source_for[0]])
        # Remove only obsolete generated files for this exact prefix. Their
        # replacements have all been written before this cleanup.
        keep={m['module'] for m in modules}
        for old in args.output.glob(prefix+'*.lean'):
            if old.stem not in keep:old.unlink()
        stats.append(dict(part=prefix,certificates=len(rows),nodes=top['size'],blocks=len(cuts),modules=modules))
        print(json.dumps({k:v for k,v in stats[-1].items() if k!='modules'}|{'modules':len(modules)}),flush=True)
    if args.only is None:
        assert not records,len(records)
        lines=[f'import SchneewolfMath.BusyBeaver.BB4.Part{i:03d}\n' for i in range(len(frontier))]
        lines+=['import SchneewolfMath.BusyBeaver.Champions\n','\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n\nnamespace SchneewolfMath.BusyBeaver\n']
        for i in reversed(range(len(parents))):
            node,children=parents[i]
            lines.append(f'noncomputable def root{i} : PartialMachine 4 := '+('emptyPartial' if i==0 else f'unpackPartial4 {key(node[0])}')+'\n')
            assemble(f'root{i}_bound',node,f'root{i}',children,lines)
        lines.append('theorem bb4 : BB 4 107 := ⟨⟨champion4, champion4_halts⟩, subtree4_upper root0_bound⟩\n')
        lines.append('end SchneewolfMath.BusyBeaver\n')
        (args.output.parent/'BB4.lean').write_text(''.join(lines))
    manifest=dict(options=vars(args)|{'certificates':str(args.certificates),'output':str(args.output)},parts=stats)
    (args.output/('manifest.json' if args.only is None else f'Part{args.only:03d}.json')).write_text(json.dumps(manifest,indent=2)+'\n')
    print('GENERATED',sum(len(s['modules']) for s in stats),'modules',flush=True)

if __name__=='__main__':main()
