#!/usr/bin/env python3
"""Detached cold BB4 build with measured RSS and adaptive tree splitting.

Run under setsid nohup. Certificate/data checking always remains in Lean's
kernel. This supervisor only regenerates an RSS-limited Part module at a deeper
split; any other error stops with its diagnostics intact.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[3]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--profile',type=Path,required=True)
    parser.add_argument('--certificates',type=Path,required=True)
    parser.add_argument('--cold',action='store_true')
    args=parser.parse_args();args.profile.mkdir(parents=True,exist_ok=False)
    os.chdir(ROOT)
    os.environ['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+os.environ['PATH']
    os.environ['LEAN_NUM_THREADS']='1'
    if args.cold:subprocess.run(['lake','clean'],check=True)
    depth={};attempt=0
    while True:
        directory=args.profile/f'attempt-{attempt:03d}'
        command=[sys.executable,'scripts/build_lean.py','--jobs','4','--profile',str(directory),
                 '--max-rss-mib','3240','--enforce-rss','--target','SchneewolfMath.BusyBeaver.BB4']
        print('BUILD',attempt,flush=True)
        p=subprocess.run(command)
        result=json.loads((directory/'results.json').read_text())
        if p.returncode==0:break
        failed=[r for r in result['results'] if r['rc']]
        if not failed:raise SystemExit(p.returncode)
        for row in failed:
            module=row['module'];match=re.fullmatch(r'SchneewolfMath.BusyBeaver.BB4.Part(\d+)',module)
            log=(directory/(module+'.log')).read_text()
            if match is None or not any(marker in log for marker in ('RSS guard:', 'Stack overflow detected')):
                print('UNRESOLVED BUILD ERROR:',module,flush=True);raise SystemExit(1)
            index=int(match[1]);new_depth=depth.get(index,5)+1
            if new_depth>7:
                print('RSS LIMIT AT MAXIMUM SPLIT:',module,flush=True);raise SystemExit(1)
            print('RESPLIT',module,new_depth,flush=True)
            subprocess.run([sys.executable,'problems/busy-beaver/scripts/generate_bb4_checks.py',
                '--certificates',str(args.certificates),'--only',str(index),
                '--tree-depth',str(new_depth)],check=True)
            depth[index]=new_depth
        (args.profile/'splits.json').write_text(json.dumps(depth,indent=2)+'\n')
        attempt+=1
    print('BB4 MODULES PASSED; BUILD REMAINING LIBRARY',flush=True)
    subprocess.run([sys.executable,'scripts/build_lean.py','--jobs','4','--profile',
        str(args.profile/'remaining'),'--max-rss-mib','3240','--enforce-rss'],check=True)
    subprocess.run(['./scripts/verify_lean.sh'],check=True)
    with (args.profile/'bb4-axioms.txt').open('w') as out:
        subprocess.run(['lake','env','lean','problems/busy-beaver/scripts/inspect_bb4_final.lean'],stdout=out,check=True)
    print((args.profile/'bb4-axioms.txt').read_text(),flush=True)
    print('COMPLETE',flush=True)

if __name__=='__main__':main()
