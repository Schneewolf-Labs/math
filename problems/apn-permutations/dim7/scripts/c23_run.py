#!/usr/bin/env python3
"""Partition/resume the exact validated tree, only after the <=1500h gate.

Each capped unfinished subtree is partitioned one level deeper. Completed
prefixes are never rerun. A crash can repeat an unfinished prefix, never omit
one. Atomic manifest writes and an advisory lock prevent overlapping resumes.
"""
import argparse
import concurrent.futures
import fcntl
import gzip
import os
import signal
import threading
import time
from c23_common import *
from c23_measure import inspect_solution

LOCK=threading.RLock()
STOP=threading.Event()
RUNNING=set()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=['resume'])
    parser.add_argument('binary')
    parser.add_argument('--workers',type=int,default=12)
    parser.add_argument('--directory',type=pathlib.Path,default=OUT/'full')
    args=parser.parse_args()
    if not 1<=args.workers<=20:parser.error('workers must be between 1 and 20')
    binary=str(pathlib.Path(args.binary).resolve())
    gate=json.loads((OUT/'validation.json').read_text())
    decision=json.loads((OUT/'decision.json').read_text())
    hashes=provenance(binary)
    assert gate['passed'] and decision['eligible'] and decision['projected_core_hours']<=1500
    for artifact in (gate,decision):assert all(artifact[k]==v for k,v in hashes.items())
    root=args.directory.resolve();root.mkdir(parents=True,exist_ok=True)
    lockfile=(root/'run.lock').open('w')
    fcntl.flock(lockfile,fcntl.LOCK_EX|fcntl.LOCK_NB)
    stopfile=root/'STOP'
    stopfile.unlink(missing_ok=True)  # Explicit resume consumes a previous stop request.
    path=root/'manifest.json'
    journalpath=root/'journal.jsonl'
    cpus=sorted(os.sched_getaffinity(0))[:args.workers]
    assert len(cpus)>=args.workers
    if path.exists():
        manifest=json.loads(path.read_text())
        assert all(manifest[k]==v for k,v in hashes.items())
        if manifest['status']=='solution_found' or (OUT/'APN_SOLUTION.json').exists():
            raise SystemExit('A saved APN solution exists; inspect it before any more search.')
        if journalpath.exists():
            for line in journalpath.read_bytes().splitlines(keepends=True):
                if not line.endswith(b'\n'):
                    break  # Only an unfinished final write can be ignored.
                event=json.loads(line)
                manifest['prefixes'].update(event['entries'])
        for record in manifest['prefixes'].values():
            if record['status'] in ('running','interrupted','error'):record['status']='pending'
    else:
        manifest={**hashes,'status':'partitioning','prefixes':{},'initial_partition':None,
            'threshold_core_hours':1500,'projected_core_hours':decision['projected_core_hours'],
            'initial_minimum_subtrees':2000,'stop_on_first_solution':True}
    manifest['prefixes']=dict(sorted(manifest['prefixes'].items(),key=lambda item:hashlib.sha256(bytes(item[1]['prefix'])).digest()))
    manifest['schedule']='SHA256(prefix) order for deterministic dispersion'
    manifest.update(workers=args.workers,cpus=cpus,pid=os.getpid(),updated=time.time(),
        stop_command=f'touch {root}/STOP',
        resume=f'python3 problems/apn-permutations/dim7/scripts/c23_run.py resume {binary} --workers {args.workers} --directory {root}')
    journal=journalpath.open('a+')
    last_snapshot=0.0
    def persist(entries=(),force=False):
        nonlocal last_snapshot
        # Durable per-prefix transitions, compact snapshots at most once/min.
        # Replay is idempotent if a crash follows rename but precedes truncate.
        if entries:
            event={'entries':{k:manifest['prefixes'][k] for k in entries}}
            journal.write(json.dumps(event,separators=(',',':'))+'\n')
            journal.flush();os.fsync(journal.fileno())
        if force or time.monotonic()-last_snapshot>=60:
            manifest['updated']=time.time()
            tmp=path.with_suffix('.json.tmp')
            with tmp.open('w') as f:
                json.dump(manifest,f,separators=(',',':'));f.write('\n')
                f.flush();os.fsync(f.fileno())
            tmp.replace(path)
            journal.seek(0);journal.truncate();journal.flush();os.fsync(journal.fileno())
            last_snapshot=time.monotonic()
    def shutdown(signum=None,frame=None):
        STOP.set()
        with LOCK:
            for p in list(RUNNING):
                if p.poll() is None:p.terminate()
    signal.signal(signal.SIGTERM,shutdown);signal.signal(signal.SIGINT,shutdown)
    persist()
    def invoke(prefix,cpu,label,split=None):
        command=['taskset','-c',str(cpu),binary,*ARGS,'--two-sided','--max-seconds','1100']
        if prefix:command+=['--prefix',','.join(map(str,prefix))]
        if split is not None:command+=['--split-depth',str(split)]
        logfile=root/(label+'.jsonl.gz')
        config=summary=None;children=[];found=None
        with gzip.open(logfile,'wt') as out:
            p=subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
            with LOCK:
                RUNNING.add(p)
                if STOP.is_set():p.terminate()
            try:
                for line in p.stdout:
                    out.write(line);r=json.loads(line)
                    if r['type']=='config':config=r
                    elif r['type']=='prefix':children.append(r['prefix'])
                    elif r['type']=='summary':summary=r
                    elif r['type']=='solution':
                        with LOCK:
                            first = not STOP.is_set()
                            if first:
                                found=r['table']
                                STOP.set()
                        shutdown()
                        if first:
                            # Save before expensive invariant classification.
                            inspect_solution(config,found)
                stderr=p.stderr.read();rc=p.wait(timeout=30)
            finally:
                with LOCK:RUNNING.discard(p)
        if STOP.is_set():return {'stopped':True,'solution':found,'summary':summary,'command':command,'log':str(logfile)}
        assert rc==0 and summary,(command,rc,stderr)
        return {'summary':summary,'children':children,'command':command,'log':str(logfile),'stopped':False}
    def record(prefix):
        return {'prefix':prefix,'status':'pending','nodes':0,'solutions':0,'seconds':0,'attempts':[]}
    def key(prefix):return ','.join(map(str,prefix))
    if manifest['initial_partition'] is None:
        for depth in range(5,42):
            if STOP.is_set():break
            result=invoke([],cpus[0],f'partition_{depth}',depth)
            manifest['partition_attempt']=result;persist(force=True)
            if result['stopped']:break
            assert result['summary']['partition_complete']
            if len(result['children'])>=2000:
                assert len({key(p) for p in result['children']})==len(result['children'])
                ordered=sorted(result['children'],key=lambda p:hashlib.sha256(bytes(p)).digest())
                manifest['prefixes']={key(p):record(p) for p in ordered}
                manifest['initial_partition']={k:v for k,v in result.items() if k!='children'}
                manifest['initial_partition'].update(depth=depth,count=len(result['children']))
                manifest.pop('partition_attempt',None);persist(force=True);break
        else:raise RuntimeError('Could not obtain the required 2000-prefix frontier')
    if STOP.is_set():
        manifest['status']='solution_found' if (OUT/'APN_SOLUTION.json').exists() else 'interrupted';persist(force=True);return
    manifest['status']='running';persist(force=True)
    print(f"Starting/resuming {len(manifest['prefixes'])} manifest entries with {args.workers} workers",flush=True)
    def work(entry,cpu):
        prefix=entry['prefix'];label='prefix_'+hashlib.sha256(bytes(prefix)).hexdigest()[:24]+f"_attempt{len(entry['attempts'])+1}"
        try:
            result=invoke(prefix,cpu,label)
            with LOCK:
                entry['attempts'].append({k:v for k,v in result.items() if k!='children'})
                if result.get('summary'):
                    summary=result['summary']
                    entry['nodes']+=summary['nodes'];entry['seconds']+=summary['seconds'];entry['solutions']+=summary['solutions']
                if result.get('solution') is not None:
                    entry['solutions']=max(1,entry['solutions'])
                if result['stopped']:
                    entry['status']='solution_found' if result.get('solution') else 'interrupted';persist([key(prefix)]);return
                if result['summary']['complete']:
                    entry['status']='complete';persist([key(prefix)]);return
            # Discard no branch from the capped run. Partition the ENTIRE
            # unfinished prefix, and search its children from their roots.
            result=invoke(prefix,cpu,label+'_split',len(prefix)+1)
            with LOCK:
                entry['split_attempt']=result
                if result['stopped']:
                    entry['status']='interrupted';persist([key(prefix)]);return
                assert result['summary']['partition_complete']
                entry['children']=[key(p) for p in result['children']]
                entry['status']='partitioned' if entry['children'] else 'complete'
                for p in result['children']:
                    assert key(p) not in manifest['prefixes']
                    manifest['prefixes'][key(p)]=record(p)
                persist([key(prefix),*entry['children']])
        except Exception as exc:
            with LOCK:entry['status']='error';entry['error']=repr(exc);persist([key(prefix)])
            shutdown();raise
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures={}
        free=cpus.copy()
        while not STOP.is_set():
            if stopfile.exists():
                shutdown();break
            with LOCK:
                pending=[e for e in manifest['prefixes'].values() if e['status']=='pending']
                scheduled=[]
                for entry in pending[:len(free)]:
                    cpu=free.pop();entry['status']='running'
                    futures[pool.submit(work,entry,cpu)]=cpu
                    scheduled.append(key(entry['prefix']))
                persist(scheduled)
            if not futures:break
            done,_=concurrent.futures.wait(futures,timeout=10,return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                free.append(futures.pop(future));future.result()
        if STOP.is_set():shutdown()
    # Promote internal partition records only after all their descendants
    # have completed. The final zero-solution statement requires EVERY entry.
    with LOCK:
        for entry in sorted(manifest['prefixes'].values(),key=lambda e:-len(e['prefix'])):
            if entry['status']=='partitioned' and all(manifest['prefixes'][k]['status']=='complete' for k in entry['children']):
                entry['status']='complete'
        if (OUT/'APN_SOLUTION.json').exists():manifest['status']='solution_found'
        elif manifest['prefixes'] and all(e['status']=='complete' for e in manifest['prefixes'].values()):manifest['status']='complete'
        else:manifest['status']='interrupted'
        persist(force=True)
    print('run complete: 0 solutions' if manifest['status']=='complete' else manifest['status'],flush=True)

if __name__=='__main__':main()
