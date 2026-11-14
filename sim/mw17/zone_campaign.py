"""Deadline-driven, physically deduplicated zone campaign (compute-node only)."""
import argparse, collections, datetime, hashlib, json, pathlib, signal, time
from . import harness
from .zone_admission import FlippedLZone, check_simple_path_zone_admission

def checkpoint(path, value):
    temporary=path.with_suffix(path.suffix+'.new')
    temporary.write_text(json.dumps(value,sort_keys=True,default=list)+'\n')
    temporary.replace(path)

def aggregate(rows):
    families={}
    for row in rows:
        c=families.setdefault(row['family'],collections.Counter())
        c['distinct']+=1;c['zone_'+row['admission']['status']]+=1
        for key,value in row.get('counts',{}).items():
            if isinstance(value,int):c[key]+=value
        c['certified_with_inward']+=int(row['admission']['status']=='YES' and row.get('counts',{}).get('certified_inward_pairs',0)>0 and row.get('counts',{}).get('certified_inward_system_with_complete_pair_coverage',0)>0)
    return {k:dict(v) for k,v in families.items()}

def confirmed_survivor(row):
    schedule=row.get('printed_schedule',{})
    return (row.get('admission',{}).get('status')=='YES' and
            row.get('counts',{}).get('certified_inward_pairs',0)>0 and
            schedule.get('status')=='COMPLETE' and bool(schedule.get('survivors')))

def replay_identity(row):
    payload={k:row.get(k) for k in ('description_sha256','assignment','actual_order','printed_schedule')}
    return hashlib.sha256(json.dumps(payload,sort_keys=True,default=list).encode()).hexdigest()

def upgrade_existing(path, apply_admission):
    old_bytes=path.read_bytes();old_row=json.loads(old_bytes)
    if 'printed_schedule' in old_row:apply_admission(old_row,old_row['admission'])
    else:old_row.setdefault('counts',{})
    old_row['previous_evidence_sha256']=hashlib.sha256(old_bytes).hexdigest()
    return old_row

def main():
    from .zone_generators import candidate_stream, load_certified_bases
    from .zone_pair_audit import measure_description, apply_admission
    ap=argparse.ArgumentParser();ap.add_argument('--bases',type=pathlib.Path,required=True)
    ap.add_argument('--output',type=pathlib.Path,required=True);ap.add_argument('--deadline',type=float,required=True)
    ap.add_argument('--target',type=int,default=300);ap.add_argument('--pair-seconds',type=float,default=45)
    ap.add_argument('--admission-seconds',type=float,default=8);ap.add_argument('--path-states-cap',type=int,default=200000)
    ap.add_argument('--seed',type=int,default=1729);ap.add_argument('--resume',type=pathlib.Path);args=ap.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    previous=json.loads(args.resume.read_text()) if args.resume else {}
    rows=[]
    for compact in previous.get('rows',[]):
        old_path=args.resume.parent/compact['row_file']
        old_row=upgrade_existing(old_path,apply_admission)
        checkpoint(args.output/compact['row_file'],old_row)
        rows.append(dict(compact,counts=old_row['counts']))
    seen={r['physical_sha256'] for r in rows};duplicates=previous.get('duplicates_skipped',0)
    start=previous.get('start_epoch',time.time());stop='DEADLINE';epoch=0
    summary=dict(previous,rows=rows,families=aggregate(rows),measured_distinct=len(rows),
                 certified_with_inward=sum(c['certified_with_inward'] for c in aggregate(rows).values()),stop='RUNNING')
    checkpoint(args.output/'campaign.json',summary)
    def expired(*_):raise TimeoutError('pair measurement wall cap')
    signal.signal(signal.SIGALRM,expired)
    bases=load_certified_bases(args.bases)
    while time.time()<args.deadline:
      for candidate in candidate_stream(bases,seed=args.seed+epoch,mutation_rounds=1000000,random_count=1000000):
        if time.time()>=args.deadline:break
        digest=candidate['physical_sha256']
        if digest in seen:duplicates+=1;continue
        seen.add(digest);d=candidate['description'];index=len(rows);tick=time.time()
        try:
            system=harness.from_json(d).physical_system
            admission=check_simple_path_zone_admission(system,FlippedLZone(d['m'],d['zone']['N']),
                         path_states_cap=args.path_states_cap,seconds=min(args.admission_seconds,max(.01,args.deadline-time.time())))
            admission['method']='exhaustive_positive_simple_paths_temperature_one'
            admission['zone']={'m':d['m'],'N':d['zone']['N']}
        except (ValueError,KeyError,TypeError,MemoryError,RecursionError) as exc:
            admission={'status':'UNKNOWN','error':type(exc).__name__+': '+str(exc),'method':'invalid_candidate'}
        if admission['status']=='YES':
            signal.setitimer(signal.ITIMER_REAL,min(args.pair_seconds,max(.01,args.deadline-time.time())))
            try:row=measure_description(d,admission=admission)
            except (TimeoutError,MemoryError,RecursionError,RuntimeError,ValueError,KeyError) as exc:
                row={'description':d,'admission':admission,'status':'UNKNOWN','error':type(exc).__name__+': '+str(exc),'counts':{}}
            finally:signal.setitimer(signal.ITIMER_REAL,0)
        else:row={'description':d,'admission':admission,'status':'OUTSIDE_OR_UNCERTIFIED','counts':{}}
        row['admission']=admission
        row.update(index=index,family=candidate['family'],provenance=candidate['provenance'],physical_sha256=digest,elapsed_seconds=time.time()-tick)
        # The exact frozen input and original evidence precede two fresh independent runs.
        if confirmed_survivor(row):
            checkpoint(args.output/'survivor-frozen.json',row)
            repeats=[]
            for replay in range(2):
                signal.setitimer(signal.ITIMER_REAL,args.pair_seconds)
                try:repeats.append(measure_description(d,admission=admission))
                except Exception as exc:repeats.append({'error':str(exc)})
                finally:signal.setitimer(signal.ITIMER_REAL,0)
            row['survivor_replays']=repeats
            if all(confirmed_survivor(r) and replay_identity(r)==replay_identity(row) for r in repeats):stop='CONFIRMED_GB4_SURVIVOR'
        checkpoint(args.output/('row-%06d.json'%index),row)
        rows.append({'index':index,'family':row['family'],'physical_sha256':digest,'admission':{k:v for k,v in admission.items() if k!='certificate'},'counts':row.get('counts',{}),
                     'row_file':'row-%06d.json'%index,'elapsed_seconds':row['elapsed_seconds']})
        families=aggregate(rows);total=sum(c['certified_with_inward'] for c in families.values())
        summary={'schema':'zone-campaign/1','start_epoch':start,'deadline_epoch':args.deadline,'measured_distinct':len(rows),
                 'duplicates_skipped':duplicates,'certified_with_inward':total,'families':families,'rows':rows,
                 'target':args.target,'stop':stop if stop=='CONFIRMED_GB4_SURVIVOR' else 'RUNNING','updated_epoch':time.time()}
        if total>=args.target and stop!='CONFIRMED_GB4_SURVIVOR':stop='TARGET_REACHED'
        if stop in ('CONFIRMED_GB4_SURVIVOR','TARGET_REACHED'):summary['stop']=stop
        checkpoint(args.output/'campaign.json',summary)
        print(json.dumps({'index':index,'family':row['family'],'zone':admission['status'],'counts':row.get('counts',{}),'certified_with_inward':total}),flush=True)
        if stop in ('CONFIRMED_GB4_SURVIVOR','TARGET_REACHED'):return
      epoch+=1
    summary=locals().get('summary',{'rows':[]});summary['stop']='DEADLINE';checkpoint(args.output/'campaign.json',summary)
if __name__=='__main__':main()
