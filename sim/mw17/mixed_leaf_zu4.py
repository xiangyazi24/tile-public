"""One fixed constructive OLD-P8a/CURRENT-P4 local control.

The compiler only unifies declared positive faces/types. All path admission,
calls, physical replay and closure use maintained implementations. Requested
leaves are expectations to measure, never inputs to a fabricated certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path
import signal
import subprocess
import sys
import time
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,observe,ord2,shift4_zs,postfork_zt as zt,shift4_audit_zs as audit,splice_closure,nonp4_zu4
from .east_preflight_zs2 import expand
from .rep_choice_zo3 import paid_escape
from ..core import replay_literal,seed_audit
from ..results import digest,snapshot


def build(spec):
    common=expand(spec['common_waypoints']);shared=[(p,'T' if p in ((1,0),(5,0)) else 'N'+str(n)) for n,p in enumerate(common)]
    at={p:t for p,t in shared}
    O=shared+[(p,'O'+str(n)) for n,p in enumerate(expand(spec['old_tail_waypoints'])[1:])]
    P=shared+[(p,'A' if p==(10,-1) else 'P'+str(n)) for n,p in enumerate(expand(spec['current_tail_waypoints'])[1:])]
    C=[]
    for n,p in enumerate(expand(spec['witness_tail_waypoints'])[1:]):
        t=at[(p[0]-4,p[1])] if p[1]==-1 and 5<=p[0]<=8 else 'A' if p==(14,-1) else 'C'+str(n)
        C.append((p,t))
    C=shared+C;seed=[(p,'Seed' if n==0 else 'S'+str(n)) for n,p in enumerate(expand(spec['seed_waypoints']))]
    words={'O':O,'P':P,'C':C};names=list(dict.fromkeys(t for p,t in seed+O+P+C));parent={(t,d):(t,d) for t in names for d in range(4)};used=set()
    def find(a):
        while parent[a]!=a:parent[a]=parent[parent[a]];a=parent[a]
        return a
    def link(a,b):
        d='NESW'.index(engine.heading(a[0],b[0]));x,y=(a[1],d),(b[1],(d+2)%4);rx,ry=find(x),find(y)
        if rx!=ry:parent[ry]=rx
        used.update((x,y))
    for path in (seed,[seed[0]]+O,[seed[0]]+P,[seed[0]]+C):
        for a,b in zip(path,path[1:]):link(a,b)
    labels={}
    named=[]
    for role,positions,label in (('O',spec['old_sender_positions'],'a'),('P',spec['current_sender_positions'],'b')):
        for pos in positions:named.append(((next(t for p,t in words[role] if p==tuple(pos)),1),label))
    for face,label in named:
        root=find(face)
        if root in labels and labels[root]!=label:raise ValueError('declared positive face label collision')
        labels[root]=label
    rows={t:[None]*4 for t in names}
    for t in names:
        for d in range(4):
            if (t,d) in used:
                root=find((t,d));labels.setdefault(root,'mixed-private-'+str(len(labels)));rows[t][d]=labels[root]
    triples=lambda A:[[p[0],p[1],t] for p,t in A]
    pair=lambda A,positions:{'i':next(n for n,(p,t) in enumerate(A) if p==tuple(positions[0])),
        'j':next(n for n,(p,t) in enumerate(A) if p==tuple(positions[1])),'delta':[4,0]}
    return {'id':spec['id'],'table_NESW':rows,'rank':{t:n for n,t in enumerate(names)},'seed':triples(seed),
        'm':spec['m'],'h':spec['h'],'ell2':spec['ell2'],'zone':spec['zone'],'K':len({tuple(row) for row in rows.values()}),
        'paths':{k:triples(A) for k,A in words.items()},'native_seed_parent':triples(seed[:1])[0],
        'designated_pairs':{'old':pair(O,spec['old_sender_positions']),'current':pair(P,spec['current_sender_positions'])},
        'scope':spec['scope'],'actual_H_completeness':spec['actual_H_completeness'],'frozen_MW17_frame':spec['frozen_MW17_frame'],
        'type_rank_scope':'fixed insertion rank; actual order measured, smaller numeric rank means greater right priority'}


def run(spec,*,seconds=480,checkpoint=None):
    started=time.process_time();deadline=started+seconds;case=build(spec);S=shift4_zs.system(case);D={k:hosts._word(A) for k,A in case['paths'].items()}
    out={'status':'UNKNOWN_IN_PROGRESS','model':case,'raw_call_search_scope':'fixed listed H={O,P,C}, not complete actual H',
        'required_fields':{k:None for k in ('old_actual_good_P8a','current_actual_good_P4','old_full_replay','old_blocks_O',
            'P_compatible','postfork_old_bound','postfork_current_bound','ordered_predecessors_blocked','current_strict_old_owner')},
        'closure_status':'NOT_ACTIVATED'}
    def save():
        out['CPU_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    seed=seed_audit(S.physical_system);native={k:{'native':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),
        'in_zone':all(S.inbox(p) for p,t in A)} for k,A in D.items()}
    out.update(seed_audit=seed,native=native)
    if not seed['seed_stable'] or not all(v['native']['status']=='MATCH' and v['first_h']['status']=='MATCH' and v['in_zone'] for v in native.values()):out['status']='REJECTED_NATIVE_OR_SEED';save();return out
    order=[list(D)[n] for n,A,g in engine.order_H(S,[{'path':A} for A in D.values()])];out['actual_order']=order
    save()
    def progress(value):out['initial_calls']=value;save()
    classified=audit.classify(S,D,deadline=deadline,checkpoint=progress);out['initial_calls']=classified
    out['initial_policies']={p:audit.schedule(S,D,classified,p) for p in ('first_complete','latest_cutoff')}
    if not all(row['complete'] for row in classified.values()):out['status']='UNKNOWN_INITIAL_CALL_CAP';save();return out
    selected={}
    for role,label in (('old','O'),('current','P')):
        pair=case['designated_pairs'][role];matches=[r for r in classified[label]['calls'] if all(r['pair'][k]==pair[k] for k in ('i','j'))]
        if len(matches)!=1:out['status']='REJECTED_DESIGNATED_REP';out['first_failure']=role;save();return out
        selected[role]=matches[0]['certificate']
    out['selected_calls']=selected;old,current=selected['old'],selected['current'];fields=out['required_fields']
    fields['old_actual_good_P8a']=old.get('leaf')=='P8a' and ord2.good(old);fields['current_actual_good_P4']=current.get('leaf')=='P4' and ord2.good(current)
    if not fields['old_actual_good_P8a'] or not fields['current_actual_good_P4']:out['status']='REQUESTED_MIXED_LEAVES_NOT_RETURNED';save();return out
    out['old_source_collar']=nonp4_zu4.collar(S,old,D)
    oldreplay=replay_literal(S.physical_system,old['E']);F=oldreplay['retained_word'];alpha=oldreplay['assembly'];out['old_replay']=oldreplay
    fields.update(old_full_replay=oldreplay['stop'] is None,old_blocks_O=not observe._compatible(S,alpha,D['O']),P_compatible=observe._compatible(S,alpha,D['P']))
    alignment=zt.aligned(S,D['P'],F);delta=alignment.get('delta');K=None if 'p' not in alignment else alignment['p']+old['k']-alignment['f']
    out['alignment']=dict(alignment,K_O=K,old_actual_k=old['k'],current_actual_k=current['k'])
    fields['postfork_old_bound']=None if K is None or delta is None else delta-1>=K+1
    fields['postfork_current_bound']=None if delta is None else current['k']>=delta-1
    fields['ordered_predecessors_blocked']=order[0]=='O' and all(not observe._compatible(S,alpha,D[k]) for k in order[:order.index('P')])
    out['source_installation_before_current']=nonp4_zu4.installed_sources(S,out['old_source_collar']['rows'],alpha,[('O',F)])
    if not fields['P_compatible'] or not fields['ordered_predecessors_blocked']:out['status']='PAIR_LEDGER_ONLY_CURRENT_HISTORY_NOT_ADMITTED';save();return out
    replay=replay_literal(S.physical_system,current['E'],initial=alpha);out['current_replay']=replay;stop=replay['stop']
    fields['current_strict_old_owner']=bool(stop and stop['action']=='WRONG_OWNER' and any(p==stop['position'] for p,t in F))
    if stop:
        z=stop['position'];out['first_current_stop']={'event':stop,'old_F_indices':[n for n,(p,t) in enumerate(F) if p==z],
            'P_indices':[n for n,(p,t) in enumerate(D['P']) if p==z],'target_matches':z==tuple(spec['target']),
            'old_backward_source':engine.add(z,tuple(old['delta'])),'current_forward_source':engine.sub(z,tuple(current['delta']))}
    out['all_fields_hold']=all(v is True for v in fields.values());save()
    if out['all_fields_hold']:
        hh=splice_closure.close(S,D,seconds=max(.001,deadline-time.process_time()));out['HH']=hh;save()
        if hh['status']=='COMPLETE':
            closed=splice_closure.close(S,{k:hosts._word(w) for k,w in hh['words'].items()},prefixes={'OLD_P8a_F':F},seconds=max(.001,deadline-time.process_time()));out['installed_H']=closed;save()
            if closed['status']=='COMPLETE':
                CD={k:hosts._word(w) for k,w in closed['words'].items()}
                out['closed_calls']=audit.classify(S,CD,deadline=deadline)
                out['closed_policies']={p:audit.schedule(S,CD,out['closed_calls'],p) for p in ('first_complete','latest_cutoff')}
                out['closure_status']='COMPLETE_FINITE_POLICIES' if all(c['complete'] for c in out['closed_calls'].values()) and not any(p['status'].startswith('UNKNOWN') for p in out['closed_policies'].values()) else 'UNKNOWN_CLOSED_CALL_OR_POLICY'
        if out['closure_status']=='NOT_ACTIVATED':out['closure_status']='UNKNOWN_CLOSURE_CAP'
    out['paid_escape_calls']=[{'word':label,'pair':r['pair'],'witness':r.get('literal_escape')} for label,entry in classified.items() for r in entry['calls'] if r.get('raw_class','').startswith('ESCAPE')]
    out['status']='UNKNOWN_CLOSURE_OR_POLICY' if out['closure_status'].startswith('UNKNOWN') else 'MEASURED_FIXED_MIXED_ATTEMPT';save();return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=480);p.add_argument('--wall-seconds',type=float,default=540);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    source=root/'sim/fixtures/hosts/mixed_p8a_p4_zu4.json';data=source.read_bytes();target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'fixture_sha256':hashlib.sha256(data).hexdigest()}
    def save(value):target.write_text(json.dumps(snapshot(dict(value,**identity)),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds)
    try:save(run(json.loads(data),seconds=a.seconds,checkpoint=save))
    except (ValueError,KeyError,TypeError,AssertionError,IndexError,RuntimeError,MemoryError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    finally:signal.setitimer(signal.ITIMER_REAL,0)


if __name__=='__main__':main()
