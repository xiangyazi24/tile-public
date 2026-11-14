"""Five fixed attempts whose first wrong old owner must be absent from P.

The old seven-field ledger is retained. Compatible current residual admission
additionally requires P compatible AFTER its own retained replay; an earlier
GROW that blocks native P cannot be credited as a compatible Case3 stage.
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
from . import engine,hosts,observe,ord2,shift4_zs,receiver_offset_zv as zv,postfork_zt as zt,splice_closure,shift4_audit_zs as audit,nonp4_zu4
from .east_preflight_zs2 import expand
from .rep_choice_zo3 import six_properties,call_with_bounds,paid_escape
from ..core import replay_literal,seed_audit
from ..results import digest,snapshot


def fresh_model(spec,recipe):
    positions=expand(spec['common_waypoints']);shared=[(p,'T' if p in ((1,0),(7,0)) else 'U' if p==(1,-1) else 'Portal' if p==(5,-1) else 'F'+str(n)) for n,p in enumerate(positions)]
    O=shared+[(p,'O'+str(n)) for n,p in enumerate(expand(spec['old_tail_waypoints'])[1:])]
    P=shared+[(p,'T' if p==(11,0) else 'P'+str(n)) for n,p in enumerate(expand(spec['current_tail_waypoints'])[1:])]
    routes=[expand(spec[k]) for k in ('seed_trunk_waypoints','seed_branch_waypoints')];seedpositions=list(dict.fromkeys(p for path in routes for p in path))
    seed=[(p,'Seed' if n==0 else 'S'+str(n)) for n,p in enumerate(seedpositions)];seedmap=dict(seed)
    if recipe['alias_old_first_to_portal']:
        O=[(p,'Portal' if t=='U' else t) for p,t in O];P=[(p,'Portal' if t=='U' else t) for p,t in P]
    names=list(dict.fromkeys(t for p,t in seed+O+P));parent={(t,d):(t,d) for t in names for d in range(4)};used=set()
    def find(a):
        while parent[a]!=a:parent[a]=parent[parent[a]];a=parent[a]
        return a
    def link(a,b):
        d='NESW'.index(engine.heading(a[0],b[0]));x,y=(a[1],d),(b[1],(d+2)%4);rx,ry=find(x),find(y)
        if rx!=ry:parent[ry]=rx
        used.update((x,y))
    for path in [[(p,seedmap[p]) for p in route] for route in routes]+[[seed[0]]+O,[seed[0]]+P]:
        for a,b in zip(path,path[1:]):link(a,b)
    index=lambda A,p:next(n for n,(q,t) in enumerate(A) if q==p)
    oi,oj=index(O,(0,0)),index(O,(6,0));pi,pj=index(P,(0,0)),index(P,(10,0))
    labels={find((O[oi][1],1)):'a',find((O[oj][1],1)):'a',find((P[pj][1],1)):'a'};rows={t:[None]*4 for t in names}
    for t in names:
        for d in range(4):
            if (t,d) in used:
                root=find((t,d));labels.setdefault(root,'zw-private-'+str(len(labels)));rows[t][d]=labels[root]
    triple=lambda A:[[p[0],p[1],t] for p,t in A]
    return {'id':'ZW-'+recipe['id'],'table_NESW':rows,'rank':{t:n for n,t in enumerate(names)},'seed':triple(seed),
        'seed_edges':[[list(a),list(b)] for route in routes for a,b in zip(route,route[1:])],
        'seed_scope':spec['seed_scope'],'native_seed_parent':triple(seed[:1])[0],
        'paths':{'O':triple(O),'P':triple(P)},'m':spec['m'],'h':spec['h'],'ell2':spec['ell2'],'zone':spec['zone'],
        'K':len({tuple(row) for row in rows.values()}),'designated_pairs':{'old':{'i':oi,'j':oj,'delta':[6,0]},'current':{'i':pi,'j':pj,'delta':[10,0]}},
        'frozen_MW17_frame':'NOT_CLAIMED','actual_H_completeness':'NOT_CLAIMED','recipe':recipe}


def first_P_conflict(S,P,alpha,oldF,replay):
    for n,(p,t) in enumerate(P):
        if p in alpha and not observe._type_equal(S,t,alpha[p]):
            births=[e['index'] for e in replay['events'] if e['action']=='GROW' and e['position']==p]
            return {'P_index':n,'position':p,'P_type':t,'P_fullrow':S.types[t],'owner_type':alpha[p],'owner_fullrow':S.types[alpha[p]],
                'seed_member':p in S.seed,'old_F_indices':[r for r,(q,u) in enumerate(oldF) if q==p],
                'current_GROW_request_indices':births}
    return None


def attempt(case,*,deadline,checkpoint=None,run_closure=True):
    S=shift4_zs.system(case);D={k:hosts._word(A) for k,A in case['paths'].items()};O,P=D['O'],D['P']
    out={'id':case['id'],'model':case,'status':'UNKNOWN_IN_PROGRESS','scope':'fixed listed H2 local control, not complete actual H',
        'legacy_seven_fields':{k:None for k in ('old_good_P4','old_full_replay','old_blocks_O','P_compatible_before',
            'postfork_current_cutoff','current_good_allowed_leaf','stored_current_conflicts_old_F')},'calls':{},'closure_status':'NOT_ACTIVATED'}
    def save():
        if checkpoint:checkpoint(out)
    native={k:{'native':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),'in_zone':all(S.inbox(p) for p,t in A)} for k,A in D.items()}
    out.update(native=native,seed_audit=seed_audit(S.physical_system));save()
    if not out['seed_audit']['seed_stable'] or not all(v['native']['status']=='MATCH' and v['first_h']['status']=='MATCH' and v['in_zone'] for v in native.values()):out.update(status='REJECTED_NATIVE_OR_SEED',first_failed_field='NATIVE_OR_SEED');return out
    order=[list(D)[n] for n,A,g in engine.order_H(S,[{'path':A} for A in D.values()])];out['actual_order']=order
    for role,label in (('old','O'),('current','P')):
        pair=case['designated_pairs'][role];legal=six_properties(S,D[label],pair);out[role+'_six_properties']=legal
        catalog,g=engine.rep_pairs(S,D[label],S.m);matches=[p for p in catalog if (p['i'],p['j'])==(pair['i'],pair['j'])]
        if not legal['legal'] or len(matches)!=1:out.update(status='REJECTED_REP',first_failed_field=role+'_REP');return out
        if time.process_time()>=deadline:out['status']='UNKNOWN_CPU_CAP';return out
        c,bound=call_with_bounds(S,list(D.values()),D[label],matches[0]);out['calls'][role]={'certificate':c,'bound':bound,'raw_class':hosts.classify_call(c)};save()
        if hosts.classify_call(c)=='CAPPED_UNKNOWN':out['status']='UNKNOWN_CALL_CAP';return out
    old=out['calls']['old']['certificate'];current=out['calls']['current']['certificate'];fields=out['legacy_seven_fields']
    fields['old_good_P4']=old.get('leaf')=='P4' and ord2.good(old)
    if not fields['old_good_P4']:out.update(status='TARGET_FAILURE',first_failed_field='old_good_P4');return out
    oldvalid=hosts.native_validation(S,old['E']);out['old_reference_validation']=oldvalid
    if oldvalid['status']!='MATCH':out['status']='UNKNOWN_INVALID_OLD_REFERENCE';return out
    oldreplay=replay_literal(S.physical_system,old['E']);F=oldreplay['retained_word'];alpha=oldreplay['assembly'];out['old_replay']=oldreplay
    fields.update(old_full_replay=oldreplay['stop'] is None,old_blocks_O=not observe._compatible(S,alpha,O),P_compatible_before=observe._compatible(S,alpha,P))
    align=zt.aligned(S,P,F);delta=align.get('delta');K=None if 'p' not in align else align['p']+old['k']-align['f'];k=current.get('k')
    out['alignment']=dict(align,K_O=K,old_actual_k=old['k'],current_actual_k=k,tested_j=current['j'])
    out['postfork_old_bound']=None if delta is None or K is None else delta-1>=K+1
    fields['postfork_current_cutoff']=None if delta is None or k is None else k>=delta-1
    fields['current_good_allowed_leaf']=current.get('leaf') in ('P4','P9') and ord2.good(current)
    out['current_call_validity']={'leaf':current.get('leaf'),'allowed_leaf':current.get('leaf') in ('P4','P9'),
        'good_flags':{name:current.get(name) for name in ord2.GOOD_FIELDS},
        'failed_good_flags':[name for name in ord2.GOOD_FIELDS if not current.get(name)]}
    out['candidate_family_mechanism']={key:current.get(key) for key in ('leaf','k','Rplus_size','Rplus_records','r','A_R','W_stop','Splus_size','Splus_records','A_S','E_stop')}
    if not isinstance(current.get('E'),list):
        out['literal_escape']=paid_escape(S,P,current);out.update(status='TARGET_FAILURE',first_failed_field='current_enclosing_record');return out
    out['current_reference_validation']=hosts.native_validation(S,current['E'])
    if out['current_reference_validation']['status']!='MATCH':out['status']='UNKNOWN_INVALID_CURRENT_REFERENCE';return out
    if not fields['P_compatible_before']:out.update(status='TARGET_FAILURE',first_failed_field='P_compatible_before');return out
    replay=replay_literal(S.physical_system,current['E'],initial=alpha);out['current_replay']=replay;stop=replay['stop']
    fields['stored_current_conflicts_old_F']=bool(stop and stop['action']=='WRONG_OWNER' and any(p==stop['position'] for p,t in F))
    out['post_current_replay_P_compatible']=observe._compatible(S,replay['assembly'],P)
    out['first_P_chronological_conflict']=first_P_conflict(S,P,replay['assembly'],F,replay)
    out['first_wrong_position_absent_entire_P']=None if not stop or stop['action']!='WRONG_OWNER' else not any(p==stop['position'] for p,t in P)
    if stop:
        out['first_terminal_stop']={'event':stop,'old_F_indices':[n for n,(p,t) in enumerate(F) if p==stop['position']],
            'P_indices':[n for n,(p,t) in enumerate(P) if p==stop['position']],
            'P4_copy_offset':stop['index']-current['j'] if current['leaf']=='P4' and stop['index'] is not None else None,
            'source_scope':'proper P9 uses returned E/k; no P4 copy-offset interpretation'}
    requirements=list(fields.items())+[('postfork_old_bound',out['postfork_old_bound']),('post_current_replay_P_compatible',out['post_current_replay_P_compatible']),
        ('first_wrong_position_absent_entire_P',out['first_wrong_position_absent_entire_P']),('O_precedes_P',order==['O','P'])]
    out['all_legacy_seven_hold']=all(v is True for v in fields.values());out['all_compatible_absent_owner_fields_hold']=all(v is True for n,v in requirements)
    out['first_failed_field']=next((n for n,v in requirements if v is not True),None);save()
    if out['all_compatible_absent_owner_fields_hold'] and run_closure:
        hh=splice_closure.close(S,D,seconds=max(.001,deadline-time.process_time()));out['HH']=hh;save()
        if hh['status']=='COMPLETE':
            closed=splice_closure.close(S,{n:hosts._word(w) for n,w in hh['words'].items()},prefixes={'F_O':F},seconds=max(.001,deadline-time.process_time()));out['installed_H']=closed;save()
            if closed['status']=='COMPLETE':
                CD={n:hosts._word(w) for n,w in closed['words'].items()};out['closed_calls']=audit.classify(S,CD,deadline=deadline)
                out['closed_policies']={p:audit.schedule(S,CD,out['closed_calls'],p) for p in ('first_complete','latest_cutoff')}
                out['closure_status']='COMPLETE_FINITE_POLICIES' if all(v['complete'] for v in out['closed_calls'].values()) and not any(v['status'].startswith('UNKNOWN') for v in out['closed_policies'].values()) else 'UNKNOWN_CALLS_OR_POLICY_STAGE'
        if out['closure_status']=='NOT_ACTIVATED':out['closure_status']='UNKNOWN_CLOSURE_CAP'
    out['status']='UNKNOWN_CLOSURE_OR_POLICY' if out['closure_status'].startswith('UNKNOWN') else 'MEASURED_FIXED_ATTEMPT';save();return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=480);p.add_argument('--wall-seconds',type=float,default=540);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    path=root/'sim/fixtures/hosts/absent_owner_zw.json';spec=json.loads(path.read_text());base=json.loads(nonp4_zu4.load_pinned(root,spec['base_receipt']))['attempts'][4]['model'];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);started=time.process_time();out={'status':'UNKNOWN_IN_PROGRESS','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'spec_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'attempts':[]}
    def save():target.write_text(json.dumps(snapshot(out),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds);save()
    try:
        for recipe in spec['attempts']:
            if time.process_time()-started>=a.seconds:break
            out['active_attempt']=recipe['id'];save()
            try:
                case=fresh_model(spec['fresh'],recipe) if recipe['mode']=='fresh' else zv.build(base,recipe)
                def progress(row):out['active_attempt_partial']=row;save()
                row=attempt(case,deadline=started+a.seconds,checkpoint=progress)
            except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
                row={'id':recipe['id'],'status':'UNKNOWN','error':type(error).__name__+': '+str(error)};out['attempts'].append(row);save()
                if 'UNKNOWN_WALL_DEADLINE' in str(error):break
                continue
            out['attempts'].append(row);out.pop('active_attempt_partial',None);save()
        out.update(status=zt.aggregate_status(out['attempts'],len(spec['attempts'])),CPU_seconds=time.process_time()-started);save()
    finally:signal.setitimer(signal.ITIMER_REAL,0)


if __name__=='__main__':main()
