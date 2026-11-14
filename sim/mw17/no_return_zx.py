"""Five fixed NO-RETURN attempts using the existing physical/call observer.

Primary NO_RETURN covers every P index >= geometric delta against EVERY old
retained index. All positional overlaps are retained, including wrong types;
changing a type is not a way to bypass P/assembly compatibility.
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
from . import engine,hosts,observe,ord2,shift4_zs,receiver_offset_zv as zv,absent_owner_zw as zw,postfork_zt as zt,splice_closure,shift4_audit_zs as audit,nonp4_zu4
from .east_preflight_zs2 import expand
from ..results import snapshot


def compile_model(identity,O,P,seed,parameters,senders,*,inherited=None):
    """Compile full faces/declared positive seed and word edges, no growth loop."""
    names=list(dict.fromkeys(t for p,t in seed+O+P));parent={(t,d):(t,d) for t in names for d in range(4)};used=set()
    def find(a):
        while parent[a]!=a:parent[a]=parent[parent[a]];a=parent[a]
        return a
    def union(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb:parent[rb]=ra
    oldlabels={}
    for t,row in (inherited or {}).items():
        if t not in names:continue
        for d,label in enumerate(row):
            if label is not None:
                face=(t,d);used.add(face)
                if label in oldlabels:union(face,oldlabels[label])
                else:oldlabels[label]=face
    for path in (seed,[seed[0]]+O,[seed[0]]+P):
        for a,b in zip(path,path[1:]):
            d='NESW'.index(engine.heading(a[0],b[0]));x,y=(a[1],d),(b[1],(d+2)%4);union(x,y);used.update((x,y))
    index=lambda A,p:next(n for n,(q,t) in enumerate(A) if q==tuple(p));words={'old':O,'current':P};pairs={};labels={}
    for role,positions in senders.items():
        A=words[role];i,j=[index(A,p) for p in positions];pairs[role]={'i':i,'j':j,'delta':list(engine.sub(A[j][0],A[i][0]))}
        roots=[find((A[n][1],1)) for n in (i,j)];known={labels[root] for root in roots if root in labels}
        if len(known)>1:raise ValueError('declared pair glue identity collision')
        label=next(iter(known)) if known else 'a' if role=='old' else 'current-g'
        for root in roots:
            labels[root]=label
    rows={t:[None]*4 for t in names}
    for t in names:
        for d in range(4):
            if (t,d) in used:
                root=find((t,d));labels.setdefault(root,'zx-private-'+str(len(labels)));rows[t][d]=labels[root]
    triple=lambda A:[[p[0],p[1],t] for p,t in A]
    return dict(parameters,id='ZX-'+identity,table_NESW=rows,rank={t:n for n,t in enumerate(names)},seed=triple(seed),
        native_seed_parent=triple(seed[:1])[0],paths={'O':triple(O),'P':triple(P)},K=len({tuple(r) for r in rows.values()}),
        designated_pairs=pairs,actual_H_completeness='NOT_CLAIMED',frozen_MW17_frame='NOT_CLAIMED')


def build(base,spec,recipe):
    if recipe['mode']=='recolored':return zv.build(base,recipe)
    if recipe['mode'].startswith('exterior'):
        ex=spec['exterior'];O=hosts._word(base['paths']['O']);original=hosts._word(base['paths']['P']);end=next(n for n,(p,t) in enumerate(original) if p==tuple(ex['prefix_end']))
        positions=expand(ex['waypoints'])+expand(recipe['tail'])[1:];at={(7,-1):'C047',(0,-4):'R',(0,-3):'U',(11,-2):'ALT' if recipe['mode']=='exterior-alt' else 'R'}
        P=original[:end+1]+[(p,at.get(p,'EXT'+str(n))) for n,p in enumerate(positions[1:])]
        seed=hosts._word(base['seed'])+[(tuple(ex['added_seed']),'EXTRA_SEED')];inherited=dict(base['table_NESW'])
        if recipe['mode']=='exterior-alt':
            A_recipe=dict(recipe,mode='exterior');A=build(base,spec,A_recipe);inherited=dict(A['table_NESW']);alt=list(inherited['R']);alt[0]=None;inherited['ALT']=alt
        result=compile_model(recipe['id'],O,P,seed,{k:base[k] for k in ('m','h','ell2','zone')},
            {'old':[[0,0],[6,0]],'current':ex['current_senders']},inherited=inherited)
        result['added_seed_scope']=ex['scope'];return result
    raw=spec['intrinsic'];positions=expand(raw['common']);shared=[(p,'T' if p in ((1,0),(7,0)) else 'I'+str(n)) for n,p in enumerate(positions)]
    oldtype=next(t for p,t in shared if p==(4,0));O=shared+[(p,'IO'+str(n)) for n,p in enumerate(expand(raw['O_tail'])[1:])]
    at={(9,0):'T',(10,0):oldtype};P=shared+[(p,at.get(p,'IP'+str(n))) for n,p in enumerate(expand(raw['P_tail'])[1:])]
    return compile_model(recipe['id'],O,P,[((-4,6),'Seed')],{k:raw[k] for k in ('m','h','ell2','zone')},
        {'old':[[0,0],[6,0]],'current':[[0,0],[8,0]]})


def no_return(S,P,F,delta,older_delta):
    if delta is None:return {'status':'UNSUPPLIED_GEOMETRIC_FORK','NO_RETURN':None,'overlaps':[]}
    overlaps=[{'P_index':a,'F_index':r,'position':p,'P_type':t,'F_type':u,'fulltype_agreement':observe._type_equal(S,t,u),
        'at_current_fork_receiver':a==delta,'older_index_at_or_after_aligned_fork':None if older_delta is None else r>=older_delta}
        for a,(p,t) in enumerate(P) if a>=delta for r,(q,u) in enumerate(F) if p==q]
    agree=[r for r in overlaps if r['fulltype_agreement']]
    return {'status':'MEASURED','delta_P':delta,'delta_F':older_delta,'NO_RETURN':not agree,
        'strict_after_delta_NO_RETURN':not any(r['P_index']>delta for r in agree),
        'boundary_at_delta_agreements':[r for r in agree if r['P_index']==delta],
        'position_overlap_count':len(overlaps),'fulltype_agreement_count':len(agree),'overlaps':overlaps,
        'scope':'all P indices >= delta versus every old retained index, including old native prefix'}


def evaluate(case,*,deadline,checkpoint=None):
    row=zw.attempt(case,deadline=deadline,checkpoint=checkpoint,run_closure=False)
    row['first_failed_requested_subset_field']=row.get('first_failed_field')
    if 'old_replay' not in row:return row
    S=shift4_zs.system(case);P=hosts._word(case['paths']['P']);F=row['old_replay']['retained_word'];alignment=row.get('alignment',{})
    nr=no_return(S,P,F,alignment.get('delta'),alignment.get('older_geometric_index'));row['NO_RETURN_audit']=nr
    current=row.get('calls',{}).get('current',{}).get('certificate',{});legacy=row['legacy_seven_fields']
    general={('current_good_enclosing_any_record_leaf' if name=='current_good_allowed_leaf' else name):(ord2.good(current) if name=='current_good_allowed_leaf' else value) for name,value in legacy.items()}
    row['all_good_enclosing_leaf_flag']=None if not current.get('leaf') else ord2.good(current)
    row['P4_or_proper_P9_subset_flag']=None if not current.get('leaf') else current['leaf'] in ('P4','P9')
    settled=None if row['status'].startswith('UNKNOWN') else True
    conditions=[('upstream_observation_settled',settled)]+list(general.items())+[('postfork_old_bound',row.get('postfork_old_bound')),('post_current_replay_P_compatible',row.get('post_current_replay_P_compatible')),
        ('NO_RETURN',nr['NO_RETURN']),('O_precedes_P',row.get('actual_order')==['O','P'])]
    row['all_good_leaf_NO_RETURN_fields_hold']=all(v is True for n,v in conditions)
    row['requested_P4_P9_NO_RETURN_fields_hold']=row['all_good_leaf_NO_RETURN_fields_hold'] and row['P4_or_proper_P9_subset_flag'] is True
    row['first_failed_general_NO_RETURN_field']=next((n for n,v in conditions if v is not True),None)
    row['first_failed_requested_subset_field']=row['first_failed_general_NO_RETURN_field'] or ('current_P4_or_proper_P9' if row['P4_or_proper_P9_subset_flag'] is False else None)
    row['first_missing_general_kind']=next(('UNSUPPLIED_OR_UNKNOWN' if value is None else 'REFUTED' for name,value in conditions if value is not True),None)
    if checkpoint:checkpoint(row)
    if row['all_good_leaf_NO_RETURN_fields_hold']:
        D={k:hosts._word(A) for k,A in case['paths'].items()};hh=splice_closure.close(S,D,seconds=max(.001,deadline-time.process_time()));row['HH']=hh
        if checkpoint:checkpoint(row)
        if hh['status']=='COMPLETE':
            closed=splice_closure.close(S,{k:hosts._word(A) for k,A in hh['words'].items()},prefixes={'F_O':F},seconds=max(.001,deadline-time.process_time()));row['installed_H']=closed
            if checkpoint:checkpoint(row)
            if closed['status']=='COMPLETE':
                CD={k:hosts._word(A) for k,A in closed['words'].items()};row['closed_calls']=audit.classify(S,CD,deadline=deadline)
                row['closed_policies']={p:audit.schedule(S,CD,row['closed_calls'],p) for p in ('first_complete','latest_cutoff')}
                row['closure_status']='COMPLETE_FINITE_POLICIES' if all(v['complete'] for v in row['closed_calls'].values()) and not any(v['status'].startswith('UNKNOWN') for v in row['closed_policies'].values()) else 'UNKNOWN_CLOSED_STAGE_OR_CALLS'
        if row['closure_status']=='NOT_ACTIVATED':row['closure_status']='UNKNOWN_CLOSURE_CAP'
    if row['closure_status'].startswith('UNKNOWN'):row['status']='UNKNOWN_CLOSURE_OR_POLICY'
    return row


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=120);p.add_argument('--wall-seconds',type=float,default=240);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    path=root/'sim/fixtures/hosts/no_return_zx.json';spec=json.loads(path.read_text());base=json.loads(nonp4_zu4.load_pinned(root,spec['base_receipt']))['attempts'][4]['model'];target=Path(a.out)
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
                case=build(base,spec,recipe)
                def progress(row):out['active_attempt_partial']=row;save()
                row=evaluate(case,deadline=started+a.seconds,checkpoint=progress)
            except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
                row={'id':recipe['id'],'status':'UNKNOWN','error':type(error).__name__+': '+str(error)};out['attempts'].append(row);save()
                if 'UNKNOWN_WALL_DEADLINE' in str(error):break
                continue
            out['attempts'].append(row);out.pop('active_attempt_partial',None);save()
        out.update(status=zt.aggregate_status(out['attempts'],len(spec['attempts'])),CPU_seconds=time.process_time()-started);save()
    finally:signal.setitimer(signal.ITIMER_REAL,0)


if __name__=='__main__':main()
