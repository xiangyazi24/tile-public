"""Five fixed post-last-contact old-ray pair attempts, using maintained rules.

Orientation/inside-loop fields are diagnostics, not extra eligibility gates.
Closure is attempted only after all requested old/current record, residual,
native P3 closing-owner and strict post-last-contact ray-pair checks pass.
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
from . import engine,hosts,ord2,receiver_offset_zv as zv,no_return_zx as zx,p3_loop_zy as zy,absent_owner_zw as zw,postfork_zt as zt,splice_closure,shift4_audit_zs as audit,nonp4_zu4
from .east_preflight_zs2 import expand
from ..results import snapshot


def build(base,spec,recipe):
    if recipe['mode']=='inherited':return zv.build(base,recipe)
    O=hosts._word(base['paths']['O']);oldP=hosts._word(base['paths']['P']);interior=recipe['mode']=='left-interior'
    start=(8,0) if interior else (7,0);end=next(n for n,(p,t) in enumerate(oldP) if p==start)
    positions=expand(spec['left_interior_prefix'] if interior else spec['left_exterior_prefix'])+expand(recipe['tail'])[1:]
    fixed={(7,-1):'C047',(8,-1):'C048',(0,-5):'R',(12,-1):'C052',(6,-3):'ALT' if recipe['mode']=='left-alt' else 'R'}
    P=oldP[:end+1]+[(p,fixed.get(p,'LEFT'+str(n))) for n,p in enumerate(positions[1:])]
    for match in recipe['copy_matches']:
        source=tuple(match['source']);t=next(t for p,t in P if p==source);native=tuple(match['native']);P=[(p,t if p==native else u) for p,u in P]
    seed=hosts._word(base['seed'])+[(tuple(spec['added_seed']),'EXTRA_SEED')];inherited=dict(base['table_NESW'])
    if recipe['mode']=='left-alt':
        ordinary=build(base,spec,dict(recipe,mode='left'));inherited=dict(ordinary['table_NESW']);alt=list(inherited['R']);alt[1]=None;inherited['ALT']=alt
    return zx.compile_model(recipe['id'],O,P,seed,dict(m=base['m'],h=base['h'],ell2=base['ell2'],zone=spec['local_zone']),
        {'old':[[0,0],[6,0]],'current':spec['current_senders']},inherited=inherited)


def old_loop_audit(case,row):
    c=row.get('calls',{}).get('old',{}).get('certificate',{})
    if c.get('leaf')!='P4' or 'old_replay' not in row:return {'status':'UNSUPPLIED_OLD_P4_REPLAY','native_P3_complete':None,'double_strict_after_last':None}
    E=hosts._word(c['E']);F=row['old_replay']['retained_word'];P=hosts._word(case['paths']['P']);z=zy.word([c.get('z_Q',c.get('z'))])[0]
    loop=zy.closing_loop(E,z,{p:t for p,t in hosts._word(case['seed'])},c['j']);align=zy.alignment(case,P,F)
    complete=zy.same_word(case,E,F);native=complete and loop.get('owner_class')=='NATIVE_PREFIX' and loop['status']=='SIMPLE_E_LOOP'
    out={'status':'AUDITED_SAVED_OLD_WORD','closing':loop,'F_equals_E':complete,'native_P3_complete':native,
        'alignment':align,'double_strict_after_last':None,'orientation_is_not_an_eligibility_gate':True}
    if loop.get('polygon') is not None and align['delta_P'] is not None:
        out['P_delta_location']=zy.point_location(P[align['delta_P']][0],loop['polygon'])
    if loop['status']=='SIMPLE_E_LOOP':
        contacts=zy.contact_inventory(case,P,F,loop['c'],align['delta_P']);out['contacts']=contacts
        last=contacts['last_loop_fulltyped'];out['global_last_loop_typed']=last;out['global_last_loop_positional']=contacts['last_loop_positional']
        k=c['k'];col=F[k][0][0]+F[k+1][0][0];y=F[k][0][1];hits=engine.ray_hit(col,y,P);a=None if last is None else last['P_index']
        crossing=[{'P_edge_index':t,'endpoints':P[t:t+2],'direction':engine.heading(P[t][0],P[t+1][0]),
            'relation_to_last_loop_typed':None if a is None else 'BEFORE' if t<a else 'JOIN_EDGE' if t==a else 'AFTER'} for t in hits]
        out['whole_P_old_ray_crossings']=crossing
        after=[r for r in crossing if r['relation_to_last_loop_typed']=='AFTER'];eps=c['eps'];entry,exit=('W','E') if eps>0 else ('E','W')
        out['opposite_crossing_pairs_strict_after']=[[r['P_edge_index'],s['P_edge_index']] for n,r in enumerate(after) for s in after[n+1:] if r['direction']==entry and s['direction']==exit]
        out['double_strict_after_last']=None if a is None else bool(out['opposite_crossing_pairs_strict_after'])
        out['protected_exit']=zy.protected_exit(case,row,F,P,c,loop,align)
    return out


def evaluate(case,*,deadline,checkpoint=None):
    row=zw.attempt(case,deadline=deadline,checkpoint=checkpoint,run_closure=False);row['ray_pair_audit']=old_loop_audit(case,row)
    row['native_position_repeats']={name:[{'first_index':a,'later_index':b,'position':p} for b,(p,t) in enumerate(A)
        for a,(q,u) in enumerate(A[:b]) if p==q] for name,A in ((name,hosts._word(A)) for name,A in case['paths'].items())}
    if 'legacy_seven_fields' not in row:return row
    current=row.get('calls',{}).get('current',{}).get('certificate',{});legacy=row['legacy_seven_fields'];loop=row['ray_pair_audit']
    general={('current_good_enclosing_any_leaf' if k=='current_good_allowed_leaf' else k):(ord2.good(current) if k=='current_good_allowed_leaf' and current else v) for k,v in legacy.items()}
    base=[('upstream_observation_settled',None if row['status'].startswith('UNKNOWN') else True)]
    extra=[('postfork_old_bound',row.get('postfork_old_bound')),('post_current_replay_P_compatible',row.get('post_current_replay_P_compatible')),
        ('old_native_P3_complete',loop['native_P3_complete']),('double_old_ray_strict_after_global_last_loop',loop['double_strict_after_last']),('O_precedes_P',row.get('actual_order')==['O','P'])]
    requested=base+list(legacy.items())+extra;allleaf=base+list(general.items())+extra
    row['all_requested_ray_pair_fields_hold']=all(v is True for n,v in requested)
    row['all_good_leaf_ray_pair_fields_hold']=all(v is True for n,v in allleaf)
    row['first_failed_ray_pair_field']=row.get('first_failed_field') if 'old_replay' not in row else next((n for n,v in requested if v is not True),None)
    row['first_failed_general_ray_pair_field']=row.get('first_failed_field') if 'old_replay' not in row else next((n for n,v in allleaf if v is not True),None)
    if checkpoint:checkpoint(row)
    if row['all_requested_ray_pair_fields_hold']:
        F=row['old_replay']['retained_word'];D={k:hosts._word(A) for k,A in case['paths'].items()};S=zw.shift4_zs.system(case)
        hh=splice_closure.close(S,D,seconds=max(.001,deadline-time.process_time()));row['HH']=hh
        if checkpoint:checkpoint(row)
        if hh['status']=='COMPLETE':
            closed=splice_closure.close(S,{k:hosts._word(A) for k,A in hh['words'].items()},prefixes={'F_O':F},seconds=max(.001,deadline-time.process_time()));row['installed_H']=closed
            if checkpoint:checkpoint(row)
            if closed['status']=='COMPLETE':
                CD={k:hosts._word(A) for k,A in closed['words'].items()};row['closed_calls']=audit.classify(S,CD,deadline=deadline)
                row['closed_policies']={p:audit.schedule(S,CD,row['closed_calls'],p) for p in ('first_complete','latest_cutoff')}
                row['closure_status']='COMPLETE_FINITE_POLICIES' if all(v['complete'] for v in row['closed_calls'].values()) and not any(v['status'].startswith('UNKNOWN') for v in row['closed_policies'].values()) else 'UNKNOWN_CLOSED_CALLS_OR_STAGE'
        if row['closure_status']=='NOT_ACTIVATED':row['closure_status']='UNKNOWN_CLOSURE_CAP'
        row['ray_pair_audit']=old_loop_audit(case,row)
    if row['closure_status'].startswith('UNKNOWN'):row['status']='UNKNOWN_CLOSURE_OR_POLICY'
    return row


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=120);p.add_argument('--wall-seconds',type=float,default=240);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    path=root/'sim/fixtures/hosts/ray_pair_zz.json';spec=json.loads(path.read_text());base=json.loads(nonp4_zu4.load_pinned(root,spec['base_receipt']))['attempts'][4]['model'];target=Path(a.out)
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
