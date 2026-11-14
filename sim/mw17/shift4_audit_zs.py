"""Bounded finite-domain SHIFT audit using maintained closure/call/core APIs.

The closed listed domains are not complete actual H. Escape leaves are retained
even when experimental selectors search only good Conclusion2 records. A raw
escape never becomes a current retained reference or a historical prefix.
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
from . import engine,hosts,observe,ord2,shift4_zs,splice_closure,rep_choice_zo3 as choices
from ..core import replay_literal
from ..results import digest,snapshot

FIXTURE_SHA='5c03ec4c0203db1f751a01a28d1a178c953d9b4fcd938e19a7a7834adfa66114'


def choose_good(calls,policy):
    good=[r for r in calls if isinstance(r.get('certificate'),dict) and ord2.good(r['certificate'])]
    if not good:return None
    if policy=='first_complete':return min(good,key=lambda r:(r['pair']['j'],r['pair']['i']))
    if policy=='latest_cutoff':return min(good,key=lambda r:(-r['certificate']['k'],r['pair']['j'],r['pair']['i']))
    raise ValueError('unknown fixed policy')


def schedule(S,domain,classified,policy):
    labels=list(domain);paths=list(domain.values());alpha=dict(S.seed);stages=[]
    for n,A,g in engine.order_H(S,[{'path':p} for p in paths]):
        label=labels[n];entry=classified[label]
        if not observe._compatible(S,alpha,A):stages.append({'word':label,'action':'SKIP_BLOCKED'});continue
        if not entry['complete']:return {'status':'UNKNOWN_UNSETTLED_CALLS','stages':stages,'at_word':label,'finite_postfork_survivor':None}
        chosen=choose_good(entry['calls'],policy)
        if chosen is None:
            return {'status':'NO_CONCLUSION2_RECORD_FOR_UNBLOCKED_WORD','at_word':label,'stages':stages,
                'finite_postfork_survivor':False,'scope':'this experimental finite-domain assignment cannot advance; not actual-H no-stage evidence'}
        c=chosen['certificate'];replay=replay_literal(S.physical_system,c['E'],initial=alpha)
        if replay['stop'] is not None and replay['stop']['action']=='NO_LEGAL_ATTACHMENT':
            return {'status':'UNKNOWN_INVALID_REPLAY','at_word':label,'stop':replay['stop'],'stages':stages,'finite_postfork_survivor':None}
        alpha=replay['assembly'];strict=len(replay['retained_word'])<len(c['E']);compatible=observe._compatible(S,alpha,A)
        stages.append({'word':label,'action':'REPLAY','pair':chosen['pair'],'leaf':c['leaf'],
            'strict':strict,'current_compatible_after':compatible,'retained_tiles':len(replay['retained_word']),
            'retained_sha256':digest(replay['retained_word']),'stop':replay['stop']})
        if strict and compatible:return {'status':'UNKNOWN_UNCLASSIFIED_STRICT_STAGE','stages':stages,'finite_postfork_survivor':None,
            'scope':'a strict compatible replay needs the full observer gates; not promoted by this driver'}
    return {'status':'COMPLETED_BLOCKING_SCHEDULE','stages':stages,'finite_postfork_survivor':False,
        'scope':'one finite listed-domain schedule; no compatible strict stage observed'}


def classify(S,domain,*,deadline,pair_cap=10000,checkpoint=None):
    paths=list(domain.values());result={}
    for label,A in domain.items():
        catalog,g=engine.rep_pairs(S,A,S.m);entry={'complete':False,'catalog_size':len(catalog),'calls':[]};result[label]=entry
        entry['six_catalog_comparison']=choices.compare_catalogs(S,A,deadline=deadline)
        if entry['six_catalog_comparison']['status']!='MATCH':entry['cap_reason']='SIX_CATALOG_UNSETTLED_OR_MISMATCH';continue
        order=sorted(catalog,key=lambda p:(p['j'],p['i']))
        for pair in order:
            if len(entry['calls'])>=pair_cap or time.process_time()>=deadline:entry['cap_reason']='PAIR_OR_CPU_CAP';break
            row={'pair':pair,'status':'UNKNOWN'};entry['calls'].append(row)
            if checkpoint:checkpoint(result)
            try:
                c,bound=choices.call_with_bounds(S,paths,A,pair);kind=hosts.classify_call(c)
                row.update(status='MEASURED',raw_class=kind,certificate=c,period_bound=bound)
                if kind=='CAPPED_UNKNOWN':row['status']='UNKNOWN_PERIOD_CAP';entry['cap_reason']='PERIOD_CAP';break
                if kind.startswith('ESCAPE'):
                    row['literal_escape']=choices.paid_escape(S,A,c)
                if ord2.good(c):
                    row['native_reference']=hosts.native_validation(S,c['E'])
                    if row['native_reference']['status']!='MATCH' or not all(S.inbox(p) and p[1]!=S.h for p,t in c['E']):
                        row['status']='UNKNOWN_BAD_ENCLOSING_REFERENCE';entry['cap_reason']='REFERENCE_VALIDATION';break
            except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
                if 'UNKNOWN_WALL_DEADLINE' in str(error):raise
                row.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));entry['cap_reason']='CALL_ERROR';break
        else:entry['complete']=True
        if checkpoint:checkpoint(result)
    return result


def run(root,*,seconds=120,checkpoint=None):
    started=time.process_time();root=Path(root);path=root/'sim/fixtures/hosts/shift4_postfork_zs.json';data=path.read_bytes()
    if hashlib.sha256(data).hexdigest()!=FIXTURE_SHA:raise ValueError('SHIFT literal fixture pin mismatch')
    case=json.loads(data);S=shift4_zs.system(case);originals={k:hosts._word(case['paths'][k]) for k in ('O','P')}
    out={'status':'UNKNOWN_IN_PROGRESS','fixture_sha256':FIXTURE_SHA,'frame_scope':case['frozen_MW17_frame'],
        'actual_zone':case['zone'],'complete_actual_H':False,'scope':'finite typed-word closures and explicit frozen historical prefix inventory',
        'raw_calls':{},'printed_Conclusion1_witnesses':[]}
    def save():
        out['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    out['original_validation']={r:{'native':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),'in_zone':all(S.inbox(p) for p,t in A)} for r,A in originals.items()}
    if not all(v['native']['status']=='MATCH' and v['first_h']['status']=='MATCH' and v['in_zone'] for v in out['original_validation'].values()):
        out['status']='MISMATCH_ORIGINAL_WORD';save();return out
    save();fixed={};prefixes={}
    for role,name in (('old','O'),('current','P')):
        A=originals[name];pair=case['designated_pairs'][role];legal=choices.six_properties(S,A,pair)
        if not legal['legal']:out['raw_calls'][role]={'status':'MISMATCH_DECLARED_REP','six_properties':legal};continue
        c,bound=choices.call_with_bounds(S,list(originals.values()),A,pair);fixed[role]=c
        out['raw_calls'][role]={'six_properties':legal,'certificate':c,'period_bound':bound,'raw_class':hosts.classify_call(c),'good':ord2.good(c)}
        if hosts.classify_call(c).startswith('ESCAPE'):
            paid=choices.paid_escape(S,A,c);out['raw_calls'][role]['literal_escape']=paid
            if paid['status']=='MATCH':out['printed_Conclusion1_witnesses'].append({'scope':'initial fixed finite-domain call','word':name,'pair':pair,'witness':paid})
        if role=='old' and ord2.good(c) and hosts.native_validation(S,c['E'])['status']=='MATCH':
            replay=replay_literal(S.physical_system,c['E'])
            if replay['stop'] is None:
                prefixes['F_O']=replay['retained_word'];out['old_F_authentication']={'retained_tiles':len(prefixes['F_O']),
                    'retained_sha256':digest(prefixes['F_O']),'original_certificate_sha256':digest(c),
                    'scope':'original D2 good old call, fresh full-seed replay; historical generator after enlargement'}
        save()
    if ord2.good(fixed.get('current',{})):
        out['current_F']='UNSUPPLIED_UNEXPECTED_GOOD_CURRENT_CALL'
        out['status']='UNKNOWN_UNIMPLEMENTED_CURRENT_PREFIX';save();return out
    out['current_F']='UNSUPPLIED_NO_ADOPTED_ESCAPE_OR_AUXILIARY_PREFIX'
    hh=splice_closure.close(S,originals,word_cap=64,round_cap=16,seconds=max(.001,seconds-(time.process_time()-started)))
    out['HH_closure']=hh;save()
    if hh['status']!='COMPLETE':out['status']='UNKNOWN_HH_CLOSURE_CAP';save();return out
    if not prefixes:out['status']='UNKNOWN_NO_AUTHENTICATED_OLD_PREFIX';save();return out
    installed=splice_closure.close(S,{k:hosts._word(w) for k,w in hh['words'].items()},prefixes=prefixes,
        word_cap=64,round_cap=16,seconds=max(.001,seconds-(time.process_time()-started)))
    out['installed_closure']=installed;out['installed_inventory_scope']='ONLY_F_O_AUTHENTICATED; no current record invented';save()
    if installed['status']!='COMPLETE':out['status']='UNKNOWN_INSTALLED_CLOSURE_CAP';save();return out
    domain={k:hosts._word(w) for k,w in installed['words'].items()}
    def classified_progress(value):out['closed_domain_calls']=value;save()
    classified=classify(S,domain,deadline=started+seconds,checkpoint=classified_progress);out['closed_domain_calls']=classified
    out['policies']={p:schedule(S,domain,classified,p) for p in ('first_complete','latest_cutoff')}
    for label,entry in classified.items():
        for row in entry['calls']:
            if row.get('literal_escape',{}).get('status')=='MATCH':out['printed_Conclusion1_witnesses'].append({'scope':'closed finite-domain call','word':label,'pair':row['pair'],'witness':row['literal_escape']})
    out['global_box_confinement']='REFUTED_BY_PAID_LITERAL_ESCAPE' if out['printed_Conclusion1_witnesses'] else 'UNKNOWN_NO_ALL_PRODUCTION_CLOSURE'
    out['terminal_scope']='DIRECT_ESCAPE_IF_PAID; no invented P4-to-P6 killing chain'
    out['actual_H_stage_status']='UNSUPPLIED_NOT_COMPLETE_ACTUAL_H'
    out['status']='MEASURED_COMPLETE_FINITE_CALL_CLASSIFICATION' if all(e['complete'] for e in classified.values()) else 'UNKNOWN_UNSETTLED_FINITE_CALLS';save();return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=120);p.add_argument('--wall-seconds',type=float,default=240);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True)
    identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    def save(v):target.write_text(json.dumps(snapshot(dict(v,**identity)),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds)
    try:value=run(root,seconds=a.seconds,checkpoint=save)
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    save(value)


if __name__=='__main__':main()
