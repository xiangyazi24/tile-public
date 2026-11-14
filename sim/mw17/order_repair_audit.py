"""Bounded standard pipeline under reversed clause (B); LOCAL-ONLY 471.3(b) readings."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'


def fingerprint():
    root=Path(__file__).resolve().parents[1]
    return {str(p.relative_to(root.parent)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob('*.py'))}


BOOT=fingerprint()
from . import complete_old_rows,engine,actual_history as ah,hosts,observe,shift4_zs,same_key_audit
from ..results import snapshot

CAPS={'nodes':50000,'census_seconds':1,'words':2000,'call_seconds':2,'phase_seconds':1,
      'ledger_search_seconds':.5,'ledger_search_nodes':5000}


def run_standard(model,checkpoint):
    with engine.clause_b_reversed(True):
        return complete_old_rows.audit_model(model,caps=CAPS,checkpoint=checkpoint)


def admission(chron):
    """The current P own-word frontier is the target; earlier own-word failures are not."""
    rows=chron.get('steps',[])
    p=next((r for r in rows if 'P' in r.get('named_words',[])),None)
    old=next((r for r in rows if 'O' in r.get('named_words',[])),None)
    if p is None:return {'status':'UNSUPPLIED_P_NOT_REACHED','chronology_status':chron.get('status')}
    prior=[r for r in rows if r['rank']<p['rank']]
    failed=next((r for r in prior if r.get('action')=='REPLAY' and r.get('word_compatible_after') is not False),None)
    earlier_ok=failed is None
    holds=(p.get('action')=='REPLAY' and p.get('compatible_before') is True and old is not None
           and old.get('action')=='REPLAY' and old['rank']<p['rank'] and earlier_ok)
    return {'status':'ACTUAL_LEAST_COMPATIBLE_TARGET_REACHED' if holds else 'NOT_ADMITTED_NAMED_TARGET',
        'P_rank':p['rank'],'P_action':p.get('action'),'P_compatible_before':p.get('compatible_before'),
        'P_compatible_after':p.get('word_compatible_after'),'P_own_guard_is_target':
            chron.get('status')=='UNKNOWN_OWN_WORD_REMAINS_COMPATIBLE' and p.get('word_compatible_after') is True,
        'all_prior_replayed_originals_blocked':earlier_ok,'first_prior_own_guard_rank':None if failed is None else failed['rank'],
        'O_rank':None if old is None else old['rank'],'O_action':None if old is None else old.get('action')}


def residual_fields(S,P,EO,FO,cert,alpha_before):
    """Literal actual retained-old geometry; no hypothetical installation is generated."""
    fork=observe.aligned_geometric_fork(S,P,FO);delta=fork.get('delta');oldsucc=fork.get('delta_old')
    q=None if delta is None else delta-1;k=cert['k'];al=same_key_audit.align_selected(S,P,EO,k)
    contacts=same_key_audit.meetings(S,P,FO)
    after=[] if q is None else [x for x in contacts if x['P_index']>q]
    native_loop=observe.native_loop(EO,cert['z'],k) if cert.get('z') else None
    enclosure={'status':'UNSUPPLIED_NO_SIMPLE_NATIVE_P3_LOOP'}
    if native_loop and native_loop['simple'] and native_loop['native'] and delta is not None:
        locations=[{'P_index':i,'position':P[i][0],
            'location':observe.point_in_closed_curve(native_loop['vertices'],P[i][0])} for i in range(delta,len(P))]
        enclosure={'status':'MEASURED_NATIVE_P3_LOOP','postfork_locations':locations,
                   'first_successor_outside':locations[0]['location']=='OUTSIDE' if locations else None}
    # A native P3 loop covers only the owner-return case. Type-I seed connectors
    # and Type-II exits require their own source curve; no exterior inference here.
    return {'scope':'actual retained O before current P; O is the old W of 471.3(b)',
        'complete_old_replay':ah.physical_key(S,FO)==ah.physical_key(S,EO),
        'stored_selected_alignment':al,'fork':fork,'SIDE_true':fork.get('SIDE_FP') is True,
        'old_successor_inside_D':None if oldsucc is None else oldsucc>=k+2,
        'q':q,'old_successor':oldsucc,'old_actual_k':k,
        'P_fork_successor':None if delta is None else P[delta],
        'old_fork_successor':None if oldsucc is None else FO[oldsucc],
        'LATE_tail':same_key_audit.ray_tail_hits(P,q,EO[k:k+2]),
        'strict_post_q_crossing_pairs':{'status':'UNSUPPLIED_NO_FORK'} if q is None else
            observe.old_ray_crossings(P,EO[k][0][0]+EO[k+1][0][0],EO[k][0][1],after=q,
                                      eps=engine.ell_glue(P,S.ell2)['sign']),
        'all_postfork_contacts_with_retained_old':after,
        'no_installed_old_postfork_contact':None if q is None else not after,
        'P_compatible_before':observe._compatible(S,alpha_before,P),
        'postfork_installed_contacts_all_owners':None if q is None else [
            {'P_index':i,'position':p,'P_type':t,'installed_type':alpha_before[p],
             'same_fulltype':observe._type_equal(S,t,alpha_before[p])}
            for i,(p,t) in enumerate(P) if i>q and p in alpha_before],
        'enclosure_exterior':enclosure,
        'native_P3_loop_diagnostic':native_loop}


def extract_actual(model,base):
    S=shift4_zs.system(model);cat=base.get('catalog',{});out={}
    if not base.get('all_calls_frozen_before_replay'):
        return {'status':'UNSUPPLIED_ALL_IMMUTABLE_FIXED_CALLS_REQUIRED'}
    calls={c['catalog_index']:c for c in cat['fixed_calls']}
    named={n:hosts._word(w) for n,w in model['paths'].items()}
    for policy,chron in base.get('chronologies',{}).items():
        item={'admission':admission(chron),'scope':'actual schedule; source_every_E replay alone does not pay leastness'}
        if policy!='ledger_SKIP':item['admission_scope']='COMPARISON_ONLY_NOT_LEAST_SELECTION'
        alpha=dict(S.seed);old=None
        for row in chron.get('steps',[]):
            if 'P' in row.get('named_words',[]) and row.get('action')=='REPLAY':
                if old:
                    c=ah.replay_certificate(calls[old['catalog_index']]['certificate'])
                    item['residual_471_3b']=residual_fields(S,named['P'],c['E'],hosts._word(old['retained_word']),c,alpha)
                else:item['residual_471_3b']={'status':'UNSUPPLIED_NO_ACTUAL_OLD_RECORD'}
                break
            if row.get('action')=='REPLAY':
                alpha.update(hosts._word(row['retained_word']))
                if 'O' in row.get('named_words',[]):old=row
        schedule=base.get('ledger',{}).get('schedules',{}).get(policy,{})
        item['actual_schedule_ledger']={k:schedule.get(k) for k in ('stage_status','chronology_status','fields','kill')}
        out[policy]=item
    return out


def audit_fixture(fixture,out):
    target=Path(out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    raw=Path(fixture).read_bytes();model=json.loads(raw)
    rec={'status':'UNKNOWN_IN_PROGRESS','source_before_import':BOOT,'source_before':fingerprint(),
        'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'fixture_sha256':hashlib.sha256(raw).hexdigest(),'path_order':'CLAUSE_B_REVERSED',
        'geometric_priority':'UNCHANGED','scope':'complete local-box catalog only; not frozen-frame proof'}
    target.parent.mkdir(parents=True,exist_ok=True)
    def save(base):
        rec['result']=base;target.write_text(json.dumps(snapshot(rec),indent=2,sort_keys=True)+'\n')
    def expire(*args):raise TimeoutError('UNKNOWN_PROCESS_CPU_OR_WALL_CAP')
    resource.setrlimit(resource.RLIMIT_CPU,(9,10));signal.signal(signal.SIGXCPU,expire)
    signal.signal(signal.SIGALRM,expire);signal.alarm(45)
    try:
        base=run_standard(model,save)
        with engine.clause_b_reversed(True):rec['actual']=extract_actual(model,base)
        rec['status']=base['status']
    except (TimeoutError,MemoryError,ValueError,KeyError,IndexError,AssertionError,TypeError) as e:
        rec.update(status='UNKNOWN',error=type(e).__name__+': '+str(e))
    finally:
        signal.alarm(0);rec['source_after']=fingerprint();rec['source_stable']=BOOT==rec['source_before']==rec['source_after']
        if not rec['source_stable']:rec['status']='INVALIDATED_SOURCE_CHANGE'
        target.write_text(json.dumps(snapshot(rec),indent=2,sort_keys=True)+'\n')
    return rec


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',required=True);p.add_argument('--out',required=True)
    a=p.parse_args();audit_fixture(a.fixture,a.out)
