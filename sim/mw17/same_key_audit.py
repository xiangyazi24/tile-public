"""Bounded same-key C-row observations over the maintained complete-catalog audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
if __package__ in (None, ''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'


def fingerprint():
    root=Path(__file__).resolve().parents[1]
    return {str(p.relative_to(root.parent)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob('*.py'))}


BOOT=fingerprint()
from . import complete_old_rows, actual_history as ah, engine, hosts, observe, shift4_zs, ord2, carrier_matrix, harness
from ..core import replay_literal
from ..results import snapshot


def align_selected(S,P,W,k):
    """Align actual literal cutoff indices only through verified selected full-tile edges."""
    gp,gw=engine.ell_glue(P,S.ell2),engine.ell_glue(W,S.ell2)
    out={'P_selected':gp,'older_selected':gw,'status':'UNSUPPLIED','aligned_P_cutoff':None}
    if gp is None or gw is None:return out
    p,f=gp['index'],gw['index']
    same=(gp['col2'],gp['y'],gp['sign'])==(gw['col2'],gw['y'],gw['sign']) and all(
        P[p+n][0]==W[f+n][0] and observe._type_equal(S,P[p+n][1],W[f+n][1]) for n in (0,1))
    out.update(same_full_selected_edge_and_sign=same,p=p,f=f,actual_k=k)
    if not same or type(k) is not int:return out
    t=p+k-f;out.update(status='MEASURED_ALIGNMENT',aligned_P_cutoff=t)
    out['cutoff_position_fulltype_checks']=[{'offset':n,'available':0<=t+n<len(P) and 0<=k+n<len(W),
        'same_position':0<=t+n<len(P) and 0<=k+n<len(W) and P[t+n][0]==W[k+n][0],
        'same_fulltype':0<=t+n<len(P) and 0<=k+n<len(W) and observe._type_equal(S,P[t+n][1],W[k+n][1])}
        for n in (0,1)]
    out['stored_common_run_verified']=(k>=f and k+1<len(W) and t+1<len(P) and
        all(P[p+n][0]==W[f+n][0] and observe._type_equal(S,P[p+n][1],W[f+n][1])
            for n in range(k-f+2)))
    return out


def cutoff_order(w,o):
    a,b=w.get('aligned_P_cutoff'),o.get('aligned_P_cutoff')
    return None if a is None or b is None or not all(
        r.get('stored_common_run_verified') is True for r in (w,o)) else a>b


def inside_returned_branch(k,successor):
    return None if type(k) is not int or type(successor) is not int else successor>=k+2


def ray_tail_hits(P,start,edge):
    """Open south ray; tail-local indices become original absolute edge indices."""
    if start is None or not 0<=start<len(P) or len(edge)!=2:
        return {'status':'UNSUPPLIED','hits':None}
    a,b=edge
    if a[0][1]!=b[0][1] or abs(a[0][0]-b[0][0])!=1:
        return {'status':'UNSUPPLIED_NONHORIZONTAL_CUTOFF','hits':None}
    col=a[0][0]+b[0][0];y=a[0][1]
    indices=engine.ray_hit(col,y,P[start:])
    hits=[{'absolute_edge_index':start+i,'tail_edge_index':i,'endpoints':[P[start+i],P[start+i+1]],
           'midpoint':[(P[start+i][0][0]+P[start+i+1][0][0])/2,P[start+i][0][1]]} for i in indices]
    return {'status':'MEASURED_OPEN_RAY','tail_start':start,'ray_midpoint':[col/2,y],
            'visible':not hits,'hits':hits}


def named_stage(chron,name):
    found=next((r for r in chron.get('steps',[]) if name in r.get('named_words',[])),None)
    if found is None:return {'status':'UNSUPPLIED_NOT_REACHED','chronology_status':chron.get('status'),
                            'first_failed_rank':chron.get('first_failed_rank')}
    return {'status':'REACHED_REPLAY' if found.get('action')=='REPLAY' else 'REACHED_NOT_REPLAYED','step':found}


def meetings(S,P,E):
    return [{'P_index':i,'older_index':j,'position':p,'P_type':t,'older_type':u,
             'same_fulltype':observe._type_equal(S,t,u)}
            for i,(p,t) in enumerate(P) for j,(q,u) in enumerate(E) if p==q]


def old_contact_row(last,FO,alpha):
    """Row C concerns the E index not retained in F_O, irrespective of another owner."""
    if last is None:return None
    pos=tuple(last['position'])
    return dict(last,position_occupied_after_O=pos in alpha,
        installed_in_FO=any(p==pos for p,t in FO),
        E_O_index_uninstalled=last['older_index']>=len(FO),
        wrong_fulltype=not last['same_fulltype'],
        row_C=last['older_index']>=len(FO) and not last['same_fulltype'])


def stop_owner_indices(S,stop,F,alpha):
    if stop is None or tuple(stop['position']) not in alpha:return []
    pos=tuple(stop['position']);owner=alpha[pos]
    return [i for i,(p,t) in enumerate(F) if p==pos and observe._type_equal(S,t,owner)]


def geometry(S,words,certs,replays,alpha_after_O):
    P=words['P'];W=words['W'];O=words['O'];FW=replays['W']['retained_word'];FO=replays['O']['retained_word']
    EW,EO=certs['W']['E'],certs['O']['E'];kW,kO=certs['W']['k'],certs['O']['k']
    aw,ao=align_selected(S,P,EW,kW),align_selected(S,P,EO,kO)
    fork=observe.aligned_geometric_fork(S,P,FW)
    successor=fork.get('delta_old');q=None if fork.get('delta') is None else fork['delta']-1
    retained=meetings(S,P,FW);stored=meetings(S,P,EW);old=meetings(S,P,EO)
    aW=max(retained,key=lambda r:(r['P_index'],r['older_index'])) if retained else None
    tstar=max(stored,key=lambda r:(r['P_index'],r['older_index'])) if stored else None
    lastO=max(old,key=lambda r:(r['P_index'],r['older_index'])) if old else None
    lastO=old_contact_row(lastO,FO,alpha_after_O)
    stopO=replays['O']['stop'];owner=stop_owner_indices(S,stopO,FW,alpha_after_O)
    return {'alignment_W':aw,'alignment_O':ao,'actual_cutoff_W_after_O':cutoff_order(aw,ao),
        'F_W_P_first_geometric_fork':fork,'F_W_priority':fork.get('SIDE_FP') is False if 'SIDE_FP' in fork else None,
        'W_successor_index':successor,'W_returned_branch_lower_index':kW+2,
        'fork_successor_inside_returned_branch':inside_returned_branch(kW,successor),
        'aW_last_P_F_W_contact':aW,'tstar_last_P_E_W_contact':tstar,'O_global_last_meeting':lastO,
        'O_row_C':None if lastO is None else lastO['row_C'],
        'W_carrier_of_O_truncation':{'O_stop':stopO,'W_retained_indices':owner,'holds':bool(owner)},
        'VIS_W':{name:ray_tail_hits(P,start,EW[kW:kW+2]) for name,start in (
            ('fork_vertex_q',q),('last_retained_contact',None if aW is None else aW['P_index']),
            ('last_stored_contact',None if tstar is None else tstar['P_index']))}}


def observe_catalog(model,base):
    """No new calls: bind named words to the already-frozen complete-D certificates."""
    S=shift4_zs.system(model);catalog=base.get('catalog',{});census=catalog.get('census',{})
    names={n:hosts._word(model['paths'][n]) for n in ('W','O','P')}
    out={'scope':'actual catalog/schedules; hypothetical named replay is separately labelled',
         'actual_admission':{policy:{n:named_stage(base.get('chronologies',{}).get(policy,
             {'status':'UNSUPPLIED_BASE_AUDIT_DID_NOT_REACH_CHRONOLOGY'}),n) for n in names}
             for policy in ('ledger_SKIP','source_every_E')},'status':'UNSUPPLIED'}
    if census.get('status')!='COMPLETE_LOCAL_H' or not base.get('all_calls_frozen_before_replay'):
        return dict(out,missing='IMMUTABLE_COMPLETE_CATALOG_AND_ALL_FIXED_CALLS_REQUIRED')
    calls={r['catalog_index']:r for r in catalog['fixed_calls']};bound={}
    for n,W in names.items():
        index=next((i for i,r in enumerate(census['words']) if ah.physical_key(S,hosts._word(r['path']))==ah.physical_key(S,W)),None)
        if index is None:return dict(out,missing='NAMED_WORD_NOT_IN_COMPLETE_CATALOG',missing_name=n)
        bound[n]=calls[index]
    out['named_fixed_calls']=bound
    certs={n:ah.replay_certificate(c['certificate']) for n,c in bound.items()}
    if any(c is None or not ord2.good(c) or 'E' not in c for c in certs.values()):
        return dict(out,missing='NAMED_FIXED_CALL_MISSING_ESCAPE_OR_NOT_GOOD',status='MEASURED_NAMED_CALL_FAILURE')
    alpha=dict(S.seed);replays={};records=[]
    hyp={'scope':'HYPOTHETICAL W→O→P installation using actual fixed COMPLETE-D certs; NOT actual admission', 'steps':[]}
    for rank,n in enumerate(('W','O','P')):
        c=certs[n];before=alpha;replay=replay_literal(S.physical_system,c['E'],initial=alpha);replays[n]=replay;alpha=replay['assembly']
        step={'name':n,'compatible_before':observe._compatible(S,before,names[n]),'replay':replay}
        if n=='P':step['carrier_query']=carrier_matrix.carrier_query(S,names[n],c['E'],len(replay['retained_word']),before,records,current_rank=rank,named_old='O')
        hyp['steps'].append(step)
        if n=='O':alphaO=dict(alpha)
        records.append({'literal_index':rank,'id':n,'original_rank':rank,'replay':replay,'E':c['E'],'leaf':c['leaf']})
    hyp['geometry']=geometry(S,names,certs,replays,alphaO);out['hypothetical_named_order']=hyp
    out['actual_stage_geometry']={}
    for policy,c in base.get('chronologies',{}).items():
        stages={n:named_stage(c,n) for n in names}
        if any(r['status']!='REACHED_REPLAY' for r in stages.values()):
            out['actual_stage_geometry'][policy]={'status':'UNSUPPLIED_MISSING_NAMED_REPLAY','named_admission':stages};continue
        rows={n:stages[n]['step'] for n in names}
        ordered=rows['W']['rank']<rows['O']['rank']<rows['P']['rank']
        actual={'status':'MEASURED_ACTUAL_TARGETS','W_before_O_before_P':ordered,
                'P_targets':rows['P'].get('targets')}
        if ordered:
            retained={n:{'retained_word':hosts._word(rows[n]['retained_word']),'stop':rows[n]['stop']} for n in names}
            alpha=dict(S.seed)
            for row in c['steps']:
                if row.get('action')=='REPLAY':alpha.update(hosts._word(row['retained_word']))
                if row['rank']==rows['O']['rank']:break
            actual['geometry']=geometry(S,names,certs,retained,alpha)
        else:actual['geometry']={'status':'UNSUPPLIED_NAMED_HISTORY_ORDER'}
        out['actual_stage_geometry'][policy]=actual
    return dict(out,status='MEASURED_FIXED_CATALOG_BINDINGS')


def validate_first_exit(S,census):
    witness=census.get('first_zone_exit')
    if witness is None:return {'status':'UNSUPPLIED_NO_RETAINED_EXIT','catalog_status':census.get('status')}
    W=hosts._word(witness['path']);replay=replay_literal(S.physical_system,W,initial=dict(S.seed))
    fields={'nonempty':bool(W),'simple':len({p for p,t in W})==len(W),
            'prior_in_box':all(S.inbox(p) for p,t in W[:-1]),'last_outside':bool(W) and not S.inbox(W[-1][0]),
            'core_all_legal':replay['stop'] is None and len(replay['retained_word'])==len(W)}
    return {'status':'MATCH_POSITIVE_FIRST_OUTSIDE' if all(fields.values()) else 'UNKNOWN_EXIT_VALIDATION',
            'word':W,'seed_parents':witness['seed_parents'],'checks':fields,'core_replay':replay,
            'scope':'one seed-rooted positive simple first-outside word; independent of catalog completeness'}


def placement_config(placement,source_commit,extended_census=False,environ=None):
    """Only Batch may pay the larger compute placement; algorithm/domain stay identical."""
    if placement not in ('local','batch'):raise ValueError('unknown placement')
    env=os.environ if environ is None else environ
    if source_commit is not None and (len(source_commit)!=40 or any(c not in '0123456789abcdef' for c in source_commit)):
        raise ValueError('source commit must be a full lowercase hexadecimal SHA')
    if placement=='batch':
        if not env.get('BATCH_JOB_ID'):raise ValueError('Batch placement requires BATCH_JOB_ID')
        if source_commit is None:raise ValueError('packaged Batch source commit required')
        if extended_census:raise ValueError('Batch uses fixed 50k census, not the local extension')
        return {'process_soft_cpu':220,'process_hard_cpu':230,'wall_seconds':400,'rss_cap_bytes':4*1024**3,
            'audit_caps':{'nodes':50000,'census_seconds':10,'words':2000,'call_seconds':120,
                          'phase_seconds':30,'ledger_search_seconds':2,'ledger_search_nodes':30000}}
    return {'process_soft_cpu':9,'process_hard_cpu':10,'wall_seconds':45,
        'audit_caps':{'nodes':500000 if extended_census else 50000,'census_seconds':5 if extended_census else 1.5,
            'words':5000 if extended_census else 2000,'call_seconds':2,'phase_seconds':1,
            'ledger_search_seconds':.5,'ledger_search_nodes':5000}}


def native_W_true_zone_projection(S,model):
    """Same physical word/table; coordinate projection only, not a reframed simulation."""
    K=len({tuple(row[d] for d in 'NESW') for row in S.types.values()})
    values=harness.plan_values(K,S.m);spec={'kind':'flippedL','m':S.m,'N':values['N']}
    zone,_=harness.make_zone(spec);W=hosts._word(model['paths']['W'])
    first=next((i for i,(p,t) in enumerate(W) if not zone(p)),None)
    out={'scope':'COORDINATE_ONLY_PLAN_ZONE_PROJECTION; original table/seed/h/ell unchanged; distinct from explicit-box T4',
         'K':K,'plan_values':values,'projected_zone':spec,'native_W_first_outside_index':first}
    if first is None:return dict(out,status='NO_NATIVE_W_EXIT_ON_THIS_FINITE_WORD')
    prefix=W[:first+1];replay=replay_literal(S.physical_system,prefix,initial=dict(S.seed))
    checks={'prior_inside_projected_zone':all(zone(p) for p,t in prefix[:-1]),
            'last_outside_projected_zone':not zone(prefix[-1][0]),'simple':len({p for p,t in prefix})==len(prefix),
            'all_core_legal':replay['stop'] is None and len(replay['retained_word'])==len(prefix)}
    return dict(out,status='MATCH_NATIVE_W_PROJECTED_ZONE_EXIT' if all(checks.values()) else 'UNKNOWN',
                word=prefix,first_outside=prefix[-1],checks=checks,core_replay=replay)


def audit_fixture(fixture,out,*,extended_census=False,placement='local',source_commit=None):
    config=placement_config(placement,source_commit,extended_census)
    path=Path(out)
    if path.exists():raise ValueError('refusing receipt overwrite')
    path.parent.mkdir(parents=True,exist_ok=True)
    rec={'status':'UNKNOWN_IN_PROGRESS','source_before_import':BOOT,'source_before':fingerprint(),
         'source_commit':source_commit or subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
         'placement':placement,'placement_config':config,
         'fixture_sha256':hashlib.sha256(Path(fixture).read_bytes()).hexdigest()}
    S=None
    def save(base):
        if placement=='batch':
            peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024)
            if peak>config['rss_cap_bytes']:raise MemoryError('UNKNOWN_RSS_CAP')
        if S is not None and 'positive_first_exit' not in rec and base.get('catalog',{}).get('census',{}).get('first_zone_exit'):
            rec['positive_first_exit']=validate_first_exit(S,base['catalog']['census'])
        rec['result']=base;path.write_text(json.dumps(snapshot(rec),indent=2,sort_keys=True)+'\n')
    def expired(*args):raise TimeoutError('UNKNOWN_PROCESS_CPU_OR_WALL_CAP')
    signal.signal(signal.SIGXCPU,expired);signal.signal(signal.SIGALRM,expired)
    resource.setrlimit(resource.RLIMIT_CPU,(config['process_soft_cpu'],config['process_hard_cpu']))
    signal.alarm(config['wall_seconds'])
    try:
        model=hosts.load_case3_host(fixture)
        S=shift4_zs.system(model)
        rec['native_W_plan_zone_projection']=native_W_true_zone_projection(S,model)
        rec['census_protocol']=('BATCH_50K_10CPU_2000WORDS' if placement=='batch' else
            'AUTHORIZED_EXTENSION_500K_5CPU_5000WORDS' if extended_census else 'INITIAL_50K_1.5CPU_2000WORDS')
        base=complete_old_rows.audit_model(model,caps=config['audit_caps'],checkpoint=save)
        rec['same_key']=observe_catalog(model,base);rec['status']=base['status']
    except (TimeoutError,ValueError,KeyError,TypeError,AssertionError,IndexError,MemoryError) as e:
        rec.update(status='UNKNOWN',error=type(e).__name__+': '+str(e))
    finally:
        signal.alarm(0);rec['source_after']=fingerprint()
        rec['source_stable']=BOOT==rec['source_before']==rec['source_after']
        if not rec['source_stable']:rec['status']='INVALIDATED_SOURCE_CHANGE'
        path.write_text(json.dumps(snapshot(rec),indent=2,sort_keys=True)+'\n')
    return rec


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',required=True);p.add_argument('--out',required=True)
    p.add_argument('--extended-census',action='store_true')
    p.add_argument('--placement',choices=('local','batch'),default='local')
    p.add_argument('--source-commit')
    a=p.parse_args();audit_fixture(a.fixture,a.out,extended_census=a.extended_census,
                                 placement=a.placement,source_commit=a.source_commit)
