"""Complete-box fixed-call chronology and complete-old target-row observations.

Every original receives its FIRST(j,i) raw call against the identical complete
catalog before either chronology runs. Missing/escape/bad records are never
skipped to manufacture a requested stage. Requested early-cutoff flags are
reported as targets, not independently claimed terminal obstructions.
"""
import argparse,collections,copy,hashlib,json,signal,subprocess,sys,time
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    return {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(Path(__file__).resolve().parents[1].rglob('*.py'))}
BOOT=source_manifest()
from . import actual_history as ah,carrier_matrix,c3_ledger,engine,endpoint_branch,hosts,observe,ord2,shift4_zs,harness
from ..core import replay_literal,seed_audit
from ..results import snapshot,digest

DEFAULT_CAPS={'nodes':200000,'census_seconds':10,'words':2000,'call_seconds':30,'phase_seconds':45,
              'ledger_search_seconds':2,'ledger_search_nodes':30000}


def _phase(fn,seconds):
    def expired(*args):raise TimeoutError('UNKNOWN_PHASE_CPU_CAP')
    previous=signal.signal(signal.SIGPROF,expired);signal.setitimer(signal.ITIMER_PROF,seconds)
    try:return fn()
    finally:signal.setitimer(signal.ITIMER_PROF,0);signal.signal(signal.SIGPROF,previous)


def carrier_minimum(S,P,E,u,alpha,prior,current_rank):
    """Bind the named original O to its reached maintained history ID, if any."""
    named=next((r['id'] for r in prior if 'O' in r.get('named_words',[])),None)
    result=carrier_matrix.carrier_query(S,P,E,u,alpha,prior,current_rank=current_rank,named_old=named)
    result['named_old_mapping']={'status':'MATCH' if named is not None else 'UNSUPPLIED_O_NOT_REACHED',
                                 'history_id':named}
    if named is None:result['selected_differs_named_old']=None
    return result


def target_rows(S,P,current,replay,alpha_before,prior,current_rank):
    """All installed full-tile carriers; complete old rows, never birth alone."""
    E=current['E'];F=replay['retained_word'];u=len(F)
    query=carrier_minimum(S,P,E,u,alpha_before,prior,current_rank)
    rows=[]
    for old in prior:
        c=old['certificate'];A=old['replay']['retained_word']
        if not A or not ord2.good(c):continue
        complete=ah.physical_key(S,A)==ah.physical_key(S,old['E'])
        if not complete:
            rows.append({'old_history_id':old['id'],'old_complete':False,'old_leaf':c['leaf'],
                         'geometry_scope':'NOT_APPLICABLE_PROPER_CARRIER; membership/case remain in carrier_minimum',
                         'early_stop_target':conjunction({'complete_old_replay':False}),
                         'endpoint_P8a_target':conjunction({'complete_old_replay':False})})
            continue
        endpoint=endpoint_branch.endpoint_objects(S,P,old['word'],A,c)
        fork=observe.aligned_geometric_fork(S,P,A)
        endpoint_e=endpoint.get('u') if endpoint.get('status')=='ENDPOINT' else None
        oldJ=None if endpoint_e is None else endpoint['p']+c['k']-endpoint['f']
        rawj=None if endpoint_e is None else endpoint['p']+c['j']-endpoint['f']
        q=fork.get('delta');k=current['k']
        row={'old_history_id':old['id'],'old_original_rank':old['original_rank'],'old_complete':complete,
             'old_leaf':c['leaf'],'current_leaf':current['leaf'],'current_i':current['i'],
             'current_j':current['j'],'current_k':k,'u':u,'endpoint':endpoint,'fork':fork,
             'aligned_old_actual_cutoff':oldJ,'aligned_old_raw_j':rawj,
             'P_compatible_before':observe._compatible(S,alpha_before,P),
             'P_compatible_after':observe._compatible(S,replay['assembly'],P),
             'is_least_stop_carrier':query.get('selected_history_id')==old['id'],
             'early_cutoff_inequality':None if q is None else k<u<=q,
             'endpoint_P8a_inequality':None if endpoint_e is None else current['leaf']=='P8a' and k==current['i']<endpoint_e and current['i']<oldJ and current['j']>=endpoint_e,
             'endpoint_old_cutoff_hidden_in_P':None if c['k']+1>=len(old['E']) else bool(engine.ray_hit(old['E'][c['k']][0][0]+old['E'][c['k']+1][0][0],old['E'][c['k']][0][1],P)),
             'activation_scope':'actual reached chronology of supplied complete box catalog; frozen frame/confinement not supplied'}
        common={'strict_current_replay':u<len(E),'selected_least_installed_carrier':row['is_least_stop_carrier'],
                'complete_old_replay':complete,'geometric_Case3':carrier_matrix.geometric_case(S,P,A).get('case')=='CASE3',
                'P_compatible_before':row['P_compatible_before'],'P_compatible_after':row['P_compatible_after'],
                'good_current_record':ord2.good(current),'good_old_record':ord2.good(c),
                'P_native':hosts.native_validation(S,P)['status']=='MATCH',
                'P_first_h':observe._first_h_membership(S,P)['status']=='MATCH'}
        early=dict(common,SIDE_FP=fork.get('SIDE_FP'),early_cutoff_inequality=row['early_cutoff_inequality'])
        endpoint_checks=dict(common,endpoint=endpoint.get('status')=='ENDPOINT',
                 old_cutoff_hider=row['endpoint_old_cutoff_hidden_in_P'],
                 endpoint_P8a_inequality=row['endpoint_P8a_inequality'])
        row['early_stop_target']=conjunction(early)
        row['endpoint_P8a_target']=conjunction(endpoint_checks)
        row['target_applicability']={'early_stop_target':q is not None,'endpoint_P8a_target':endpoint_e is not None}
        rows.append(row)
    return {'carrier_minimum':query,'rows':rows}


def conjunction(fields):
    """No requested row is active unless every explicit local gate is True."""
    return {'active':all(v is True for v in fields.values()),'fields':fields,
            'missing':[k for k,v in fields.items() if v is not True],
            'unsupplied':[k for k,v in fields.items() if v is None]}


def chronology(S,catalog,*,skip,model):
    # Scheduler/seed invariants belong to the maintained actual-history API.
    out=ah.replay_fixed_catalog(model,catalog,skip=skip)
    calls={r['catalog_index']:r for r in catalog['fixed_calls']}
    alpha=dict(S.seed);prior=[]
    for row in out['steps']:
        if row['action']!='REPLAY':continue
        P=hosts._word(row['word']);cert=ah.replay_certificate(calls[row['catalog_index']]['certificate'])
        replay=replay_literal(S.physical_system,cert['E'],initial=alpha)
        if ah.physical_key(S,replay['retained_word'])!=ah.physical_key(S,hosts._word(row['retained_word'])):
            raise ValueError('maintained chronology replay binding mismatch')
        row['targets']=target_rows(S,P,cert,replay,alpha,prior,row['rank'])
        prior.append({'literal_index':len(prior),'id':row['history_id'],'original_rank':row['rank'],'word':P,
                      'E':cert['E'],'certificate':cert,'leaf':cert['leaf'],'replay':replay,
                      'named_words':list(row.get('named_words',[]))})
        alpha=replay['assembly']
    return out


def audit_model(model,caps=None,checkpoint=lambda out:None):
    caps=dict(DEFAULT_CAPS,**(caps or {}));S=shift4_zs.system(model)
    out={'id':model['id'],'model':model,'model_sha256':digest(model),'caps':caps,'status':'UNKNOWN_IN_PROGRESS',
         'scope':'explicit local box; complete physical H/frozen frame/confinement not claimed',
         'seed_audit':seed_audit(S.physical_system),'seed_max_y':max(p[1] for p in S.seed),
         'seed_all_in_zone':all(S.inbox(p) for p in S.seed),'native':{n:{'native':hosts.native_validation(S,hosts._word(w)),
          'first_h':observe._first_h_membership(S,hosts._word(w))} for n,w in model['paths'].items()}}
    desc={'name':model['id'],'types':model['table_NESW'],'rank':model['rank'],
          'seed':{str(x)+','+str(y):t for x,y,t in model['seed']},
          'm':model['m'],'h':model['h'],'ell2':model['ell2'],'zone':model['zone']}
    out['frame_checks']=observe.frame_checks(desc)
    out['expected_frame_values']=harness.plan_values(out['frame_checks']['K_final'],S.m)
    cross={(0,0),(1,0),(-1,0),(0,1),(0,-1)}
    out['first_seed_cross_violation']=next((p for p in S.seed if (p[0]//S.m,p[1]//S.m) not in cross),None)
    out['first_seed_at_or_above_h']=next((p for p in S.seed if p[1]>=S.h),None)
    checkpoint(out)
    native_good=all(v['native']['status']=='MATCH' and v['first_h']['status']=='MATCH' for v in out['native'].values())
    out['first_chronological_failure']=None if native_good else 'DECLARED_NATIVE_WORD'
    try:
        if native_good:
            census=ah.local_first_height(S,node_cap=caps['nodes'],seconds=caps['census_seconds'],max_words=caps['words'])
            order,items=ah.ordered_catalog(S,census);catalog={'census':census,'order':order,'fixed_calls':[]};out['catalog']=catalog;checkpoint(out)
            if order['status']=='COMPLETE_LOCAL_ORDER':
                D=tuple(r['path'] for r in census['words']);start=time.process_time()
                for index,P,g in items:
                    if time.process_time()-start>=caps['call_seconds']:raise TimeoutError('UNKNOWN_FIXED_CALL_CPU_CAP')
                    call=_phase(lambda:ah.one_fixed_call(S,D,index,P),min(caps['phase_seconds'],max(.001,caps['call_seconds']-(time.process_time()-start))))
                    catalog['fixed_calls'].append(call);checkpoint(out)
                    if call['certificate'] is not None and hosts.classify_call(call['certificate'])=='CAPPED_UNKNOWN':raise TimeoutError('UNKNOWN_FIXED_CALL_PERIOD_CAP')
                out['all_calls_frozen_before_replay']=True
                out['fixed_call_counts']=dict(collections.Counter('NO_REP' if r['certificate'] is None else hosts.classify_call(r['certificate']) for r in catalog['fixed_calls']))
                out['chronologies']={};checkpoint(out)
                for skip in (True,False):
                    name='ledger_SKIP' if skip else 'source_every_E'
                    out['chronologies'][name]=_phase(lambda:chronology(S,catalog,skip=skip,model=model),caps['phase_seconds']);checkpoint(out)
                out['first_chronological_failure']={k:v['status'] for k,v in out['chronologies'].items()}
            else:out['first_chronological_failure']=order['status']
    except (TimeoutError,ValueError,AssertionError,KeyError) as e:
        out['catalog_or_chronology_error']={'status':'UNKNOWN','error':type(e).__name__+': '+str(e)}
    checkpoint(out)
    finish_ledger(model,out,caps);checkpoint(out);return out


def finish_ledger(model,out,caps):
    lc={'search_nodes':caps['ledger_search_nodes'],'search_seconds':caps['ledger_search_seconds'],
        'closure_seconds':caps['ledger_search_seconds'],'closure_words':100,'closure_rounds':4,
        'catalog_nodes':caps['nodes'],'catalog_seconds':caps['census_seconds'],'catalog_words':caps['words']}
    try:out['ledger']=_phase(lambda:c3_ledger.evaluate(model,caps=lc,extended=True),caps['phase_seconds'])
    except (TimeoutError,ValueError,AssertionError,KeyError,IndexError,TypeError) as e:out['ledger']={'status':'UNKNOWN','error':type(e).__name__+': '+str(e)}
    out['raw_requested_target_flags_are_not_independent_killers']=['R_prefork']
    killing_names={n for n,g,_ in c3_ledger.FIELDS if g in c3_ledger.KILL_GROUPS}
    out['independent_ledger_fires']=[n for n,v in out['ledger'].get('fields',{}).items() if n in killing_names and v.get('fires') is True and n!='R_prefork']
    out['local_ledger_unknown_fields']=[n for n in c3_ledger.summarize(out['ledger'].get('fields',{}))['unknown_or_unsupplied'] if n!='R_prefork']
    out['raw_geometry_missing_fields']=[n for n,g,_ in c3_ledger.FIELDS if g=='G' and out['ledger'].get('fields',{}).get(n,{}).get('status','').startswith(('UNKNOWN','UNSUPPLIED'))]
    out['target_unsupplied_fields']=[{'policy':policy,'rank':step['rank'],'old_history_id':row['old_history_id'],'target':target,'fields':row[target]['unsupplied']}
        for policy,chron in out.get('chronologies',{}).items() for step in chron.get('steps',[])
        for row in step.get('targets',{}).get('rows',[]) for target,applicable in row.get('target_applicability',{}).items()
        if applicable and row[target]['unsupplied']]
    unknown=out.get('catalog_or_chronology_error') or out['ledger'].get('status')=='UNKNOWN' or not out.get('all_calls_frozen_before_replay')
    unknown=unknown or bool(out['local_ledger_unknown_fields']) or bool(out['target_unsupplied_fields']) or any(r.get('status','').startswith('UNKNOWN') for r in out.get('chronologies',{}).values())
    out['all_local_fields_settled']=not bool(unknown)
    out['status']='UNKNOWN_PARTIAL' if unknown else 'MEASURED_LOCAL_FIELDS'
    return out


HISTORICAL_SOURCE='4287dcc405c950b50ab539f1da7129f67e26723a'
RESUME_SOURCE_ALLOWLIST={'sim/mw17/c3_ledger.py','sim/mw17/complete_old_rows.py','sim/tests/test_complete_old_rows.py'}


def normalized_sources(sources):
    return {('sim/'+p.split('/sim/',1)[1] if '/sim/' in p else p):h for p,h in sources.items()}


def validate_resume(model,pinned,input_sha256,*,current_sources=None,c3_source=None):
    """Fail closed on changed physics or incomplete/unbound paid prefixes."""
    if pinned.get('source_commit')!=HISTORICAL_SOURCE or pinned.get('source_stable') is not True:
        raise ValueError('unaccepted historical source/stability')
    oldmaps=[pinned.get(k) for k in ('source_before_import','source_before','source_after')]
    if not oldmaps[0] or not oldmaps[0]==oldmaps[1]==oldmaps[2]:raise ValueError('historical source manifests differ')
    old=normalized_sources(oldmaps[0]);new=normalized_sources(current_sources if current_sources is not None else source_manifest())
    if {k:v for k,v in old.items() if k not in RESUME_SOURCE_ALLOWLIST}!={k:v for k,v in new.items() if k not in RESUME_SOURCE_ALLOWLIST}:
        raise ValueError('changed physics dependency')
    # Only the two reviewed shared-ledger adapter fixes are permitted.
    code=Path(c3_ledger.__file__).read_bytes() if c3_source is None else c3_source
    fixed=b'caps = {**CAPS, **EXTENDED_CAPS, **(caps or {})}'
    legacy=b'caps = dict(CAPS, **EXTENDED_CAPS, **(caps or {}))'
    fixed_E=b"out[lab] = cert if cert is None or 'E' not in cert else dict(cert, E=_w(cert['E']))"
    legacy_E=b"out[lab] = None if cert is None else dict(cert, E=_w(cert['E']))"
    if code.count(fixed)!=1 or code.count(fixed_E)!=1 or hashlib.sha256(code.replace(fixed,legacy,1).replace(fixed_E,legacy_E,1)).hexdigest()!=old.get('sim/mw17/c3_ledger.py'):
        raise ValueError('shared ledger changed beyond two reviewed adapter fixes')
    out=pinned['result']
    if pinned.get('input_sha256')!=input_sha256 or out.get('model_sha256')!=digest(model):raise ValueError('model/input binding mismatch')
    c=out.get('catalog',{});census=c.get('census',{});order=c.get('order',{});calls=c.get('fixed_calls',[]);n=len(census.get('words',[]))
    if census.get('status')!='COMPLETE_LOCAL_H' or order.get('status')!='COMPLETE_LOCAL_ORDER' or not out.get('all_calls_frozen_before_replay'):
        raise ValueError('incomplete paid catalog/order/calls')
    if sorted(order.get('indices',[]))!=list(range(n)) or [r['catalog_index'] for r in calls]!=order['indices']:
        raise ValueError('paid call coverage/order mismatch')
    if out.get('caps')!=DEFAULT_CAPS:raise ValueError('changed historical caps')
    if set(out.get('chronologies',{}))!={'ledger_SKIP','source_every_E'}:raise ValueError('missing paid chronologies')
    return {'status':'MATCH_PAID_PREFIX','historical_source_commit':HISTORICAL_SOURCE,
            'catalog_words':n,'settled_fixed_calls':len(calls),'physics_sources_equal':True,
            'shared_ledger_difference':'exact cap-keyword merge and ESCAPE-preserving E conversion only'}


def resume_ledger(model,pinned,input_sha256,*,checkpoint=lambda out:None):
    binding=validate_resume(model,pinned,input_sha256)
    out=copy.deepcopy(pinned['result'])
    paid={k:digest(out[k]) for k in ('catalog','chronologies')}
    out['resume_binding']=binding;checkpoint(out)
    finish_ledger(model,out,out['caps'])
    if paid!={k:digest(out[k]) for k in paid}:raise ValueError('paid prefix was mutated')
    out['resume_binding']['paid_catalog_and_chronologies_unchanged']=True
    checkpoint(out);return out


class WallDeadline(BaseException):
    pass


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--host',required=True);p.add_argument('--out',required=True)
    p.add_argument('--phase-seconds',type=float,default=45);p.add_argument('--wall-seconds',type=float,default=110)
    p.add_argument('--source-commit',required=True);p.add_argument('--resume-ledger');p.add_argument('--resume-sha256');a=p.parse_args(argv);dest=Path(a.out)
    if bool(a.resume_ledger)!=bool(a.resume_sha256):p.error('resume-ledger and resume-sha256 are paired')
    if len(a.source_commit)!=40 or any(c not in '0123456789abcdef' for c in a.source_commit):p.error('source-commit must be40 lowercase hex digits')
    if dest.exists():raise SystemExit('refusing overwrite')
    model=hosts.load_case3_host(a.host);before=source_manifest();rec={'source_commit':a.source_commit,'HEAD':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip() if (Path(__file__).resolve().parents[2]/'.git').exists() else 'PACKAGED_SOURCE','source_before_import':BOOT,'source_before':before,'input_sha256':hashlib.sha256(Path(a.host).read_bytes()).hexdigest()}
    def save(result):
        rec['result']=snapshot(result);dest.write_text(json.dumps(rec,sort_keys=True,default=str)+'\n')
    def deadline(*args):raise WallDeadline('UNKNOWN_HOST_WALL_OR_TERM_LIMIT')
    signal.signal(signal.SIGALRM,deadline);signal.signal(signal.SIGTERM,deadline)
    signal.setitimer(signal.ITIMER_REAL,a.wall_seconds)
    try:
        if a.resume_ledger:
            raw=Path(a.resume_ledger).read_bytes()
            if hashlib.sha256(raw).hexdigest()!=a.resume_sha256:raise ValueError('resume receipt SHA mismatch')
            pinned=json.loads(raw);rec['historical_receipt']={'path':a.resume_ledger,'bytes':len(raw),'sha256':a.resume_sha256,'source_commit':pinned.get('source_commit')}
            resume_ledger(model,pinned,rec['input_sha256'],checkpoint=save)
        else:audit_model(model,{'phase_seconds':a.phase_seconds},save)
    except (ValueError,TypeError,KeyError) as e:
        rec.setdefault('result',{})['status']='UNKNOWN_RESUME_OR_API_ERROR';rec['error']=type(e).__name__+': '+str(e)
    except WallDeadline as e:
        rec.setdefault('result',{})['status']='UNKNOWN_HOST_WALL_OR_TERM_LIMIT';rec['error']=str(e)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        rec['source_after']=source_manifest();rec['source_stable']=BOOT==before==rec['source_after'];rec['status']='INVALIDATED_SOURCE_CHANGE' if not rec['source_stable'] else rec.get('result',{}).get('status','UNKNOWN');dest.write_text(json.dumps(rec,sort_keys=True,default=str)+'\n')
    return 0
if __name__=='__main__':raise SystemExit(main())
