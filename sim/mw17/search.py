"""Bounded (1+lambda) mutation adapter; evaluator and budgets are explicit.

This maintains the legacy hill-climb shape without importing plan engines or
running a population by default. Evaluation must use the accepted shared family.
Scores guide sampling and never certify FOUND or universal absence.
"""
import copy
import random
import time
from pathlib import Path
import sys

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'

from . import harness, mutate
from .provenance import recorded


CASE3_GATES=('MODEL_AND_SEED','ORIGINALS_POSITIVE_SIMPLE_SEED_CLEAR_FIRST_H',
             'ORIGINALS_IN_ZONE','SELECTED_ELL','REP_AND_FIRST_COMPLETE',
             'SELECTED_REFERENCES_IN_ZONE','ACTUAL_MAXIMAL_REPLAY',
             'STRICT_CASE3_ALL_LOCAL_PREMISES','GEOMETRIC_ORIGINAL_ORDER')


def _case3_local_verdicts(side,package,current_shadow,old_cutoff):
    """Owner-observation counts; type/exhaustion is not geometric C9 evidence."""
    witness=side['original_witness']
    late=witness['older_successor_index']>old_cutoff or not current_shadow or not witness['old_F_carries_full_prefix_through_witness']
    relation=side['retained'].get('epsilon_priority_side')
    c9=(True if relation=='NON_PRIORITY' else False if relation=='PRIORITY' else None) if side['retained']['status']=='GEOMETRIC_TURN' else None
    package_holds=False if package['agreement_exists'] is False else package.get('all_Q_fields')
    return 'LATE' if late else 'EARLY',c9,package_holds


def case3_seeds(root):
    """Existing literal domains only; no invented physical H or geometry repair."""
    import json
    from . import hosts
    files={'D2':'double_hook_25_321.json','338':'hiding_338.json','340':'zero_seam_340.json',
           '346-old':'late_witness_346.json','H1-short':'h1_short_seed_block.json'}
    out={}
    for key,file in files.items():
        c=json.loads((Path(root)/'sim/fixtures/hosts'/file).read_text())
        if c.get('local_box') is not None:
            d={'name':c['id'],'types':c['table_NESW'],'seed':{f'{x},{y}':t for x,y,t in c['seed']},
               'rank':c.get('rank') or {t:n for n,t in enumerate(c['table_NESW'])},
               'h':c['h'],'ell2':c['ell2'],'m':c.get('m') or 2,
               'zone':{'kind':'box','box':c['local_box']}}
        else:d=hosts._description(c)
        words=c.get('displayed_first_h_words',{'native':c['native_word']})
        labels=('old',) if key=='346-old' else ('old','current') if 'old' in words else tuple(words)
        out[key]={'description':d,'words':{label:words[label] for label in labels},
                  'source_fixture':'sim/fixtures/hosts/'+file,'domain_scope':'EXPLICIT_FINITE_D_NOT_COMPLETE_H'}
    c=hosts.vertical_column();out['H0']={'description':hosts._description(c),'words':{'native':c['native_word']},
                                      'source_fixture':'maintained hosts.vertical_column','domain_scope':'EXPLICIT_FINITE_D_NOT_COMPLETE_H'}
    return out


def case3_candidates(root,preset,*,seed=20261024):
    """1 baseline; 3 independent D2 mutations; or 5-family round-robin 15 slots.

    Each proposal is one existing merge_labels/port operation on its immutable
    source parent. Failed/duplicate proposals remain slots, never silently padded.
    """
    from . import harness
    sources=case3_seeds(root);rng=random.Random(seed);seen=set();rows=[]
    families=['D2'] if preset in (1,2) else ['338','340','346-old','H0','H1-short']
    rounds=[0] if preset==1 else [1,2,3] if preset==2 else [0,1,2]
    for round_ in rounds:
        for family in families:
            source=sources[family];d=copy.deepcopy(source['description']);action='baseline';failure=None
            if round_:
                op=mutate.op_merge_labels if round_%2 else mutate.op_port
                proposal=op(d,rng)
                if proposal is None:failure='PROPOSAL_RETURNED_NONE'
                else:d,action=proposal
            key=harness.canonical_hash(d)
            if key in seen and failure is None:failure='DUPLICATE_PROPOSAL'
            seen.add(key)
            rows.append(dict(source,description=d,slot=len(rows),family=family,round=round_,mutation=action,
                             rng_seed=seed,input_hash=key,proposal_failure=failure))
    return rows


def evaluate_case3(candidate,*,seconds=540):
    """All local RELAXED premises; omitted global premises are never asserted.

    The worker is externally bounded too: a cap anywhere, including auxiliary
    producer evaluation, remains UNKNOWN rather than a rejection proof.
    """
    import hashlib,json,resource,sys
    from . import hosts,engine,observe,history,ord2
    from ..core import seed_audit
    from ..results import digest
    started=time.process_time();deadline=started+seconds
    raw={'status':'REJECTED','first_failure':None,'gates':[], 'candidate_slot':candidate['slot'],
         'input_hash':candidate['input_hash'],'scope':'VALID_RELAXED_LOCAL_FINITE_D',
         'dropped_global_premises':{'complete_actual_H':'UNSUPPLIED','global_confinement':'NOT_ASSUMED',
                                  'frozen_frame':'RECORDED_NOT_REQUIRED'},
         'stages':[],'strict_case3_observations':[],'valid_replay_stages':0}
    def gate(name,holds,detail=None):
        raw['gates'].append({'gate':name,'holds':holds,'detail':detail})
        if not holds and raw['first_failure'] is None:raw['first_failure']=name
        if time.process_time()>deadline:raise TimeoutError('candidate CPU budget')
        return holds
    if candidate.get('proposal_failure'):
        raw['first_failure']=candidate['proposal_failure'];return raw
    try:
        d=candidate['description'];model=harness.full_row_identity(d)
        if not gate(CASE3_GATES[0],model['injective'] and harness.valid_seed(d),model):return raw
        S=harness.from_json(d)
        from ..core import semantic_hash
        raw['physical_system_sha256']=semantic_hash(S.physical_system)
        raw['frame_checks']=observe.frame_checks(d)
        paths=[hosts._word(w) for w in candidate['words'].values()]
        raw['finite_domain']={'H_scope':'ENUMERATED_ONLY','size':len(paths),'ordered_input_sha256':digest(paths),
                              'complete_actual_H':False,'complete_H_Z':False}
        valid=[observe._first_h_membership(S,P) for P in paths]
        if not gate(CASE3_GATES[1],bool(paths) and all(v['status']=='MATCH' for v in valid),valid):return raw
        if not gate(CASE3_GATES[2],all(S.inbox(p) for P in paths for p,t in P)):return raw
        if not gate(CASE3_GATES[3],all(engine.ell_glue(P,S.ell2) is not None for P in paths)):return raw
        H=[{'path':P} for P in paths];items=engine.order_H(S,H)
        pairs=[engine.rep_pairs(S,P,S.m)[0] for n,P,g in items]
        ctx={'S':S,'m':S.m,'H':H,'Hpaths':paths,'items':items,'pairs':pairs,'cache':{}}
        selected=[None]*len(items);bounds=[60]*len(items);admitted=[];raw['selection']=[]
        for pos,(original,P,g) in enumerate(items):
            pi,c,summary=hosts.select_first_complete(S,paths,P,g,pairs[pos],deadline=deadline)
            summary.update(item_pos=pos,original_id=original);raw['selection'].append(summary)
            if summary['status'].startswith('UNKNOWN'):
                raw.update(status='UNKNOWN',first_failure='REP_AND_FIRST_COMPLETE_UNKNOWN');return raw
            if pi is not None:
                selected[pos]=pi;bounds[pos]=summary['selected_bound'];ctx['cache'][pos,pi]=c;admitted.append(pos)
        if not gate(CASE3_GATES[4],bool(admitted),{'admitted':admitted,'excluded':len(items)-len(admitted)}):return raw
        refs=[]
        for pos in admitted:
            c=ctx['cache'][pos,selected[pos]]
            refs.append({'item_pos':pos,'good':ord2.good(c),'sources_in_zone':all(S.inbox(p) for key in ('A','Q','W','E','A_R','A_S')
                         for p,t in c.get(key,[]))})
        if not gate(CASE3_GATES[5],all(r['good'] and r['sources_in_zone'] for r in refs),refs):return raw
        coverage={'H':{'status':'MATCH','complete':False,'source_identity':digest(paths),'scope':'FINITE_D'}}
        result=observe.observe_history(ctx,selected,schedule_positions=admitted,selected_call_bounds=bounds,
            catalog_pair_cap=1000000,pair_comparison_cap=2000000,coverage=coverage,
            hybrid_scope={'H_scope':'ENUMERATED_ONLY','INV_scope':'H_dom_ONLY','EC_scope':'H_dom_ONLY'},internal_computation=True)
        raw['history_stop_reason']=result.get('stop_reason')
        legal=all(s.get('action')=='SKIP' or s.get('action')=='REPLAY' and s.get('legal_prefix') for s in result['stages'])
        if not gate(CASE3_GATES[6],legal,{'stop_reason':result.get('stop_reason')}):
            raw['status']='UNKNOWN';return raw
        raw['valid_replay_stages']=sum(s['action']=='REPLAY' for s in result['stages'])
        raw['replay_count_scope']='all legal REPLAY stages, including blocking and unresolved; not all P-compatible Case3 stages'
        raw['blocking_REPLAY_stages']=sum(s['action']=='REPLAY' and s.get('current_compatible_after') is False for s in result['stages'])
        raw['compatible_unresolved_REPLAY_stages']=sum(s['action']=='REPLAY' and s.get('current_compatible_after') is True for s in result['stages'])
        raw['executed_stages']=len(result['stages']);raw['observations_total']=len(result['case3_observations'])
        records=result['retained_records'];by_stage={s['stage']:s for s in result['stages']}
        for observation in result['case3_observations']:
            st=observation['stage'];scan=by_stage[st];pos=observation['item_pos'];old=observation['older_item_pos']
            row={'stage':st,'current_item':pos,'older_item':old,'first_failure':None,'valid':False}
            flags={k:v for k,v in observation['premises'].items() if k!='complete_H'}
            row['all_local_observer_premises']=flags
            failed=next((k for k,v in flags.items() if v is not True),None)
            if failed:row['first_failure']='STRICT_CASE3_PREMISE:'+failed;raw['strict_case3_observations'].append(row);continue
            O,P=items[old][1],items[pos][1];oc=ctx['cache'][old,selected[old]];cc=ctx['cache'][pos,selected[pos]]
            rec=next(r for r in records if r['stage']<st and r['item_pos']==old)
            stage={'P':P,'O':O,'old_F':hosts._word(rec['F']),'current_F':hosts._word(scan['retained_word']),
                   'old_E':oc['E'],'current_E':cc['E'],'p':observation['literal_G_b']['p'],
                   'f':observation['literal_G_b']['f'],'cutoff':oc['k'],'alpha':dict(hosts._word(scan['alpha_before']))}
            side=observe.side_relation(S,stage,internal_computation=True)
            if side['original']['status']!='GEOMETRIC_TURN' or side['original']['right_priority_old_vs_current']!=-1:
                row['first_failure']='GEOMETRIC_ORIGINAL_STRICT_ORDER';raw['strict_case3_observations'].append(row);continue
            package=observe.intersection_package(S,stage,internal_computation=True)
            witness=side['original_witness']['current_successor_index']
            old_witness=side['original_witness']['older_successor_index']
            ownF=stage['current_F'];departure=next((n for n in range(min(len(P),len(ownF)))
                if P[n][0]!=ownF[n][0] or not observe._type_equal(S,P[n][1],ownF[n][1])),None)
            current_shadow=witness<len(ownF) and all(ownF[n][0]==P[n][0] and observe._type_equal(S,ownF[n][1],P[n][1]) for n in range(witness+1))
            old_shadow=side['original_witness']['old_F_carries_full_prefix_through_witness']
            witness_class,c9,package_holds=_case3_local_verdicts(side,package,current_shadow,oc['k'])
            row.update(valid=True,witness_class=witness_class,old_cutoff=oc['k'],
                original_witness=side['original_witness'],current_F_departure=departure,C9_local=c9,
                witness_shadow={'older_prefix_copied':old_shadow,'current_prefix_copied':current_shadow,
                                'boundary_convention':'witness receiver at first departure is LATE/nonshadowed, never EARLY'},
                package_holds=package_holds,side_relation=side,intersection_package=package,
                literal_G_b=observation['literal_G_b'],stage_fixture=dict(stage,alpha=observe._tiles(stage['alpha'])),
                call_bindings={'current':observation['current_call'],'older':observation['older_call']})
            raw['strict_case3_observations'].append(row)
        # A unique executed stage may have several older owner observations.
        for st in sorted({r['stage'] for r in raw['strict_case3_observations'] if r['valid']}):
            rows=[r for r in raw['strict_case3_observations'] if r['stage']==st and r['valid']]
            c9s=[r['C9_local'] for r in rows];pk=[r['package_holds'] for r in rows]
            raw['stages'].append({'stage':st,'valid_owner_observations':len(rows),
                'witness_class':'LATE' if any(r['witness_class']=='LATE' for r in rows) else 'EARLY',
                'C9_local':False if False in c9s else True if all(v is True for v in c9s) else None,
                'package_holds':True if True in pk else False if all(v is False for v in pk) else None})
        raw['status']='MEASURED';raw['first_failure']=None if raw['stages'] else next((r['first_failure'] for r in raw['strict_case3_observations'] if r['first_failure']), 'NO_STRICT_CASE3_OBSERVATION')
        raw['cpu_seconds']=time.process_time()-started
        return raw
    except (TimeoutError,MemoryError,RecursionError) as error:
        raw.update(status='UNKNOWN',first_failure='RESOURCE_CAP',error=type(error).__name__+': '+str(error));return raw
    except (ValueError,KeyError,TypeError,AssertionError,IndexError,RuntimeError) as error:
        raw.update(status='UNKNOWN',first_failure=raw['first_failure'] or 'MODEL_OR_OBSERVER_ERROR',error=type(error).__name__+': '+str(error));return raw


def fitness(report):
    """Prefer actual activation/transfer evidence; auxiliary stops are last."""
    return (report.get('admitted_case3_count', 0), report.get('gb_fail_count', 0),
            int(report.get('both_orders_fail') is True),
            -report.get('p_relevant_blocker_count', 0),
            report.get('auxiliary_stop_count', 0), -report.get('K_final', 0))


@recorded
def run(initial, evaluate, *, iterations, offspring=1, seed=0, seconds=1,
        stop_file=None, fixture_test=None):
    """Finite proposal budget; caller evaluator must obey the supplied remaining time.

    Wall checks occur between evaluations. This does not interrupt an unbounded
    evaluator, so production callers must use an admitted bounded evaluator.
    """
    if iterations < 0 or offspring < 1 or seconds <= 0:
        raise ValueError('finite nonnegative iterations, positive offspring/time required')
    rng, start = random.Random(seed), time.monotonic()
    parent, seen, evaluations = copy.deepcopy(initial), set(), []
    best = None
    stopped = 'ITERATION_CAP'
    def stop():
        if stop_file and Path(stop_file).exists():
            return 'STOP_FILE'
        if time.monotonic()-start >= seconds:
            return 'WALL_CAP'
        return None
    for iteration in range(iterations+1):
        why = stop()
        if why:
            stopped=why
            break
        candidates = [(parent, 'initial')] if iteration == 0 else [
            candidate for _ in range(offspring)
            if (candidate := mutate.mutate(parent, rng)) is not None]
        for child, action in candidates:
            why=stop()
            if why:
                stopped=why
                break
            key=harness.canonical_hash(child)
            if key in seen:
                continue
            seen.add(key)
            report=evaluate(child, remaining_seconds=max(0,seconds-(time.monotonic()-start)))
            evaluations.append({'input_hash':key,'iteration':iteration,'mutation':action,'result':report})
            score=fitness(report.get('computation',report))
            if best is None or score >= best:
                parent,best=child,score
        if why:
            break
    return {'policy':'bounded (1+lambda) mutation sampling',
                          'rng_seed':seed, 'iterations_budget':iterations,
                          'offspring':offspring, 'seconds_budget':seconds,
                          'stop_reason':stopped, 'evaluations':evaluations,
                          'best_description':parent, 'best_fitness':best,
                          'status':'BOUNDED_SAMPLE', 'exhaustive_system_class':False,
                          'target_verdict':'UNSUPPLIED'}


def case3_main(argv=None):
    """One bounded preset invocation; no search occurs on import/unit discovery."""
    import argparse,json,math,os,resource,subprocess
    from ..results import snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case3-preset',type=int,choices=(1,2,3));parser.add_argument('--out',required=True)
    parser.add_argument('--case3-worker');parser.add_argument('--seconds',type=float,default=540)
    args=parser.parse_args(argv);target=Path(args.out)
    if args.case3_worker:
        resource.setrlimit(resource.RLIMIT_CPU,(max(1,math.ceil(args.seconds)),max(2,math.ceil(args.seconds)+1)))
        candidate=json.loads(Path(args.case3_worker).read_text())
        result=evaluate_case3(candidate,seconds=args.seconds)
        target.write_text(json.dumps(snapshot(result),sort_keys=True)+'\n');return
    if args.case3_preset is None:parser.error('--case3-preset required')
    if not 0<args.seconds<=540:parser.error('preset budget must be positive and <=540 seconds')
    if target.exists():raise ValueError('refusing existing output directory')
    target.mkdir(parents=True);root=Path(__file__).resolve().parents[2]
    candidates=case3_candidates(root,args.case3_preset);started=time.monotonic();rows=[]
    receipt={'schema':'bounded-case3-local-search-v1','preset':args.case3_preset,'rng_seed':20261024,
        'planned_slots':len(candidates),'seconds':args.seconds,'candidate_results':rows,
        'scope':'RELAXED_FINITE_D; no complete H/global confinement/frozen-frame admission',
        'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'gates':CASE3_GATES,'aggregate_memory_cap_MiB':4096}
    import hashlib
    receipt['source_sha256']={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted((root/'sim').rglob('*.py')) if '__pycache__' not in p.parts}
    def totals():
        histogram={}
        for row in rows:
            failure=row['result'].get('first_failure')
            if failure:histogram[failure]=histogram.get(failure,0)+1
        observations=[o for row in rows for o in row['result'].get('strict_case3_observations',[]) if o.get('valid')]
        stages=[s for row in rows for s in row['result'].get('stages',[])]
        receipt['counts']={'proposed_slots':len(candidates),'evaluated_systems':sum(r['evaluated'] for r in rows),
            'proposal_rejections':sum(not r['evaluated'] and not r['result'].get('first_failure','').startswith('NOT_STARTED') for r in rows),
            'not_started':sum(r['result'].get('first_failure','').startswith('NOT_STARTED') for r in rows),
            'valid_replay_stages':sum(r['result'].get('valid_replay_stages',0) for r in rows),
            'candidate_systems_with_valid_Case3_stage':sum(bool(r['result'].get('stages')) for r in rows),
            'distinct_measured_physical_systems':len({r['result']['physical_system_sha256'] for r in rows if r['result'].get('physical_system_sha256')}),
            'strict_Case3_owner_observations':len(observations),'unique_strict_Case3_stages':len(stages),
            'early_unique_stages':sum(s['witness_class']=='EARLY' for s in stages),
            'late_unique_stages':sum(s['witness_class']=='LATE' for s in stages),
            'C9_owner_counts':{name:sum(o['C9_local'] is v for o in observations) for name,v in [('true',True),('false',False),('unknown',None)]},
            'package_owner_counts':{name:sum(o['package_holds'] is v for o in observations) for name,v in [('true',True),('false',False),('unknown',None)]},
            'first_rejection_histogram':histogram}
        (target/'receipt.json').write_text(json.dumps(snapshot(receipt),sort_keys=True,indent=2)+'\n')
    for candidate in candidates:
        remaining=args.seconds-(time.monotonic()-started)
        if remaining<=1:
            rows.append({'slot':candidate['slot'],'evaluated':False,'result':{'status':'UNKNOWN','first_failure':'NOT_STARTED_AGGREGATE_BUDGET'}});totals();continue
        if candidate.get('proposal_failure'):
            rows.append({'slot':candidate['slot'],'evaluated':False,'mutation':candidate['mutation'],
                'result':{'status':'REJECTED','first_failure':candidate['proposal_failure']}});totals();continue
        budget=min(remaining,540 if args.case3_preset==1 else 170 if args.case3_preset==2 else 60)
        stem=target/('candidate-%02d'%candidate['slot']);inputfile=Path(str(stem)+'-input.json');output=Path(str(stem)+'-result.json')
        inputfile.write_text(json.dumps(candidate,sort_keys=True)+'\n')
        command=[sys.executable,'-I','-B',str(Path(__file__).resolve()),'--case3-worker',str(inputfile),
                 '--out',str(output),'--seconds',str(budget)]
        with Path(str(stem)+'.stdout').open('w') as stdout,Path(str(stem)+'.stderr').open('w') as stderr:
            child=subprocess.Popen(command,stdout=stdout,stderr=stderr,cwd=root);why=None;peak=0
            while child.poll() is None:
                if time.monotonic()-started>=args.seconds:why='AGGREGATE_WALL_CAP'
                try:
                    text=subprocess.check_output(['ps','-o','rss=','-p',str(os.getpid())+','+str(child.pid)],text=True)
                    current=sum(int(s) for s in text.split());peak=max(peak,current)
                    if current>4096*1024:why='AGGREGATE_RSS_CAP'
                except (subprocess.CalledProcessError,ValueError):why='RSS_OBSERVATION_UNKNOWN'
                if time.monotonic()-started>=args.seconds-remaining+budget:why=why or 'CANDIDATE_WALL_CAP'
                if why:child.terminate();break
                time.sleep(.5)
            try:exitcode=child.wait(timeout=2)
            except subprocess.TimeoutExpired:child.kill();exitcode=child.wait()
        if output.exists() and why is None:
            result=json.loads(output.read_text())
        else:result={'status':'UNKNOWN','first_failure':why or 'WORKER_FAILED','exitcode':exitcode}
        rows.append({'slot':candidate['slot'],'family':candidate['family'],'mutation':candidate['mutation'],
            'evaluated':True,'input_hash':candidate['input_hash'],'result':result,'peak_aggregate_RSS_KiB':peak})
        for st in result.get('stages',[]):
            if st['witness_class']=='LATE':
                fixture={'candidate':candidate,'selection':result['selection'],
                         'observations':[r for r in result['strict_case3_observations'] if r['valid'] and r['stage']==st['stage']]}
                (target/('late-slot%02d-stage%d.json'%(candidate['slot'],st['stage']))).write_text(json.dumps(snapshot(fixture),sort_keys=True)+'\n')
        totals()
    receipt['elapsed_wall_seconds']=time.monotonic()-started;totals()


if __name__=='__main__':case3_main()
