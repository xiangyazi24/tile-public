"""Bounded full-system N2 population measurements, using the maintained MW17 core.

Local controls can exercise the observer but never acquire literal frame credit.
All-REP exhaustion, completion of a schedule and physical H completeness are
separate fields. No score or recipe label is an admission certificate.
"""
from collections import Counter, defaultdict
import hashlib
import itertools
import json
from pathlib import Path

from . import engine, harness, history, observe, ord2, ssselect


def _hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':'),
                                     default=list).encode()).hexdigest()


def _word(word):
    return [(tuple(p), t) for p, t in word]


def _same(S, a, b):
    return a[0] == b[0] and observe._type_equal(S, a[1], b[1])


def first_fork(S, P, F, p, f, eps):
    """First *typed* mismatch of P[p..] and retained F[f..].

    The target inward fork has current_rank < old_rank. SIDE_FP, retained
    F leaving on the smaller-rank side, is the opposite diagnostic. Type-only
    mismatches and exhausted suffixes do not supply a geometric inward fork.
    """
    n = 0
    while p+n < len(P) and f+n < len(F) and _same(S, P[p+n], F[f+n]):
        n += 1
    q, r = p+n, f+n
    out = {'p': p, 'f': f, 'aligned_typed_length': n, 'q': q, 'r': r,
           'eps': eps, 'inward': False, 'SIDE_FP': False,
           'definition': 'current eps turn rank < retained eps turn rank at first typed mismatch'}
    if q == len(P) or r == len(F):
        return dict(out, status='EXHAUSTION')
    out.update(current_node=P[q], retained_node=F[r])
    if P[q][0] == F[r][0]:
        return dict(out, status='TYPE_ONLY_MISMATCH')
    if n < 2 or not _same(S, P[q-1], F[r-1]):
        return dict(out, status='NO_COMMON_INCOMING')
    incoming = engine.heading(P[q-2][0], P[q-1][0])
    rc = engine.turn_rank(incoming, engine.heading(P[q-1][0], P[q][0]), eps)
    ro = engine.turn_rank(incoming, engine.heading(F[r-1][0], F[r][0]), eps)
    return dict(out, status='GEOMETRIC_FORK', incoming=incoming, current_rank=rc,
                retained_rank=ro, inward=rc is not None and ro is not None and rc < ro,
                SIDE_FP=rc is not None and ro is not None and ro < rc)


def saving_hybrids(S, ctx, run, *, join_cap=10000):
    """Exact carrier-prefix/native-tail words that are actual earlier H members.

    This is a diagnostic, separate from class activation or GB4. Keep agreement
    joins and source parent identity; do not infer membership from geometry.
    """
    items = ctx['items']
    rows, attempts = [], 0
    def signature(word):
        return tuple((p,tuple(S.types[t][d] for d in 'NESW')) for p,t in word)
    members = defaultdict(list)
    for hp,(hid,H,_) in enumerate(items):
        members[signature(H)].append((hp,hid,H))
    final_alpha = dict(_word(run.get('final_alpha',[])))
    for stage in run.get('stages', []):
        if stage.get('action') not in ('REPLAY','SKIP'):
            continue
        pos = stage['item_pos']
        P = items[pos][1]
        alpha = dict(_word(stage['alpha_before']))
        for record in run.get('retained_records', []):
            if record['stage'] >= stage['stage']:
                continue
            F = _word(record['F'])
            oldpos = record['item_pos']
            for fi, node in enumerate(F):
                for pi, pnode in enumerate(P):
                    if not _same(S, node, pnode):
                        continue
                    attempts += 1
                    if attempts > join_cap:
                        return {'status': 'UNKNOWN', 'reason': 'join cap', 'join_cap': join_cap,
                                'joins_tested': attempts-1, 'rows': rows}
                    hybrid = F[:fi+1] + P[pi+1:]
                    for hp,hid,H in members.get(signature(hybrid),[]):
                        if ctx['H'][hid]['seed_parent'] != ctx['H'][items[oldpos][0]]['seed_parent']:
                            continue
                        rows.append({'stage': stage['stage'], 'current_item_pos': pos,
                                     'current_stage_action':stage['action'],
                                     'current_compatible_alpha_before':observe._compatible(S,alpha,P),
                                     'current_compatible_observed_final':observe._compatible(S,final_alpha,P),
                                     'final_schedule_complete':run.get('schedule_complete',False),
                                     'carrier_record_id': record['record_id'], 'carrier_join': fi,
                                     'native_join': pi, 'H_item_pos': hp, 'original_H_id': hid,
                                     'earlier_than_current': hp < pos,
                                     'compatible_alpha_before': observe._compatible(S,alpha,H),
                                     'exact_carrier_prefix_native_tail': True, 'word': hybrid})
    return {'status': 'COMPLETE', 'join_cap': join_cap, 'joins_tested': attempts, 'rows': rows,
            'earlier_member_count': sum(r['earlier_than_current'] for r in rows)}


def _annotate(S, ctx, run, frame):
    by_id = {tuple(r['record_id']): r for r in run.get('retained_records', [])}
    for obs in run.get('case3_observations', []):
        old = next((r for r in by_id.values() if r['item_pos'] == obs['older_item_pos']), None)
        if old is None:
            obs['literal_class'] = {'status': 'UNKNOWN', 'reason': 'missing installed carrier'}
            continue
        P = ctx['items'][obs['item_pos']][1]
        F = _word(old['F'])
        match = obs['visible_match']
        fork = first_fork(S,P,F,match['p'],match['f'],match['direction_current'])
        checks = dict(obs['premises'])
        checks.update(frame_admitted=frame['holds'], inward_first_typed_fork=fork['inward'])
        obs['literal_class'] = {'status': ('ADMITTED' if all(v is True for v in checks.values())
                                                   else 'NOT_ADMITTED' if any(v is False for v in checks.values())
                                                   else 'UNKNOWN'),
                                'checks': checks, 'first_fork': fork,
                                'fields_1_3_conjunctive': True}
    run['saving_hybrid_diagnostic'] = saving_hybrids(S,ctx,run)
    # An observed partial assembly never becomes a final schedule conclusion.
    run['full_GB4_status'] = ('HOLDS' if run.get('GB4') is True else 'FAILS'
                            if run.get('GB4') is False else 'UNKNOWN')
    return run


def _system_and_frame(desc):
    if desc.get('zone',{}).get('kind') != 'unbounded-box':
        return harness.from_json(desc), observe.frame_checks(desc)
    # The maintained frozen adapter preserves None as an infinite bound.
    # It is not a frame repair or a finite allocation envelope.
    from .frozen_adapter import FrozenConversion
    from ..core import seed_audit
    S = FrozenConversion({},desc,{}, {},{}).engine_system()
    identity = harness.full_row_identity(desc)
    m = S.m
    cross = {(0,0),(1,0),(-1,0),(0,1),(0,-1)}
    pv = harness.plan_values(identity['distinct_full_rows'],m)
    checks = {'full_rows_injective':identity['injective'],
              'seed_well_formed':bool(S.seed) and all(t in S.types for t in S.seed.values()),
              'seed_stable_tau1':seed_audit(S.physical_system)['stable_temperature_one'],
              'seed_cross_ok':all((x//m,y//m) in cross for x,y in S.seed),
              'h_ok':S.h==pv['h'],'ell2_ok':S.ell2==pv['ell2'],
              'zone_ok':False,'actual_zone_matches_true_zone':True}
    return S, {'holds':False,'checks':checks,'K_final':identity['distinct_full_rows'],
               'm':m,'N':None,'h':S.h,'ell2':S.ell2,
               'adapter':'FrozenConversion.engine_system; exact source unbounded box',
               'duplicate_profiles':identity['duplicate_profiles']}


def evaluate_description(desc, *, census_cap=2000, pair_cap=8, assignment_cap=8,
                         box_periods=60, selector_pair_cap=8, selector_node_cap=2000,
                         pair_comparison_cap=200000, run_selector=True, json_safe=True):
    """Return JSON-safe measured row; caps yield explicit UNKNOWN, never pruning H.

    pair_cap bounds calls per original H path. All assignments are constructed
    directly from the declared finite pair domains, including explicit None for
    an empty domain; no partial survivor vectors are padded into histories.

    json_safe=False skips the final duplicate JSON copy and retains tuples.
    Streaming JSON export normalizes those tuples on disk.
    """
    caps = dict(census_cap=census_cap,pair_cap=pair_cap,assignment_cap=assignment_cap,
                box_periods=box_periods,selector_pair_cap=selector_pair_cap,
                selector_node_cap=selector_node_cap,pair_comparison_cap=pair_comparison_cap)
    if any(type(v) is not int or v < 1 for v in caps.values()):
        raise ValueError('all caps must be positive integers')
    if box_periods > 60000 or pair_comparison_cap > 2000000:
        raise ValueError('observer call bounds exceeded')
    source_files = ('n2_population.py','engine.py','harness.py','history.py','observe.py','ord2.py','ssselect.py','frozen_adapter.py')
    row = {'schema_version': 'n2-population/1', 'name': desc.get('name'),
           'family': desc.get('generator',{}).get('family',desc.get('name','unspecified')),
           'description_sha256': _hash(desc), 'description': desc,
           'source_sha256': {name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                             for name in source_files}, 'caps': caps, 'histories': [], 'raw_calls': [],
           'literal_class_status': 'UNKNOWN', 'full_GB4_status': 'UNKNOWN',
           'confinement': 'UNKNOWN', 'scope': 'finite positive simple seed-rooted first-h paths',
           'H': {'status':'UNKNOWN','complete':False},
           'calls': {'status':'UNKNOWN','complete':False},
           'assignments': {'status':'UNKNOWN','complete':False},
           'selector': {'status':'NOT_RUN'}}
    try:
        S, frame = _system_and_frame(desc)
    except (ValueError,KeyError,TypeError,AssertionError) as err:
        row['error'] = type(err).__name__+': '+str(err)
        return row
    row['frame'] = frame
    row['literal_frame'] = 'ADMITTED' if frame['holds'] else 'OUTSIDE_LITERAL_CLASS'
    try:
        H, escapes, dead, prefixes, positions = S.census(cap=census_cap, stop_on_zone_exit=False)
    except (RuntimeError,RecursionError) as err:
        row['H']['reason'] = str(err)
        return row
    row['H'] = {'status':'COMPLETE','complete':True,'count':len(H), 'members':H,
                'prefixes':prefixes,'dead_ends':len(dead),'positions':len(positions),
                'stop_on_zone_exit':False, 'escape_witnesses':escapes}
    row['confinement'] = 'ESCAPE' if escapes else 'UNKNOWN'
    row['first_h_prefix_confinement'] = 'FAILS' if escapes else 'HOLDS'
    # Census's first-h stopping cannot certify unrestricted global confinement.
    row['confinement_scope'] = 'seed-rooted positive simple prefixes stopped at first h/death'
    if not H:
        row.update(literal_class_status='NOT_ACTIVATED', calls={'status':'COMPLETE','complete':True,'count':0},
                   assignments={'status':'COMPLETE','complete':True,'tested':0,'total':0},
                   selector={'status':'NOT_APPLICABLE','reason':'complete empty H'})
        return row
    try:
        items = engine.order_H(S,H)
        if any(len(P)*(len(P)-1)//2 > pair_comparison_cap for _,P,_ in items):
            raise ValueError('REP catalog pair comparison cap')
        pairs = [engine.rep_pairs(S,P,S.m)[0] for _,P,_ in items]
    except (AssertionError,ValueError,KeyError) as err:
        row['calls']['reason'] = type(err).__name__+': '+str(err)
        return row
    ctx = {'S':S,'m':S.m,'H':H,'Hpaths':[r['path'] for r in H], 'items':items,
           'pairs':pairs,'cache':{},'escapes':escapes}
    row['actual_order'] = [{'original_H_id':hid,'word':P,'visible_crossing':g,'REP_pairs':pairs[pos]}
                           for pos,(hid,P,g) in enumerate(items)]
    errors, truncated, bounded = [], False, False
    for pos, ps in enumerate(pairs):
        truncated |= len(ps) > pair_cap
        for pi, pair in enumerate(ps[:pair_cap]):
            try:
                cert = engine.lemma_510(S,ctx['Hpaths'],items[pos][1],pair,items[pos][2],box_periods=box_periods)
                ctx['cache'][pos,pi] = cert
                is_bound = 'period bound' in cert.get('reason','')
                bounded |= is_bound
                row['raw_calls'].append({'item_pos':pos,'original_H_id':items[pos][0],'pair_index':pi,
                                         'pair':pair,'certificate':cert,'permitted':ord2.good(cert),
                                         'Lemma_5_8_pair_fields':observe.pair_fields(S,items[pos][1],pair['i'],pair['j']),
                                         'status':'UNKNOWN' if is_bound else 'COMPLETE'})
            except (AssertionError,ValueError,KeyError,TypeError,IndexError,RuntimeError) as err:
                errors.append({'item_pos':pos,'pair_index':pi,'error':type(err).__name__+': '+str(err)})
    row['calls'] = {'status':'UNKNOWN' if errors or truncated or bounded else 'COMPLETE',
                    'complete':not (errors or truncated or bounded),'tested':len(row['raw_calls']),
                    'total':sum(map(len,pairs)),'truncated':truncated,'period_bound_reached':bounded,'errors':errors}
    sizes = [min(len(ps),pair_cap) or 1 for ps in pairs]
    total = 1
    for n in sizes:
        total *= n
    domains = [range(min(len(ps),pair_cap)) if ps else [None] for ps in pairs]
    coverage = {'H':{'status':'MATCH','complete':True,'source_identity':row['description_sha256']}}
    for vec in itertools.islice(itertools.product(*domains),assignment_cap):
        try:
            run = observe.observe_history(ctx,vec,coverage=coverage, selected_call_bounds=[box_periods]*len(items),
                                           pair_comparison_cap=pair_comparison_cap,internal_computation=True)
            row['histories'].append(_annotate(S,ctx,run,frame))
        except (AssertionError,ValueError,KeyError,TypeError,IndexError,RuntimeError) as err:
            row['histories'].append({'assignment':list(vec),'error':type(err).__name__+': '+str(err),
                                     'schedule_complete':False,'full_GB4_status':'UNKNOWN'})
    row['assignments'] = {'status':'COMPLETE' if total<=assignment_cap and row['calls']['complete'] else 'UNKNOWN',
                          'complete':total<=assignment_cap and row['calls']['complete'],
                          'tested':len(row['histories']),'bounded_product_size':total,
                          'pair_domains_truncated':truncated,'truncated':total>assignment_cap}
    if run_selector and errors:
        row['selector'] = {'status':'UNKNOWN','reason':'raw call errors; no unbounded retry'}
    if run_selector and not errors and all(g is not None for _,_,g in items):
        try:
            selection = ssselect.run_select(S,ctx,max_pairs=min(pair_cap,selector_pair_cap),
                                            node_budget=selector_node_cap,internal_computation=True)
            row['selector'] = selection
            if selection.get('status') == 'SUCCESS':
                choice = selection['choice']
                vec = [choice[pos] for pos in range(len(items))]
                run = observe.observe_history(ctx,vec,order=selection['order'],order_kind='SS_ORDER',
                           coverage=coverage,selected_call_bounds=[box_periods]*len(items),
                           pair_comparison_cap=pair_comparison_cap,internal_computation=True)
                row['histories'].append(_annotate(S,ctx,run,frame))
            if selection.get('truncated_calls') or not row['calls']['complete']:
                row['selector']['coverage_status'] = 'UNKNOWN'
            else:
                row['selector']['coverage_status'] = 'COMPLETE'
        except (AssertionError,ValueError,KeyError,TypeError,IndexError,RuntimeError) as err:
            row['selector'] = {'status':'UNKNOWN','error':type(err).__name__+': '+str(err)}
    observations = [o for h in row['histories'] for o in h.get('case3_observations',[])]
    admitted = [o for o in observations if o['literal_class']['status']=='ADMITTED']
    row['literal_class_status'] = ('ACTIVATED' if admitted else 'NOT_ACTIVATED'
                                  if row['assignments']['complete'] else 'UNKNOWN')
    row['admitted_system'] = bool(frame['holds'] and row['H']['complete']
                                  and all(any(c['item_pos']==pos and c['permitted']
                                              for c in row['raw_calls']) for pos in range(len(items))))
    row['counts'] = {'observations':len(observations),'literal_class_activated':len(admitted),
                     'complete_schedules':sum(h.get('schedule_complete',False) for h in row['histories']),
                     'full_GB4_holds':sum(h.get('full_GB4_status')=='HOLDS' for h in row['histories']),
                     'full_GB4_fails':sum(h.get('full_GB4_status')=='FAILS' for h in row['histories'])}
    row['full_GB4_status'] = ('SCOPED_SCHEDULE_RESULTS' if row['counts']['complete_schedules'] else 'UNKNOWN')
    return json.loads(json.dumps(row,default=list)) if json_safe else row


def evaluate_population(descriptions, **caps):
    """Keep every emitted row, with family counts and no label-only activation."""
    rows = [evaluate_description(d,**caps) for d in descriptions]
    families = defaultdict(Counter)
    for row in rows:
        c = families[row['family']]
        c['systems'] += 1
        c['frame_admitted'] += row.get('literal_frame')=='ADMITTED'
        c['admitted_system'] += row.get('admitted_system',False)
        c['H_complete'] += row['H']['complete']
        c['nonempty_complete_H'] += row['H']['complete'] and row['H'].get('count',0)>0
        c['literal_class_activated'] += row['literal_class_status']=='ACTIVATED'
        c['unknown'] += row['literal_class_status']=='UNKNOWN'
        for key,value in row.get('counts',{}).items():
            c[key+'_observed'] += value
    return {'schema_version':'n2-population/1','caps':caps,'rows':rows,
            'families':{f:dict(c) for f,c in families.items()},
            'claim':'bounded population measurement; no mathematical nonexistence conclusion'}
