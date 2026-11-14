"""One literal printed assignment, with exhaustive installed-carrier pair data.

This deliberately omits the general history/producer annotation engine. Census,
printed order, REP calls, direct pair checks and physical births use maintained
implementations. Exhaustiveness concerns O/H comparisons in this one assignment,
never all REP assignments. A supplied zone certificate must bind system and zone.
"""
from collections import Counter, defaultdict
import json
import time

from ..core import replay_literal, validate_word
from ..core.physical import semantic_hash
from . import engine, harness, observe, ord2
from .n2_population import _hash, _word, first_fork
from .zone_admission import FlippedLZone, check_lemma58_pair
from .zone_schedule import pumped_departure


def _conjunction(checks):
    return ('NO' if any(v is False for v in checks.values()) else
            'YES' if all(v is True for v in checks.values()) else 'UNKNOWN')


def _conflict(S, E, positions):
    """Zero-based first E index conflicting with a full typed positioned word."""
    return next((i for i, (p, t) in enumerate(E)
                 if p in positions and not observe._type_equal(S, t, positions[p])), None)


def _signature(S, word):
    return tuple((p, tuple(S.types[t][d] for d in 'NESW')) for p, t in word)


def _killer_class(S, O, H, F, killer, items, members, *, H_item_pos=None):
    """Separate the source native K from the scheduled word E_K's birth.

    Exact hybrid membership is the saving_hybrids predicate: K is an O-carrier
    prefix followed by an H tail at an agreeing contact, with O's seed parent.
    A one-tile overlap alone is insufficient. Broader shared-tail evidence is
    recorded separately and does not confer the exact hybrid label.
    """
    if killer is None:
        return None
    result = dict(killer)
    kp = killer.get('item_pos')
    result.update(classification='OTHER', exact_carrier_prefix_H_tail=False,
                  actual_K_H_shared_tail_after_contact=False, shared_tail=None,
                  shared_tail_contact_on_O_carrier=False,
                  shared_tail_carrier_contact=None, hybrid_contact=None)
    if kp is None:
        result['classification'] = 'SEED'
        return result
    if kp == H_item_pos:
        result['classification'] = 'H_OWN_E'
        return result
    K = items[kp][1]
    # Align from the end; this is a typed suffix, not an arbitrary contact.
    ks, hs = _signature(S, K), _signature(S, H)
    shared = 0
    while shared < min(len(ks), len(hs)) and ks[-1-shared] == hs[-1-shared]:
        shared += 1
    if shared >= 2:
        result['actual_K_H_shared_tail_after_contact'] = True
        result['shared_tail'] = {'K_contact_index':len(K)-shared,
                                 'H_contact_index':len(H)-shared,
                                 'typed_tail_length_after_contact':shared-1}
        # The killer's native prefix may already have left F_O. Require an
        # actual agreeing K/H join on F_O, followed by their entire typed tail;
        # do not replace this with the stronger equality K_prefix=F_O_prefix.
        f_nodes = {node:i for i,node in enumerate(_signature(S,F))}
        contacts = [(ki,len(H)-(len(K)-ki),f_nodes[ks[ki]])
                    for ki in range(len(K)-shared,len(K)-1) if ks[ki] in f_nodes]
        if contacts:
            ki,hi,fi = contacts[0]
            result.update(shared_tail_contact_on_O_carrier=True,
                shared_tail_carrier_contact={'K_index':ki, 'H_index':hi,
                    'F_O_index':fi, 'node':K[ki],
                    'typed_tail_length_after_contact':len(K)-ki-1,
                    'contact_count':len(contacts)})
    if kp == O:
        result['classification'] = 'O_OWN_CARRIER'
        return result
    if result['shared_tail_contact_on_O_carrier']:
        result['classification'] = 'CARRIER_CONTACT_H_TAIL_HYBRID'
    same_parent = members[items[kp][0]]['seed_parent'] == members[items[O][0]]['seed_parent']
    if not same_parent or shared < 2:
        return result
    fs = _signature(S, F)
    # Every possible join must lie in the common K/F prefix and K/H suffix.
    prefix = 0
    while prefix < min(len(fs), len(ks)) and fs[prefix] == ks[prefix]:
        prefix += 1
    lower = max(0, len(K)-shared)
    upper = min(prefix-1, len(K)-2)
    if lower <= upper:
        ki = upper
        hi = len(H)-(len(K)-ki)
        if hi >= 0:
            result.update(classification='EXACT_CARRIER_PREFIX_H_TAIL_HYBRID',
                          exact_carrier_prefix_H_tail=True,
                          hybrid_contact={'K_index':ki, 'F_O_index':ki,
                                          'H_index':hi, 'node':K[ki],
                                          'typed_tail_length_after_contact':len(K)-ki-1,
                                          'seed_parent_matches_O':True})
    return result


def apply_admission(row, admission):
    """Attach the same-system, same-zone certificate and update pair classes.

    The maintained admission result supplies system_hash. Its caller adds zone
    {m,N}, since the admission APIs do not include that argument in their result.
    Missing identity is UNKNOWN; an explicit mismatch is NO. Mutates/returns row.
    """
    # Readback upgrades inspect stored words only: no census, calls or replay.
    stale_killers = [p for p in row.get('pairs',[]) if p.get('killer') and
                     'shared_tail_contact_on_O_carrier' not in p['killer']]
    if stale_killers and row.get('actual_order'):
        S = harness.from_json(row['description'])
        items = [(item['original_H_id'],_word(item['word']),item['visible_crossing'])
                 for item in row['actual_order']]
        records = {r['item_pos']:_word(r['F'])
                   for r in row['printed_schedule']['retained_records']}
        for pair in stale_killers:
            pair['killer'] = _killer_class(S,pair['O_item_pos'],items[pair['H_item_pos']][1],
                records[pair['O_item_pos']],pair['killer'],items,row['H']['members'],
                H_item_pos=pair['H_item_pos'])
    row['admission'] = admission or {'status':'UNKNOWN'}
    supplied = row['admission']
    system_match = (None if supplied.get('system_hash') is None else
                    supplied['system_hash'] == row.get('physical_semantic_sha256'))
    z = supplied.get('zone')
    zone_match = (None if z is None else False if not isinstance(z,dict) else
                  None if z.get('m') is None or z.get('N') is None else
                  (z['m'],z['N']) == (row['description']['m'],row['description']['zone']['N']))
    global_zone = (False if supplied.get('status') == 'NO' else
                   True if supplied.get('status') == 'YES' else None)
    for pair in row.get('pairs', []):
        checks = pair['class']['checks']
        # Early files included H's call filter in class admission. H may be
        # skipped; its own E_H availability governs static data, not the class.
        legacy_h_call = checks.pop('selected_H_call_permitted', None)
        if 'static_measurement_status' not in pair and legacy_h_call is not None:
            pair['static_measurement_status'] = 'MEASURED' if legacy_h_call else 'UNKNOWN'
            if not legacy_h_call:
                pair.update(b=None,mu_H=None,b_lt_mu=None,b_le_mu=None,EH_available=False)
        checks.update(global_zone=global_zone, zone_certificate_system_matches=system_match,
                      zone_certificate_zone_matches=zone_match)
        pair['class']['status'] = _conjunction(checks)
    pairs = row.get('pairs', [])
    certified = [p for p in pairs if p['class']['status'] == 'YES']
    row['counts'] = {
        'inward_pairs':len(pairs), 'certified_inward_pairs':len(certified),
        'live_inward_pairs':sum(p['H_live'] for p in certified),
        'static_early':sum(p['b_le_mu'] is True for p in certified),
        'live_early':sum(p['H_live'] and p['b_le_mu'] is True for p in certified),
        'skipped_early':sum(not p['H_live'] and p['b_le_mu'] is True for p in certified),
        'static_measurement_unknown':sum(p.get('static_measurement_status')!='MEASURED'
                                         for p in certified),
        'static_early_shared_tail_hybrid':sum(p['b_le_mu'] is True and
            p.get('killer',{}).get('actual_K_H_shared_tail_after_contact') is True and
            p['killer'].get('item_pos')!=p['O_item_pos'] for p in certified if p.get('killer')),
        'static_early_carrier_contact_shared_tail_hybrid':sum(p['b_le_mu'] is True and
            p.get('killer',{}).get('shared_tail_contact_on_O_carrier') is True and
            p['killer'].get('item_pos')!=p['O_item_pos'] for p in certified if p.get('killer')),
        'static_early_exact_prefix_hybrid':sum(p['b_le_mu'] is True and
            p.get('killer',{}).get('exact_carrier_prefix_H_tail') is True
            for p in certified if p.get('killer')),
        'static_early_own_carrier':sum(p['b_le_mu'] is True and
            p.get('killer',{}).get('item_pos')==p['O_item_pos']
            for p in certified if p.get('killer')),
        'full_paper_class':0,
        'complete_schedules':int(row['printed_schedule']['status']=='COMPLETE'),
        'GB4_survivors':len(row['printed_schedule']['survivors']),
        'systems_with_GB4_survivor':int(row['printed_schedule']['status']=='COMPLETE' and
                                      bool(row['printed_schedule']['survivors'])),
    }
    for classification, count in Counter(p['killer']['classification'] for p in certified
                                         if p.get('killer') is not None).items():
        row['counts']['killer_'+classification] = count
    for classification, count in Counter(p['killer']['classification'] for p in certified
                                         if p.get('killer') is not None and
                                         p['b_le_mu'] is True).items():
        row['counts']['static_early_killer_'+classification] = count
    row['counts']['complete_schedules_with_certified_inward'] = int(
        row['printed_schedule']['status']=='COMPLETE' and bool(certified))
    row['counts']['certified_inward_system_with_complete_pair_coverage'] = int(
        row.get('pair_coverage',{}).get('complete') is True and bool(certified))
    row['system_has_certified_inward'] = bool(certified)
    return row


def measure_description(description, *, admission=None, assignment=None,
                        census_cap=30000, box_periods=60,
                        require_pumped_carrier=True):
    """Measure every eligible O/H under one declared pair-index assignment.

    Pair zero is the default at every native, including skipped natives. None
    is permitted only for an empty REP domain. No pair-comparison cap is used.
    A failed live call/replay yields an incomplete schedule and GB4 UNKNOWN,
    never a confirmed survivor. With require_pumped_carrier=False the class
    includes every inward first typed fork on an earlier installed carrier of
    the common O/H visible class, including forks before the pumped departure. The default
    preserves the historical pumped-carrier subset. The caller owns limits.
    """
    started = time.monotonic()
    row = {'schema_version':'zone-pair-audit/1', 'status':'UNKNOWN',
           'description':description, 'description_sha256':_hash(description),
           'H':{'complete':False, 'status':'UNKNOWN'}, 'actual_order':[],
           'raw_calls':[], 'assignment':[], 'pairs':[],
           'pair_coverage':{'complete':False, 'same_class_examined':0},
           'printed_schedule':{'status':'UNKNOWN', 'stages':[], 'survivors':[],
                               'every_native_blocked':None, 'GB4':None},
           'scope':{'assignment':'one declared order with NONPRINTED_LEGACY_SEARCH SKIP schedule',
                    'indices':'LEGACY_STATIC_DIAGNOSTICS; not guarded literal Case-3 q/g/b/mu_H',
                    'literal_case3_entrypoint':'sim.mw17.case3_literal.run',
                    'N':16, 'ell2':3, 'full_paper_class':0,
                    'intrinsic_simulation':'UNVERIFIED',
                    'require_pumped_carrier':require_pumped_carrier,
                    'all_REP_choices':'NOT_CLAIMED'},
           'limits':{'census_cap':census_cap, 'box_periods':box_periods}}
    try:
        _measure(row, assignment, census_cap, box_periods, require_pumped_carrier)
    except (ValueError, KeyError, TypeError, AssertionError, IndexError,
            RuntimeError, RecursionError, MemoryError) as exc:
        row['error'] = type(exc).__name__ + ': ' + str(exc)
    apply_admission(row, admission)
    row['elapsed_seconds'] = time.monotonic()-started
    # Tuple normalization is one compact copy, without observer DAGs/snapshots.
    return json.loads(json.dumps(row, default=list))


def _measure(row, assignment, census_cap, box_periods, require_pumped_carrier=True):
    d = row['description']
    S = harness.from_json(d)
    row['physical_semantic_sha256'] = semantic_hash(S.physical_system)
    zone = FlippedLZone(d['m'], d['zone']['N'])
    members, escapes, dead, prefixes, positions = S.census(cap=census_cap, stop_on_zone_exit=False)
    row['H'] = {'status':'COMPLETE', 'complete':True, 'count':len(members),
                'members':members, 'prefixes':prefixes, 'positions':len(positions),
                'dead_ends':len(dead), 'first_exit_paths':len(escapes),
                'stop_on_zone_exit':False, 'physically_valid':True}
    for member in members:
        parent = member['seed_parent']
        checked = validate_word(S.physical_system, (parent,S.seed[parent]), member['path'])
        if checked.get('status') != 'MATCH':
            row['H']['physically_valid'] = False
            raise ValueError('native physical validation did not MATCH')
    items = engine.order_H(S, members)
    domains = [engine.rep_pairs(S, P, S.m)[0] for _, P, _ in items]
    vec = ([0 if ps else None for ps in domains] if assignment is None else list(assignment))
    if len(vec) != len(items):
        raise ValueError('assignment must have one entry per printed native')
    for pos, (pi, ps) in enumerate(zip(vec, domains)):
        if ((ps and (type(pi) is not int or not 0 <= pi < len(ps))) or
                (not ps and pi is not None)):
            raise ValueError('invalid selected REP pair at item '+str(pos))
    row['assignment'] = vec
    row['actual_order'] = [{'original_H_id':hid, 'word':P, 'visible_crossing':g,
                            'REP_pair_count':len(domains[pos]),
                            'selected_pair_index':vec[pos],
                            'selected_pair':domains[pos][vec[pos]] if vec[pos] is not None else None}
                           for pos,(hid,P,g) in enumerate(items)]
    calls = {}
    paths = [member['path'] for member in members]
    fields = ('i','j','k','delta','eps','L','leaf','status','reason','E','Q','z') + ord2.GOOD_FIELDS
    for pos, pi in enumerate(vec):
        if pi is None:
            continue
        hid,P,g = items[pos]
        pair = domains[pos][pi]
        parent = members[hid]['seed_parent']
        direct = check_lemma58_pair(S.physical_system,P,pair['i'],pair['j'],zone,
                                    ell2=S.ell2,relaxed_l=True,
                                    seed_parent=(parent,S.seed[parent]))
        entry = {'item_pos':pos, 'original_H_id':hid, 'pair_index':pi, 'pair':pair,
                 'direct_pair_check':direct, 'status':'UNKNOWN', 'permitted':False}
        try:
            cert = engine.lemma_510(S, paths, P, pair, g, box_periods=box_periods)
            entry.update(certificate={k:cert[k] for k in fields if k in cert},
                         status='UNKNOWN' if 'period bound' in cert.get('reason','') else 'COMPLETE',
                         permitted=ord2.good(cert))
        except (ValueError, KeyError, TypeError, AssertionError, IndexError, RuntimeError) as exc:
            entry['error'] = type(exc).__name__+': '+str(exc)
        row['raw_calls'].append(entry)
        calls[pos] = entry
    schedule, records, turns = _printed_scan(S, items, calls)
    row['printed_schedule'] = schedule
    same_class = 0
    for hp, stage in turns.items():
        _,H,gh = items[hp]
        hc = calls.get(hp, {})
        h_call_available = hc.get('status')=='COMPLETE' and hc.get('permitted') is True
        EH = _word(hc.get('certificate',{}).get('E',[])) if h_call_available else []
        mu = _conflict(S,EH,dict(H)) if EH else None
        for op, rec in records.items():
            if op >= hp:
                continue
            _,O,go = items[op]
            F, gf = rec['F'], rec['visible_crossing']
            if not gf or (gf['y'],gf['sign']) != (go['y'],go['sign']) or (gf['y'],gf['sign']) != (gh['y'],gh['sign']):
                continue
            same_class += 1
            fork = first_fork(S,H,F,gh['index'],gf['index'],gh['sign'])
            on_pumped_branch=bool(rec['pumped_departure_retained'] and fork['r']>=rec['departure_index'])
            if not fork['inward'] or (require_pumped_carrier and not on_pumped_branch):
                continue
            b = _conflict(S,EH,dict(F)) if EH else None
            direct_ok = {}
            for role, pos in (('O',op),('H',hp)):
                direct = calls.get(pos,{}).get('direct_pair_check',{})
                hypotheses = direct.get('hypotheses',{})
                direct_ok[role] = direct.get('status') == 'YES' and all(
                    hypotheses.get(k,{}).get('holds') is True
                    for k in ('legal_seed_rooted_path','h_successful','temperature_one'))
            checks = {'global_zone':None, 'zone_certificate_system_matches':None,
                      'zone_certificate_zone_matches':None,
                      'physical_valid_complete_H':row['H']['complete'] and row['H']['physically_valid'],
                      'temperature_one':S.physical_system.temperature==1,
                      'h_equals_10m':S.h==10*S.m, 'relaxed_N_equals_16':zone.N==16,
                      'declared_flipped_L':d['zone']['kind']=='flippedL' and d['zone'].get('m',S.m)==S.m,
                      'relaxed_ell2_equals_3':S.ell2==3,
                      'direct_selected_O_pair':direct_ok['O'], 'direct_selected_H_pair':direct_ok['H'],
                      'selected_O_call_permitted':calls[op]['permitted'],
                      'same_visible_class':True, 'O_before_H':True,
                      'first_typed_inward_fork_on_carrier':True}
            checks['actual_installed_retained_pumped_carrier' if require_pumped_carrier
                   else 'actual_installed_retained_carrier']=True
            row['pairs'].append({'O_item_pos':op, 'H_item_pos':hp,
                'O_original_id':items[op][0], 'H_original_id':items[hp][0],
                'retained_record_id':['PRINTED',op],
                'O_call_pair':calls[op]['pair'], 'H_call_pair':hc.get('pair'),
                'carrier_visible_edge':gf, 'native_O_visible_edge':go,
                'H_first_typed_fork':fork, 'pumped_departure':rec['pumped_departure'],
                'pumped_departure_retained':rec['pumped_departure_retained'],
                'fork_on_retained_pumped_branch':on_pumped_branch, 'inward':True,
                'b':b, 'mu_H':mu, 'EH_available':bool(EH),
                'selected_H_call_status':hc.get('status','NO_SELECTED_PAIR'),
                'selected_H_call_permitted':hc.get('permitted',False),
                'static_measurement_status':'MEASURED' if EH else 'UNKNOWN',
                'b_lt_mu':None if b is None or mu is None else b<mu,
                'b_le_mu':None if b is None or mu is None else b<=mu,
                'H_live':stage['action']=='REPLAY', 'H_stage_action':stage['action'],
                'H_actual_stop':stage.get('stop'),
                'H_killer_timing':stage.get('killer_timing'),
                'killer':_killer_class(S,op,H,F,stage.get('killer'),items,members,H_item_pos=hp),
                'H_compatible_final':None if schedule['status']!='COMPLETE' else not schedule['blocked'][hp],
                'class':{'status':_conjunction(checks), 'checks':checks}})
    row['pair_coverage'] = {'complete':schedule['status']=='COMPLETE',
                             'same_class_examined':same_class,
                             'native_turns_examined':len(turns),
                             'installed_records':len(records),
                             'pair_comparison_cap':None,
                             'require_pumped_carrier':require_pumped_carrier,
                             'scope':'every earlier installed carrier at every reached H turn in declared assignment'}
    row['status'] = 'MEASURED' if schedule['status']=='COMPLETE' else 'UNKNOWN'


def _printed_scan(S, items, calls):
    """Legacy SKIP diagnostic using core replay; NOT the printed every-E schedule."""
    alpha = dict(S.seed)
    by_position = defaultdict(list)
    for pos, (_, P, _) in enumerate(items):
        for hi,(p,t) in enumerate(P):
            by_position[p].append((pos,hi,t))
    killers, records, turns, stages = {}, {}, {}, []
    for p,t in alpha.items():
        for hp,hi,ht in by_position.get(p,[]):
            if not observe._type_equal(S,t,ht):
                killers.setdefault(hp, {'item_pos':None, 'native_index':hi,
                    'position':p, 'owner_type':t, 'source':'SEED'})
    failure = None
    for pos, (_, P, _) in enumerate(items):
        if pos in killers:
            stage = {'item_pos':pos, 'action':'SKIP', 'killer':killers[pos]}
            stages.append(stage); turns[pos] = stage
            continue
        call = calls.get(pos,{})
        cert = call.get('certificate',{})
        if call.get('status') != 'COMPLETE' or not call.get('permitted') or not ord2.good(cert):
            failure = 'unavailable live call at item '+str(pos)
            stages.append({'item_pos':pos, 'action':'UNAVAILABLE_LIVE_CALL'})
            break
        scan = replay_literal(S.physical_system, _word(cert['E']), initial=alpha)
        stage = {'item_pos':pos, 'action':'REPLAY', 'stop':scan['stop'],
                 'retained_word':scan['retained_word']}
        stages.append(stage); turns[pos] = stage
        alpha = scan['assembly']
        for event in scan['events']:
            if event['action'] != 'GROW':
                continue
            p,t = tuple(event['position']),event['requested_type']
            for hp,hi,ht in by_position.get(p,[]):
                if not observe._type_equal(S,t,ht):
                    killers.setdefault(hp, {'item_pos':pos, 'original_H_id':items[pos][0],
                        'native_index':hi, 'position':p, 'owner_type':t,
                        'E_K_request_index':event['index'], 'source':'FIRST_CONFLICTING_BIRTH'})
        F = scan['retained_word']
        O = items[pos][1]
        departure = first_fork(S,O,_word(cert['E']),0,0,items[pos][2]['sign'])
        e = departure['aligned_typed_length']
        pumped = pumped_departure(S,O,_word(cert['E']),cert,e)
        retained = (pumped['holds'] and e<len(F) and
                    F[e][0]==tuple(cert['E'][e][0]) and observe._type_equal(S,F[e][1],cert['E'][e][1]))
        records[pos] = {'F':F, 'visible_crossing':engine.ell_glue(F,S.ell2),
                        'departure_index':e, 'pumped_departure':pumped,
                        'pumped_departure_retained':bool(retained)}
        if scan['stop'] and scan['stop']['action']=='NO_LEGAL_ATTACHMENT':
            failure = 'illegal replay at item '+str(pos)
            break
    complete = failure is None
    for pos,stage in turns.items():
        killer=killers.get(pos)
        if killer is None:
            continue
        stage['killer']=killer
        owner=killer.get('item_pos')
        stage['killer_timing']=('SEED' if owner is None else
                                'BEFORE_NATIVE_TURN' if owner<pos else
                                'DURING_NATIVE_REPLAY' if owner==pos else
                                'AFTER_NATIVE_TURN')
    blocked = [not observe._compatible(S,alpha,P) for _,P,_ in items]
    h_sites = [(p,t) for p,t in alpha.items() if p[1]==S.h]
    schedule = {'status':'COMPLETE' if complete else 'UNKNOWN', 'stages':stages,
                'policy':'NONPRINTED_LEGACY_SEARCH',
                'scope':'legacy SKIP and static owner/fork diagnostics, not literal Case-3 admission',
                'failure':failure, 'blocked_observed':blocked,
                'blocked':blocked if complete else None,
                'every_native_blocked':all(blocked) if complete else None,
                'GB4':bool(all(blocked) and not h_sites) if complete else None,
                'survivors':[pos for pos,b in enumerate(blocked) if not b] if complete else [],
                'observed_compatible_native_positions':[pos for pos,b in enumerate(blocked) if not b],
                'h_sites':h_sites, 'final_alpha':sorted(alpha.items()),
                'retained_records':[{'item_pos':pos,**record} for pos,record in records.items()]}
    return schedule, records, turns
