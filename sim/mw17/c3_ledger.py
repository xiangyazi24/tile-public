"""Case-3 kill-field ledger: every field of every realization host, without early stop.

Each host fixture (sim/fixtures/hosts/case3-ledger, loaded by hosts.load_case3_host)
names an older word O, the current word P and optionally earlier histories. For
each host this driver evaluates all fields below; no field gates another.

Stage I (intended): the designated older call over the listed words is replayed
from the seed in printed path order (engine.order_H, SKIP rule); the current call
is the designated current pair's call over the complete local first-h family
(history.call_at_complete_local_H). Stage A (actual): the older call is also taken
over complete local H and the stage is rebuilt from it.

Field groups (FIELDS): R = the designed Case-3 stage is not realized; T = a
Section-6 terminal (T1 earlier compatible word, T2 fixed-call violation, T3
conflict of P after replay, T4 outside production); A = the actual-call stage;
G = descriptive geometry (never a kill). A field fires when its predicate holds
at the recorded finite scope; capped searches give UNKNOWN, never a negative.
Every value is a measurement on a LOCAL-ONLY host: complete H, globally fixed
calls, the frozen frame and confinement are not supplied.

Usage:
  c3_ledger.py evaluate --host FIXTURE --out RECORD.json
  c3_ledger.py matrix --records DIR --out MATRIX.json --table TABLE.md
"""
import argparse
import itertools
import json
import sys
import time
from pathlib import Path

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = 'sim.mw17'

from . import endpoint_branch, engine, history, hosts, observe, ord2, shift4_zs, splice_closure
from ..core import replay_literal
from ..results import digest, snapshot

CAPS = {'search_nodes': 200000, 'search_seconds': 20, 'pair_cap': 6, 'long_word': 600, 'closure_long_word': 3000,
        'closure_words': 400, 'closure_rounds': 16, 'closure_seconds': 60, 'exit_nodes': 200000, 'exit_seconds': 20}
RECORD_LEAVES = ('P4', 'P8a', 'P9')

FIELDS = [
    ('R_native', 'R', 'O or P is not a positive simple seed-rooted first-h word'),
    ('R_premise', 'R', 'O does not precede P, or the lowest ell edge/sign is not common'),
    ('R_old_record', 'R', 'intended older call (listed words) is not a good P4/P8a/P9 record'),
    ('R_old_leaf_changes', 'R', 'older call over complete local H differs from the intended one'),
    ('R_history_order', 'R', 'a local-H word W prec O is compatible with alpha before O (O is not least at its stage)'),
    ('R_P_blocked', 'R', 'P conflicts with alpha after the intended older replays'),
    ('R_current_pair', 'R', 'designated current pair is not a Lemma 5.8 pair of P'),
    ('R_current_record', 'R', 'current call over complete local H is not a good record'),
    ('R_current_leaf_changes', 'R', 'current call over complete local H differs from the listed-word call'),
    ('R_current_complete_replay', 'R', 'current stored word replays completely (no excluded request)'),
    ('R_prefork', 'R', 'current cutoff before the retained fork (k < delta-1; 372 K1 cell); endpoint form: endpoint_branch'),
    ('R_history_least', 'R', 'a listed historical word is not least among the alpha-compatible members of complete local H at its stage (--extended)'),
    ('T1_closure', 'T', 'closure word W prec P, Compat(W, alpha), rooted, in zone'),
    ('T1_local_H', 'T', 'local-H word W prec P with Compat(W, alpha)'),
    ('T1_lens', 'T', 'admitted two-contact lens B prec P with Compat(B, alpha)'),
    ('T1_period_shift', 'T', 'two-seam shortcut of P through P - n*Delta (n=1..3, old and current Delta) prec P, compatible'),
    ('T1_post_fork', 'T', 'some T1 word above (or the post-fork local-H search) first differs from P at index >= delta'),
    ('T2_old_family', 'T', 'closure word in the older call family C(E_O,z_O,k_O)'),
    ('T2_current_family', 'T', 'closure word in the current call family C(E_P,z_P,k_P)'),
    ('T2_priority_departure', 'T', 'P leaves the installed current branch on the priority side (396.1)'),
    ('T2_endpoint_family', 'T', 'endpoint branch: Q_end (even =P), R_PO or a P/O, P/E_O splice in the fixed old/current family'),
    ('T3_conflict', 'T', 'P conflicts with alpha after the current replay'),
    ('T4_outside', 'T', 'zone exit: a P1 escape leaf, an admitted closure word leaving the zone, or a checked first-outside '
                        'production of the exhaustive all-root path boundary (legal_endpoint_rows.path_boundary)'),
    ('A_P_blocked', 'A', 'P conflicts with alpha after the actual (local-H) older replay'),
    ('A_current_complete_replay', 'A', 'actual stage: current word replays completely'),
    ('A_T3_conflict', 'A', 'actual stage: P conflicts after the actual current replay'),
    ('G_SIDE_FP', 'G', 'older word leaves the fork on the non-priority side of P'),
    ('G_old_replay_complete', 'G', 'F_O = E_O'),
    ('G_cell', 'G', 'COMPLETE_NESTED / COMPLETE_NON_NESTED / TRUNCATED'),
    ('G_astar_vs_k', 'G', 'global-last typed P/F_O contact a_* against the current cutoff k'),
    ('G_first_departure', 'G', 'first departure of P from the installed current branch'),
    ('G_last_departure', 'G', 'last departure of P from the installed current branch'),
    ('G_LATE', 'G', 'entry/exit pair of P on the old cutoff ray after a_*'),
    ('G_rho_k_meets_L_O', 'G', 'old native loop meets the current cutoff ray (or contains its midpoint)'),
    ('G_R2', 'G', 'every post-cutoff typed old contact has old index s > r_0'),
    ('G_truncation_side', 'G', 'sides of the retained endpoint and blocked request w.r.t. Gamma (U/V)'),
    ('G_postfork_bound', 'G', 'delta-1 >= K_O+1'),
]
KILL_GROUPS = ('R', 'T')
NOT_EVALUATED = ('NOT_REQUESTED', 'NOT_APPLICABLE')  # statuses summarize() leaves out of the kill decision
EXTENDED_CAPS = {'catalog_nodes': 200000, 'catalog_seconds': 20, 'catalog_words': 2000}


def _w(raw):
    return hosts._word(raw)


def _field(value, fires, status='MEASURED', **extra):
    return dict(extra, value=value, fires=fires, status=status)


def _same(S, A, B):
    return len(A) == len(B) and all(a[0] == b[0] and observe._type_equal(S, a[1], b[1]) for a, b in zip(A, B))


def _summary(c):
    if c is None:
        return None
    keep = ('leaf', 'reason', 'i', 'j', 'k', 'eps', 'Rplus_size', 'Splus_size', 'r', 'call_scope', 'period_bound') + ord2.GOOD_FIELDS
    out = {k: c.get(k) for k in keep if k in c}
    out.update(good=ord2.good(c), raw_class=hosts.classify_call(c), E_sha256=digest(c.get('E')))
    return out


def _pair(catalog, want):
    if want is None:
        return None
    hit = next((q for q in catalog or [] if (q['i'], q['j']) == (want['i'], want['j'])), None)
    return hit or {'i': want['i'], 'j': want['j'], 'delta': tuple(want['delta'])}


def _replay(S, E, alpha):
    r = replay_literal(S.physical_system, E, initial=alpha)
    if r['stop'] is not None and r['stop']['action'] == 'NO_LEGAL_ATTACHMENT':
        return None, None, r['stop']
    return r['retained_word'], r['assembly'], r['stop']


def calls_of(S, label, A, listed, designated, caps):
    """Listed-word and complete-local-H calls of A's designated pair and up to pair_cap alternatives."""
    long = len(A) > caps['long_word']
    catalog = engine.rep_pairs(S, A, S.m)[0]
    pair = _pair(catalog, designated)
    if pair is None and catalog:
        pair = sorted(catalog, key=lambda q: (q['j'], q['i']))[0]
    out = {'catalog_size': len(catalog), 'catalog_scope': 'ALL_LEMMA_5_8_PAIRS',
           'designated': None if pair is None else [pair['i'], pair['j']],
           'designated_in_catalog': None if catalog is None or pair is None else any((q['i'], q['j']) == (pair['i'], pair['j']) for q in catalog),
           'designated_lemma_5_8_fields': None if pair is None else observe.pair_fields(S, A, pair['i'], pair['j'])}
    if pair is None:
        return dict(out, status='UNSUPPLIED_NO_PAIR'), None, None, []
    listed_call, _ = history.lemma_510_bounded(S, listed, A, pair)
    local_call, log, added = history.call_at_complete_local_H(S, A, pair, listed, node_cap=caps['search_nodes'], seconds=caps['search_seconds'])
    out.update(listed=_summary(listed_call), local_H=_summary(local_call), local_H_log=log,
               local_H_added=[{'tiles': len(w), 'sha256': digest(w)} for w in added])
    alternatives = []
    for q in sorted(catalog or [], key=lambda q: (q['j'], q['i'])):
        if long or (q['i'], q['j']) == (pair['i'], pair['j']) or len(alternatives) >= caps['pair_cap']:
            continue
        c, _, _ = history.call_at_complete_local_H(S, A, q, listed, node_cap=caps['search_nodes'], seconds=caps['search_seconds'])
        alternatives.append({'pair': [q['i'], q['j']], 'call': _summary(c), 'certificate': c})
    out['alternatives'] = [{k: v for k, v in a.items() if k != 'certificate'} for a in alternatives]
    out['alternatives_scope'] = ('none: word longer than %d tiles' % caps['long_word'] if long else
                                 'first %d of %s pairs in (j,i) order' % (caps['pair_cap'], out['catalog_size']))
    return out, listed_call, local_call, alternatives


def build_stage(S, order, words, records, P_label='P'):
    """Replay the predecessors of P in printed order (SKIP rule) with the given records."""
    alpha = dict(S.seed); installed = {}; rows = []
    for label in order:
        if label == P_label:
            break
        c = records.get(label)
        if c is None or c.get('leaf') not in RECORD_LEAVES:
            rows.append({'word': label, 'action': 'NO_RECORD'}); continue
        if not observe._compatible(S, alpha, words[label]):
            rows.append({'word': label, 'action': 'SKIPPED_CONFLICT'}); continue
        F, after, stop = _replay(S, c['E'], alpha)
        if F is None:
            rows.append({'word': label, 'action': 'INVALID_REPLAY', 'stop': stop}); continue
        installed[label] = F; alpha = after
        rows.append({'word': label, 'action': 'REPLAY', 'retained': len(F), 'stored': len(c['E']), 'complete': len(F) == len(c['E'])})
    return alpha, installed, rows


def exhaustive_exit(S, caps):
    """All-root positive simple paths to death/first exit (temperature one, explicit box).

    A checked first-outside word is a production leaving the zone; a completed
    boundary with no exit certifies that none exists. Unsupported zones and caps
    are UNKNOWN, never a negative.
    """
    from .legal_endpoint_rows import path_boundary  # lazy: legal_endpoint_rows imports this module's caller
    b = path_boundary(S, node_cap=caps['exit_nodes'], seconds=caps['exit_seconds'])
    word = b.get('first_outside_word')
    return {'status': b['status'], 'exit': b['status'] == 'CHECKED_PATH_EXIT',
            'no_exit': b['status'] == 'COMPLETE_PATH_BOUNDARY_NO_EXIT',
            'nodes': (b.get('path_census') or {}).get('nodes'),
            'witness': None if not word else {'tiles': len(word), 'last': word[-1], 'word': word}}


def t4_field(outside, boundary):
    """T4 from the scoped witnesses plus the exhaustive boundary; no scoped negative is a clear."""
    value = {'scoped': outside, 'exhaustive_boundary': {k: v for k, v in boundary.items() if k != 'witness'},
             'exhaustive_witness': None if not boundary['witness'] else {k: boundary['witness'][k] for k in ('tiles', 'last')}}
    if outside or boundary['exit']:
        return _field(value, True, 'MEASURED')
    if boundary['no_exit']:
        return _field(value, False, 'MEASURED')
    return _field(value, None, 'UNKNOWN_EXHAUSTIVE_EXIT_' + boundary['status'])


def evaluate(model, caps=None, *, extended=False):
    caps = {**CAPS, **EXTENDED_CAPS, **(caps or {})}
    t0 = time.process_time()
    S = shift4_zs.system(model)
    words = {k: _w(v) for k, v in model['paths'].items()}
    O, P = words['O'], words['P']
    listed = list(words.values())
    pairs = model.get('designated_pairs') or {}
    F_, D = {}, {}
    rec = {'id': model['id'], 'scope': 'LOCAL-ONLY: ' + str(model.get('scope')), 'provenance': model.get('provenance'),
           'parameters': {'m': S.m, 'h': S.h, 'ell2': S.ell2, 'zone': model['zone'], 'types': len(S.types),
                          'words': {k: len(v) for k, v in words.items()}},
           'caps': caps, 'fields': F_, 'details': D}
    # ---- words and order
    D['native'] = {k: {'native': hosts.native_validation(S, A)['status'], 'first_h': observe._first_h_membership(S, A)['status'],
                       'in_zone': all(S.inbox(p) for p, t in A)} for k, A in words.items()}
    bad = [k for k in ('O', 'P') if D['native'][k]['native'] != 'MATCH' or D['native'][k]['first_h'] != 'MATCH']
    F_['R_native'] = _field(bad, bool(bad))
    try:
        order = [label for n, A, g in engine.order_H(S, [{'path': A} for A in words.values()])
                 for label in [list(words)[n]]]
    except (AssertionError, ValueError) as error:
        order = None; D['order_error'] = str(error)
    D['order'] = order
    fork = observe.aligned_geometric_fork(S, P, O)
    D['original_fork'] = fork
    premise_ok = order is not None and order.index('O') < order.index('P') and fork.get('common_selected_edge') is True
    F_['R_premise'] = _field({'order': order, 'common_selected_edge': fork.get('common_selected_edge')}, not premise_ok)
    # ---- calls (designated + alternatives) of every word that precedes or is P
    roles = {'O': 'old', 'P': 'current', 'W': 'hist'}
    calls, listed_calls, local_calls, alternatives = {}, {}, {}, {}
    # stage order: printed order, with O moved before P when the Case-3 premise fails (diagnostic stage)
    stage_order = list(order) if order else ['O', 'P']
    if stage_order.index('O') > stage_order.index('P'):
        stage_order.remove('O'); stage_order.insert(stage_order.index('P'), 'O')
    D['stage_order'] = stage_order; D['stage_order_forced'] = stage_order != order
    upto = stage_order[:stage_order.index('P') + 1]
    for label in upto:
        try:
            calls[label], listed_calls[label], local_calls[label], alternatives[label] = calls_of(
                S, label, words[label], listed, pairs.get(roles.get(label, label)), caps)
        except (AssertionError, ValueError, KeyError, IndexError, RecursionError) as error:
            calls[label] = {'status': 'ERROR', 'error': type(error).__name__ + ': ' + str(error)}
            listed_calls[label] = local_calls[label] = None; alternatives[label] = []
    D['calls'] = calls
    oldc, oldA = listed_calls.get('O'), local_calls.get('O')
    F_['R_old_record'] = _field(_summary(oldc), not (oldc is not None and ord2.good(oldc)))
    changes = oldc is not None and oldA is not None and (oldA.get('leaf') != oldc.get('leaf') or digest(oldA.get('E')) != digest(oldc.get('E')))
    old_scope = (oldA or {}).get('call_scope')
    F_['R_old_leaf_changes'] = _field({'listed': (oldc or {}).get('leaf'), 'local_H': (oldA or {}).get('leaf'), 'scope': old_scope},
                                      bool(changes) if changes or old_scope == 'COMPLETE_LOCAL_H' else None,
                                      'MEASURED' if changes or old_scope == 'COMPLETE_LOCAL_H' else 'UNKNOWN')
    curL, curA = listed_calls.get('P'), local_calls.get('P')
    cinfo = calls.get('P', {})
    pf = cinfo.get('designated_lemma_5_8_fields')
    F_['R_current_pair'] = _field({'pair': cinfo.get('designated'), 'first_failed_lemma_5_8_field': None if pf is None else pf['first_failed']},
                                  None if pf is None else pf['first_failed'] is not None, 'MEASURED' if pf is not None else 'UNSUPPLIED')
    cur_scope = (curA or {}).get('call_scope')
    cur_good = curA is not None and ord2.good(curA)
    F_['R_current_record'] = _field(_summary(curA), not cur_good if (cur_scope == 'COMPLETE_LOCAL_H' or not cur_good) else None,
                                    'MEASURED' if (cur_scope == 'COMPLETE_LOCAL_H' or not cur_good) else 'UNKNOWN')
    cchanges = curL is not None and curA is not None and (curA.get('leaf') != curL.get('leaf') or digest(curA.get('E')) != digest(curL.get('E')))
    F_['R_current_leaf_changes'] = _field({'listed': (curL or {}).get('leaf'), 'local_H': (curA or {}).get('leaf'), 'scope': cur_scope},
                                          bool(cchanges) if cchanges or cur_scope == 'COMPLETE_LOCAL_H' else None,
                                          'MEASURED' if cchanges or cur_scope == 'COMPLETE_LOCAL_H' else 'UNKNOWN')
    # ---- T4 from Conclusion-1 leaves of every evaluated call
    escapes = []
    for label in calls:
        for name, c in [('designated_local_H', local_calls.get(label))] + [('alt %s' % a['pair'], a['certificate']) for a in alternatives.get(label, [])]:
            if c is not None and hosts.classify_call(c).startswith('ESCAPE'):
                escapes.append({'word': label, 'call': name, 'class': hosts.classify_call(c), 'at': c.get('at')})
    D['conclusion1_leaves'] = escapes
    # ---- stage I
    records = {label: listed_calls.get(label) for label in upto if label != 'P'}
    stageI = stage_fields(S, words, stage_order, records, curA, caps, D, label='I')
    F_['R_P_blocked'] = _field(stageI.get('P_blocked'), stageI.get('P_blocked'))
    F_['R_current_complete_replay'] = _field(stageI.get('current_replay'), None if stageI.get('current_strict') is None else not stageI['current_strict'],
                                             'MEASURED' if stageI.get('current_strict') is not None else 'UNSUPPLIED')
    F_['R_prefork'] = stageI.get('prefork_field') or _field(stageI.get('prefork'), stageI.get('prefork'), 'MEASURED' if stageI.get('prefork') is not None else 'UNSUPPLIED')
    for name in ('R_history_order', 'T1_closure', 'T1_local_H', 'T1_lens', 'T1_period_shift', 'T1_post_fork', 'T2_old_family', 'T2_current_family', 'T2_priority_departure', 'T2_endpoint_family', 'T3_conflict'):
        F_[name] = stageI['fields'][name]
    F_['R_history_least'] = _field(None, None, 'NOT_REQUESTED')
    outside = [e for e in escapes if e['class'] == 'ESCAPE_P1'] + stageI.get('closure_outside', [])
    D['exhaustive_exit'] = exhaustive_exit(S, caps)
    F_['T4_outside'] = t4_field(outside, D['exhaustive_exit'])
    for name, value in stageI['geometry'].items():
        F_[name] = value
    # ---- stage A (actual older call over complete local H)
    if changes and oldA is not None:
        recA = dict(records, O=oldA)
        stageA = stage_fields(S, words, stage_order, recA, curA, caps, D, label='A', light=True)
        F_['A_P_blocked'] = _field(stageA.get('P_blocked'), stageA.get('P_blocked'))
        F_['A_current_complete_replay'] = _field(stageA.get('current_replay'), None if stageA.get('current_strict') is None else not stageA['current_strict'],
                                                 'MEASURED' if stageA.get('current_strict') is not None else 'UNSUPPLIED')
        F_['A_T3_conflict'] = stageA['fields']['T3_conflict']
    else:
        same = 'MEASURED' if old_scope == 'COMPLETE_LOCAL_H' else 'UNKNOWN'
        F_['A_P_blocked'] = _field('same as stage I', F_['R_P_blocked']['fires'], same)
        F_['A_current_complete_replay'] = _field('same as stage I', F_['R_current_complete_replay']['fires'], same)
        F_['A_T3_conflict'] = _field('same as stage I', F_['T3_conflict']['fires'], same)
    if extended:
        extend(model, S, words, stage_order, records, curA, caps, D, F_, rec)
    rec['cpu_seconds'] = round(time.process_time() - t0, 2)
    rec['kill'] = summarize(F_)
    return rec


# ---------- extended: complete local catalog, least-word check, both chronologies ----------
def least_field(S, census, indices, stages):
    """R_history_least over (label, alpha at its stage, word) triples; UNKNOWN is not a clear."""
    checks = {lab: history.least_compatible_check(S, census, indices, alpha, W) for lab, alpha, W in stages}
    bad = [lab for lab, c in checks.items() if c['status'] in ('NOT_LEAST', 'NOT_IN_CATALOG')]
    unknown = [lab for lab, c in checks.items() if c['status'] == 'UNKNOWN_CAP']
    return _field(checks, True if bad else (None if unknown else False), 'UNKNOWN' if unknown and not bad else 'MEASURED',
                  cap={'nodes': (census.get('caps') or {}).get('nodes'), 'cpu_seconds': (census.get('caps') or {}).get('cpu_seconds'),
                       'words': (census.get('caps') or {}).get('words'), 'catalog_status': census.get('status'),
                       'catalog_nodes_used': census.get('nodes')})


def designated_catalog(S, catalog, words, certificates):
    """Copy of an actual_history catalog whose fixed calls for the named words are the designated ones.

    Unnamed words keep the catalog's operational first-(j,i) call.
    """
    key = lambda w: tuple((tuple(p), tuple(S.types[t][d] for d in 'NESW')) for p, t in w)
    named = {key(W): lab for lab, W in words.items()}
    cw = [_w(r['path']) for r in catalog['census']['words']]
    calls = []
    for c in catalog['fixed_calls']:
        lab = named.get(key(cw[c['catalog_index']]))
        cert = certificates.get(lab) if lab is not None else None
        calls.append(dict(c, certificate=cert, designated_for=lab) if cert is not None else dict(c))
    return dict(catalog, fixed_calls=calls)


def schedule_stages(S, catalog, chronology, words):
    """From an actual_history.replay_fixed_catalog result, the stages of the named words.

    alpha before rank r is the seed plus every retained word replayed at a rank < r.
    Returns {label: {'rank', 'alpha', 'installed', 'rows'}} for named words whose rank was visited.
    """
    key = lambda w: tuple((tuple(p), tuple(S.types[t][d] for d in 'NESW')) for p, t in w)
    named = {key(W): lab for lab, W in words.items()}
    alpha = dict(S.seed); installed = {}; rows = []; out = {}
    for step in chronology['steps']:
        lab = named.get(key(_w(step['word'])))
        if lab is not None:
            out[lab] = {'rank': step['rank'], 'alpha': dict(alpha), 'installed': dict(installed), 'rows': list(rows)}
        rows.append({'word': lab or step['history_id'], 'action': step['action'], 'retained': step.get('retained_tiles'),
                     'stored': step.get('stored_tiles'), 'complete': None if step.get('stored_tiles') is None else step['retained_tiles'] == step['stored_tiles']})
        if step['action'] == 'REPLAY':
            for p, t in step['retained_word']:
                alpha[tuple(p)] = t
            if lab is not None:
                installed[lab] = _w(step['retained_word'])
    return out


def stage_certificates(S, catalog, words):
    """The fixed call (certificate or None) that a catalog assigns to each named word."""
    key = lambda w: tuple((tuple(p), tuple(S.types[t][d] for d in 'NESW')) for p, t in w)
    named = {key(W): lab for lab, W in words.items()}
    cw = [_w(r['path']) for r in catalog['census']['words']]
    out = {}
    for c in catalog['fixed_calls']:
        lab = named.get(key(cw[c['catalog_index']]))
        if lab is not None:
            cert = c['certificate']
            out[lab] = cert if cert is None or 'E' not in cert else dict(cert, E=_w(cert['E']))
    return out


def no_rep_census(S, catalog, words):
    """Catalog words without any Lemma 5.8 pair (hence without a call), with their printed ranks and P's rank."""
    key = lambda w: tuple((tuple(p), tuple(S.types[t][d] for d in 'NESW')) for p, t in w)
    cw = [_w(r['path']) for r in catalog['census']['words']]
    rank = {i: n for n, i in enumerate(catalog['order']['indices'])}
    pkey = key(words['P'])
    p_rank = next((rank[i] for i, w in enumerate(cw) if key(w) == pkey), None)
    ranks = sorted(rank[c['catalog_index']] for c in catalog['fixed_calls'] if c['REP_count'] == 0)
    named = {key(W): lab for lab, W in words.items()}
    return {'count': len(ranks), 'of': len(catalog['fixed_calls']), 'ranks': ranks, 'P_rank': p_rank,
            'before_P': [r for r in ranks if p_rank is not None and r < p_rank],
            'named_without_pair': sorted(lab for i, w in enumerate(cw) for lab in [named.get(key(w))]
                                         if lab is not None and rank.get(i) in ranks)}


def extend(model, S, words, stage_order, records, curA, caps, D, F_, rec):
    """Complete local catalog (actual_history), R_history_least, and both chronologies over it."""
    from . import actual_history  # lazy: its import hashes the sim tree
    cat = actual_history.census_control(model, node_cap=caps['catalog_nodes'], seconds=caps['catalog_seconds'], max_words=caps['catalog_words'])
    census = cat.get('census') or {'status': cat['status']}
    indices = (cat.get('order') or {}).get('indices')
    D['catalog'] = {'status': cat['status'], 'census_status': census.get('status'), 'words': census.get('word_count'),
                    'nodes': census.get('nodes'), 'caps': census.get('caps'), 'named_ranks': cat.get('named_ranks'),
                    'order_status': (cat.get('order') or {}).get('status')}
    # stage I (listed words, SKIP): every installed historical word and P at its own stage
    stage_rows = D.get('stage_I', {}).get('history', [])
    replayed = [r['word'] for r in stage_rows if r['action'] == 'REPLAY']
    stagesI = [(lab, build_stage(S, stage_order, words, records, P_label=lab)[0], words[lab]) for lab in replayed]
    F_['R_history_least'] = least_field(S, census, indices, stagesI)
    alphaP = build_stage(S, stage_order, words, records)[0]
    pI = history.least_compatible_check(S, census, indices, alphaP, words['P'])
    D['P_least_stage_I'] = pI
    if pI['status'] == 'NOT_LEAST' and F_['T1_local_H']['fires'] is not True:
        F_['T1_local_H'] = dict(F_['T1_local_H'], fires=True, status='MEASURED', catalog_witness=pI)
    if 'fixed_calls' not in cat or indices is None:
        rec['schedules'] = {'status': 'UNSUPPLIED_' + cat['status']}
        return
    # Named words with a designated pair carry that call; without one (canonical host) the catalog's own
    # first-(j,i) call over complete local H is kept. With every named word designated this is unchanged.
    designated = model.get('designated_pairs') or {}
    roles = {'O': 'old', 'P': 'current', 'W': 'hist'}
    certs = {lab: records.get(lab) for lab in records if designated.get(roles.get(lab, lab))}
    if designated.get('current'):
        certs['P'] = curA
    dcat = designated_catalog(S, cat, words, certs)
    used = stage_certificates(S, dcat, words)
    D['catalog']['no_rep'] = no_rep_census(S, cat, words)
    rec['schedules'] = {'catalog_status': cat['status'], 'fixed_call_rule': 'designated calls for named words; first raw (j,i) call for the others',
                        'operational_first_ji': {}}
    for name, skip in (('ledger_SKIP', True), ('source_every_E', False)):
        op = actual_history.replay_fixed_catalog(model, cat, skip=skip)
        rec['schedules']['operational_first_ji'][name] = {'status': op['status'], 'steps': [
            {'rank': s['rank'], 'named': s['named_words'], 'action': s['action'], 'pair': None if s['pair'] is None else [s['pair']['i'], s['pair']['j']],
             'retained': s.get('retained_tiles'), 'stored': s.get('stored_tiles')} for s in op['steps']]}
        chron = actual_history.replay_fixed_catalog(model, dcat, skip=skip)
        stages = schedule_stages(S, dcat, chron, words)
        out = {'chronology_status': chron['status'], 'history': None, 'fields': {}}
        rec['schedules'][name] = out
        if 'P' not in stages or 'O' not in stages:
            out['stage_status'] = 'P_STAGE_NOT_REACHED' if 'P' not in stages else 'O_RANK_NOT_REACHED'
            out['kill'] = {'endpoint_stage': False, 'survivor': False}
            continue
        st = stages['P']; out['history'] = st['rows']
        out['stage_status'] = 'NO_F_O' if 'O' not in st['installed'] else 'O_RECORD_INSTALLED'
        Dsub = {}
        recs_s = {lab: c for lab, c in used.items() if lab != 'P'}
        out['calls'] = {lab: _summary(c) for lab, c in used.items()}
        sf = stage_fields(S, words, stage_order, recs_s, used.get('P'), caps, Dsub, label=name,
                          prebuilt={'P': (st['alpha'], st['installed'], st['rows']), 'O': stages['O']['alpha']})
        fl = out['fields']
        for n in ('R_native', 'R_premise', 'R_old_record', 'R_old_leaf_changes', 'R_current_pair', 'R_current_record', 'R_current_leaf_changes'):
            fl[n] = F_[n]
        for n, lab in (('R_old_record', 'O'), ('R_current_record', 'P')):   # the calls this chronology replays
            c = used.get(lab)
            fl[n] = _field(_summary(c), not (c is not None and ord2.good(c)), schedule_call=True)
        fl['R_P_blocked'] = _field(sf.get('P_blocked'), sf.get('P_blocked'))
        fl['R_current_complete_replay'] = _field(sf.get('current_replay'), None if sf.get('current_strict') is None else not sf['current_strict'],
                                                 'MEASURED' if sf.get('current_strict') is not None else 'UNSUPPLIED')
        fl['R_prefork'] = sf.get('prefork_field') or _field(sf.get('prefork'), sf.get('prefork'), 'MEASURED' if sf.get('prefork') is not None else 'UNSUPPLIED')
        hist = [(lab, stages[lab]['alpha'], words[lab]) for lab in words if lab != 'P' and lab in stages and lab in st['installed']]
        fl['R_history_least'] = least_field(S, census, indices, hist)
        fl.update(sf['fields'])
        pS = history.least_compatible_check(S, census, indices, st['alpha'], words['P'])
        out['P_least'] = pS
        if pS['status'] == 'NOT_LEAST' and fl['T1_local_H']['fires'] is not True:
            fl['T1_local_H'] = dict(fl['T1_local_H'], fires=True, status='MEASURED', catalog_witness=pS)
        fl['T4_outside'] = t4_field(sf.get('closure_outside', []), D['exhaustive_exit'])
        fl.update(sf['geometry'])
        out['details'] = {k: v for k, v in Dsub.get('stage_' + name, {}).items() if k != 'history'}
        k = summarize(fl)
        k['endpoint_stage'] = out['stage_status'] == 'O_RECORD_INSTALLED' and (Dsub.get('stage_' + name, {}).get('fork') or {}).get('status') == 'EXHAUSTION_OR_IDENTICAL'
        k['survivor'] = k['survivor_stage_I'] is True and out['stage_status'] == 'O_RECORD_INSTALLED'
        out['kill'] = k


def stage_fields(S, words, order, records, cur, caps, D, *, label, light=False, prebuilt=None):
    """Stage geometry and terminals for one choice of predecessor records and current call.

    prebuilt, when given, supplies {'P': (alpha, installed, rows), 'O': alpha before O}
    from another chronology (schedule_stages) instead of build_stage's SKIP replay.
    """
    out = {'fields': {}, 'geometry': {}}; f = out['fields']; geo = out['geometry']
    det = D.setdefault('stage_' + label, {})
    O, P = words['O'], words['P']
    alpha, installed, rows = prebuilt['P'] if prebuilt else build_stage(S, order, words, records)
    det['history'] = rows
    out['P_blocked'] = not observe._compatible(S, alpha, P)
    det['P_first_conflict'] = next(({'P_index': n, 'position': p, 'P_type': t, 'owner_type': alpha[p]}
                                    for n, (p, t) in enumerate(P) if p in alpha and not observe._type_equal(S, t, alpha[p])), None)
    F_O = installed.get('O'); oc = records.get('O')
    unsupplied = _field(None, None, 'UNSUPPLIED')
    for name in ('R_history_order', 'T1_closure', 'T1_local_H', 'T1_lens', 'T1_period_shift', 'T1_post_fork', 'T2_old_family', 'T2_current_family', 'T2_priority_departure', 'T3_conflict'):
        f[name] = unsupplied
    # current replay
    E_P = F_P = None; u = None
    if cur is not None and cur.get('leaf') in RECORD_LEAVES:
        E_P = cur['E']; F_P, after, stop = _replay(S, E_P, alpha)
        if F_P is not None:
            u = len(F_P)
            out['current_strict'] = u < len(E_P)
            out['current_replay'] = {'stored': len(E_P), 'retained': u, 'stop': stop}
            conflict = not observe._compatible(S, after, P)
            f['T3_conflict'] = _field(det.get('P_first_conflict') if out['P_blocked'] else None, conflict)
        else:
            out['current_replay'] = {'status': 'INVALID_REPLAY', 'stop': stop}
    if light:
        return out
    # ---- terminals over the generated closure
    fork = observe.aligned_geometric_fork(S, P, F_O) if F_O else {'status': 'UNSUPPLIED_NO_F_O'}
    det['fork'] = fork
    delta = fork.get('delta')
    k = cur.get('k') if cur is not None and cur.get('leaf') in RECORD_LEAVES else None
    out['prefork'] = None if k is None or delta is None else k < delta - 1
    longest = max(len(A) for A in words.values())
    prefixes = {'F_' + lab: F for lab, F in installed.items() if F}
    if F_P:
        prefixes['F_P'] = F_P
    named = {'P': P}
    if F_O:
        named['F_O'] = F_O
    named['O'] = O
    if F_P:
        named['F_P'] = F_P
    for lab, F in installed.items():
        if lab != 'O':
            named['history:' + lab] = F
    if oc is not None and oc.get('delta'):
        dx, dy = oc['delta']
        named['shift:P-Delta_O'] = [((p[0] - dx, p[1] - dy), t) for p, t in P]
    if longest > caps['closure_long_word']:
        closed = {'status': 'UNKNOWN', 'cap_reason': 'SKIPPED_LONG_WORD', 'words': {}, 'word_count': None}
    else:
        try:
            closed = splice_closure.close(S, {lab: A for lab, A in words.items()}, prefixes=prefixes, word_cap=caps['closure_words'],
                                          round_cap=caps['closure_rounds'], seconds=caps['closure_seconds'])
        except ValueError as error:
            closed = {'status': 'UNSUPPLIED', 'reason': str(error), 'words': {}, 'word_count': None}
    det['closure'] = {k: closed.get(k) for k in ('status', 'cap_reason', 'word_count', 'reason')}
    cw = {lab: _w(w) for lab, w in closed.get('words', {}).items()}
    t1, fam_old, fam_cur, outside = [], [], [], []
    gO = engine.ell_glue(O, S.ell2); gP = engine.ell_glue(P, S.ell2)
    for lab, W in cw.items():
        if _same(S, W, P):
            continue
        if not all(S.inbox(p) for p, t in W):
            outside.append({'word': lab, 'tiles': len(W), 'derivation': (closed['derivations'].get(lab) or {}).get('first_derivation')})
            continue
        if oc is not None and oc.get('leaf') in RECORD_LEAVES and engine.candidate_family(S, [W], oc['E'], oc['z'], oc['k'], gO, oc['eps'])[0]:
            fam_old.append(lab)
        if E_P is not None and engine.candidate_family(S, [W], E_P, cur['z'], cur['k'], gP, cur['eps'])[0]:
            fam_cur.append(lab)
        try:
            before = [n for n, A, g in engine.order_H(S, [{'path': W}, {'path': P}])][0] == 0
        except (AssertionError, ValueError):
            before = None
        if before and observe._compatible(S, alpha, W):
            pieces = splice_closure.word_pieces(S, W, named)
            listed_label = next((l for l, A in words.items() if _same(S, A, W)), None)
            t1.append({'word': lab, 'tiles': len(W), 'listed': listed_label,
                       'first_difference': next((n for n in range(min(len(W), len(P))) if not _same(S, [W[n]], [P[n]])), None),
                       'pieces': [list(x) for x in pieces],
                       'form': 'LISTED_PREDECESSOR' if listed_label else splice_closure.splice_form(pieces, (delta or 1) - 1)})
    closure_ok = closed.get('status') in ('COMPLETE', 'UNKNOWN') and closed.get('word_count') is not None
    st = 'MEASURED' if closed.get('status') == 'COMPLETE' else 'UNKNOWN'
    f['T2_endpoint_family'] = _field(None, None, 'NOT_APPLICABLE')
    f['T1_closure'] = _field(t1, True if t1 else (False if st == 'MEASURED' else None), 'MEASURED' if t1 else st)
    f['T2_old_family'] = _field(fam_old, True if fam_old else (False if st == 'MEASURED' else None), 'MEASURED' if fam_old else st)
    f['T2_current_family'] = _field(fam_cur, True if fam_cur else (False if st == 'MEASURED' and E_P is not None else None),
                                    'MEASURED' if fam_cur else (st if E_P is not None else 'UNSUPPLIED'))
    out['closure_outside'] = outside
    det['closure_words'] = {lab: {'tiles': len(W), 'derivation': {q: (closed['derivations'].get(lab) or {}).get('first_derivation', {}).get(q)
                                                               for q in ('operator', 'left', 'right', 'left_index', 'right_index')}}
                            for lab, W in cw.items()}
    status, W, stats = history.earlier_compatible_word(S, P, alpha, node_cap=caps['search_nodes'], seconds=caps['search_seconds'])
    t1w = None
    if W is not None:
        pieces = splice_closure.word_pieces(S, W, named)
        t1w = {'tiles': len(W), 'first_difference': stats.get('first_difference'), 'pieces': [list(x) for x in pieces],
               'form': splice_closure.splice_form(pieces, (delta or 1) - 1), 'order_H_W_first': stats.get('order_H_W_first'),
               'checks': {'native': hosts.native_validation(S, W)['status'], 'first_h': observe._first_h_membership(S, W)['status'],
                          'in_zone': all(S.inbox(p) for p, t in W), 'compatible_alpha': observe._compatible(S, alpha, W)},
               'word_sha256': digest(W)}
    f['T1_local_H'] = _field(t1w,
                             True if status == 'FOUND' and stats.get('order_H_W_first') else (False if status == 'EXHAUSTED' else None),
                             'MEASURED' if status in ('FOUND', 'EXHAUSTED') else 'UNKNOWN', nodes=stats['nodes'])
    if F_O and delta is not None:
        contacts = observe.typed_contacts(S, P, F_O, delta)
        lenses = splice_closure.two_contact_lenses(S, P, F_O, contacts, alpha) if len(contacts) <= 60 else None
        good = [l for l in lenses or [] if l.get('admitted') and l.get('compatible') and l.get('precedes_P') and l.get('in_zone')]
        f['T1_lens'] = _field({'lenses': lenses, 'terminal': good}, bool(good) if lenses is not None else None,
                              'MEASURED' if lenses is not None else 'UNKNOWN')
    # period-shift shortcuts (405 form) for the old and current displacements and small multiples
    shifts = {}
    for role, c in (('old', oc), ('current', cur)):
        if c is not None and c.get('delta'):
            for n in (1, 2, 3):
                shifts.setdefault((n * c['delta'][0], n * c['delta'][1]), '%s x%d' % (role, n))
    hits, seams, ps_capped = [], 0, False
    for D_, name in shifts.items():
        found, first, capped = splice_closure.period_shift_splices(S, P, D_, start=fork.get('p') or 0,
                                                                   seconds=caps['search_seconds'] / len(shifts))
        seams += first; ps_capped |= capped
        for w in found:
            W = w['word']
            if _same(S, W, P) or not w['in_zone'] or not observe._compatible(S, alpha, W):
                continue
            try:
                if [n for n, A, g in engine.order_H(S, [{'path': W}, {'path': P}])][0] != 0:
                    continue
            except (AssertionError, ValueError):
                continue
            hits.append({'shift': list(D_), 'shift_name': name, 'first_seam': w['first_seam'], 'second_seam': w['second_seam'],
                         'tiles': len(W), 'first_difference': next((n for n in range(min(len(W), len(P))) if not _same(S, [W[n]], [P[n]])), None),
                         'word_sha256': digest(W)})
    f['T1_period_shift'] = _field({'terminal': hits[:12], 'count': len(hits), 'first_seams_tested': seams, 'capped': ps_capped,
                                   'shifts': {str(list(k)): v for k, v in shifts.items()}},
                                  True if hits else (None if ps_capped else False), 'UNKNOWN' if ps_capped and not hits else 'MEASURED')
    # ---- fork-relative T1 and the history order of O
    if delta is not None:
        post = []
        post += [('closure', w['word'], w['first_difference']) for w in t1 if w['first_difference'] is not None and w['first_difference'] >= delta]
        post += [('period_shift', w['word_sha256'], w['first_difference']) for w in hits if w['first_difference'] is not None and w['first_difference'] >= delta]
        post += [('lens', [l['a'], l['b']], l['a'] + 1) for l in (f['T1_lens']['value'] or {}).get('terminal', [])] if f['T1_lens']['status'] == 'MEASURED' else []
        if t1w is not None and status == 'FOUND' and stats.get('order_H_W_first') and t1w['first_difference'] >= delta:
            post.append(('local_H', t1w['word_sha256'], t1w['first_difference']))
        pst, pW, pstats = history.earlier_compatible_word(S, P, alpha, node_cap=caps['search_nodes'], seconds=caps['search_seconds'],
                                                          t_range=range(delta, len(P)))
        if pst == 'FOUND' and pstats.get('order_H_W_first'):
            pp = splice_closure.word_pieces(S, pW, named)
            post.append(('local_H_post_fork', digest(pW), pstats['first_difference'], splice_closure.splice_form(pp, delta - 1), [list(x) for x in pp]))
        resolved = bool(post) or pst == 'EXHAUSTED'
        f['T1_post_fork'] = _field({'words': post, 'post_fork_search': pst, 'nodes': pstats['nodes'], 'delta': delta},
                                   True if post else (False if resolved else None), 'MEASURED' if resolved else 'UNKNOWN')
    if 'O' in order and 'P' in order:
        beforeO = prebuilt['O'] if prebuilt else build_stage(S, order, words, records, P_label='O')[0]
        hst, hW, hstats = history.earlier_compatible_word(S, O, beforeO, node_cap=caps['search_nodes'], seconds=caps['search_seconds'])
        f['R_history_order'] = _field(None if hW is None else {'tiles': len(hW), 'first_difference': hstats['first_difference'],
                                                              'order_H_W_first': hstats.get('order_H_W_first')},
                                      True if hst == 'FOUND' and hstats.get('order_H_W_first') else (False if hst == 'EXHAUSTED' else None),
                                      'MEASURED' if hst in ('FOUND', 'EXHAUSTED') else 'UNKNOWN', nodes=hstats['nodes'])
    # ---- endpoint branch (no fork index): CASE3-PAPER-PROOF section 7 objects replace delta
    if F_O and oc is not None and oc.get('leaf') in RECORD_LEAVES and fork.get('status') == 'EXHAUSTION_OR_IDENTICAL':
        ep = endpoint_branch.endpoint_fields(S, P, O, F_O, oc, cur, F_P, alpha,
                                             node_cap=caps['search_nodes'], seconds=caps['search_seconds'])
        det['endpoint'] = None if ep is None else {'objects': ep['objects'], 'words': ep['words'], 'words_capped': ep['words_capped']}
        if ep is not None:
            for name in ('T1_lens', 'T1_post_fork', 'T2_priority_departure', 'T2_endpoint_family'):
                f[name] = ep['fields'][name]
            out['prefork_field'] = ep['fields']['R_prefork']
    # ---- geometry
    geometry(S, P, O, F_O, oc, cur, E_P, u, fork, f, geo, det)
    return out


def geometry(S, P, O, F_O, oc, cur, E_P, u, fork, f, geo, det):
    G = lambda value, fires=None, status='MEASURED': _field(value, fires, status)
    for name in ('G_SIDE_FP', 'G_old_replay_complete', 'G_cell', 'G_astar_vs_k', 'G_first_departure', 'G_last_departure',
                 'G_LATE', 'G_rho_k_meets_L_O', 'G_R2', 'G_truncation_side', 'G_postfork_bound'):
        geo[name] = G(None, None, 'UNSUPPLIED')
    if not F_O or oc is None or fork.get('delta') is None:
        return
    delta, p, eps = fork['delta'], fork['p'], fork['eps']
    geo['G_SIDE_FP'] = G(fork.get('SIDE_FP'), fork.get('SIDE_FP'))
    complete = len(F_O) == len(oc['E'])
    geo['G_old_replay_complete'] = G(complete, complete)
    K_O = p + (oc['k'] - fork['f'])
    geo['G_postfork_bound'] = G({'delta-1': delta - 1, 'K_O+1': K_O + 1}, delta - 1 >= K_O + 1)
    allc = observe.typed_contacts(S, P, F_O, 0)
    a_star = max(allc) if allc else None
    post = observe.typed_contacts(S, P, F_O, delta)
    r0 = post[0] if post else None
    det['contacts'] = {'global_last': a_star, 'postfork': post[:40], 'first_exit': r0}
    k = cur.get('k') if cur is not None and cur.get('leaf') in RECORD_LEAVES else None
    if k is not None and a_star is not None:
        geo['G_astar_vs_k'] = G({'a_star': a_star[0], 'k': k}, None)
        geo['G_astar_vs_k']['value']['relation'] = '<' if a_star[0] < k else '=' if a_star[0] == k else '>'
    if E_P is not None and u is not None and k is not None:
        dep = observe.branch_departures(S, P, E_P, k, u, cur['z'], cur['eps'])
        det['branch_departures'] = dep
        geo['G_first_departure'] = G(dep['first'].get('kind'))
        geo['G_last_departure'] = G(dep['last'].get('kind'))
        prio = [x for x in ('first', 'last') if dep[x].get('kind') == 'PRIORITY']
        f['T2_priority_departure'] = _field(prio, bool(prio))
    if oc.get('leaf') in RECORD_LEAVES and a_star is not None:
        kO = oc['k']
        oc2 = (oc['E'][kO][0][0] + oc['E'][kO + 1][0][0], oc['E'][kO][0][1])
        rays = observe.old_ray_crossings(P, oc2[0], oc2[1], a_star[0], eps)
        geo['G_LATE'] = G(rays['late_pairs'], rays['LATE'])
        det['old_ray'] = rays
    loop = observe.native_loop(oc['E'], oc['z'], oc.get('j', oc['k'])) if oc.get('leaf') == 'P4' else None
    det['old_loop'] = None if loop is None else {k_: v for k_, v in loop.items() if k_ != 'vertices'}
    if not complete:
        geo['G_cell'] = G('TRUNCATED')
        if k is not None and k + 1 < len(P) and len(F_O) < len(oc['E']):
            x, b = F_O[-1][0], oc['E'][len(F_O)][0]
            sides = observe.visibility_line_sides(P, p, k, [x, b])
            geo['G_truncation_side'] = G({'retained_endpoint': sides['sides'][0], 'blocked_request': sides['sides'][1],
                                          'status': sides['status']}, None, 'MEASURED' if sides['status'] == 'MEASURED' else 'UNSUPPLIED')
    elif loop is not None and loop['simple'] and loop['native']:
        V = loop['vertices']
        if a_star is not None:
            seg = [P[n][0] for n in range(delta - 1, a_star[0] + 1)]
            nested = all(observe.point_in_closed_curve(V, q) != 'OUTSIDE' for q in seg)
            geo['G_cell'] = G('COMPLETE_NESTED' if nested else 'COMPLETE_NON_NESTED')
        if k is not None and k + 1 < len(P):
            ck2, yk = P[k][0][0] + P[k + 1][0][0], P[k][0][1]
            hits = observe.loop_edges_on_south_ray(V, ck2, yk)
            mid = observe.point_in_closed_curve(V, (ck2 / 2, yk))
            geo['G_rho_k_meets_L_O'] = G({'loop_edges_on_rho_k': hits, 'cutoff_midpoint': mid}, bool(hits) or mid == 'INSIDE')
            if r0 is not None:
                later = [(b, s) for b, s in observe.typed_contacts(S, P, F_O, k + 1)]
                geo['G_R2'] = G({'r_0': r0[1], 'post_cutoff_old_indices': [s for b, s in later]}, all(s > r0[1] for b, s in later))
    else:
        geo['G_cell'] = G('COMPLETE_NO_NATIVE_LOOP')


def summarize(fields):
    fired = [n for n, g, d in FIELDS if g in KILL_GROUPS and fields.get(n, {}).get('fires') is True]
    unknown = [n for n, g, d in FIELDS if g in KILL_GROUPS and fields.get(n, {}).get('fires') is None
               and fields.get(n, {}).get('status') not in NOT_EVALUATED]
    actual = [n for n, g, d in FIELDS if g == 'A' and fields.get(n, {}).get('fires') is True]
    return {'fired': fired, 'unknown_or_unsupplied': unknown, 'actual_stage_fired': actual,
            'survivor_stage_I': None if unknown and not fired else not fired,
            'cell': (fields.get('G_cell') or {}).get('value')}


# ---------- matrix ----------
def matrix(records):
    names = [n for n, g, d in FIELDS]
    rows = []
    for r in records:
        rows.append({'id': r['id'], 'cell': r['kill']['cell'], 'cpu_seconds': r.get('cpu_seconds'),
                     'fires': {n: r['fields'].get(n, {}).get('fires') for n in names},
                     'status': {n: r['fields'].get(n, {}).get('status') for n in names},
                     'kill': r['kill']})
    kills = [n for n, g, d in FIELDS if g in KILL_GROUPS]
    out = {'fields': [{'name': n, 'group': g, 'meaning': d} for n, g, d in FIELDS], 'rows': rows}
    cells = {}
    for row in rows:
        cells.setdefault(row['cell'] or 'UNSUPPLIED', []).append(row)
    def universal(subset):
        return [n for n in kills if subset and all(row['fires'][n] is True for row in subset)]
    out['universal_fields'] = {'all_hosts': universal(rows), 'by_cell': {c: universal(v) for c, v in cells.items()},
                               'terminal_only_all_hosts': [n for n in universal(rows) if n.startswith('T')]}
    out['field_counts'] = {n: {'fires': sum(row['fires'][n] is True for row in rows), 'clear': sum(row['fires'][n] is False for row in rows),
                               'unknown': sum(row['fires'][n] is None for row in rows)} for n in names}
    for row, r in zip(rows, records):
        forms = sorted({w['form'] for w in (r['fields'].get('T1_closure', {}).get('value') or [])} |
                       ({r['fields']['T1_local_H']['value']['form']} if r['fields'].get('T1_local_H', {}).get('fires') else set()))
        row['T1_forms'] = forms
    realized = [row for row in rows if all(row['fires'][n] is False for n, g, d in FIELDS if g == 'R')]
    designed = [row for row in rows if all(row['fires'][n] is False for n, g, d in FIELDS if g == 'R' and n != 'R_history_order')]
    out['strata'] = {}
    for name, subset in (('all_hosts', rows), ('realized_stage', realized), ('designed_stage_ignoring_history_order', designed)):
        cells_ = {}
        for row in subset:
            cells_.setdefault(row['cell'] or 'UNSUPPLIED', []).append(row)
        out['strata'][name] = {'hosts': [row['id'] for row in subset],
                               'universal': universal(subset), 'universal_by_cell': {c: universal(v) for c, v in cells_.items()},
                               'minimum_cover': minimum_cover(subset, kills),
                               'minimum_terminal_cover': minimum_cover(subset, [n for n in kills if n.startswith('T')]),
                               'T1_form_counts': {f_: sum(f_ in row['T1_forms'] for row in subset) for f_ in sorted({f_ for row in subset for f_ in row['T1_forms']})},
                               'field_counts': {n: {'fires': sum(row['fires'][n] is True for row in subset), 'clear': sum(row['fires'][n] is False for row in subset),
                                                    'unknown': sum(row['fires'][n] is None for row in subset)} for n in names}}
    out['minimum_cover'] = minimum_cover(rows, kills)
    out['minimum_terminal_cover'] = minimum_cover(rows, [n for n in kills if n.startswith('T')])
    out['survivors'] = [row['id'] for row in rows if row['kill']['survivor_stage_I'] is True]
    out['unresolved'] = [row['id'] for row in rows if row['kill']['survivor_stage_I'] is None]
    return out


def minimum_cover(rows, names):
    """Smallest set of fields such that every host has at least one of them firing (exact, by size)."""
    hosts_ = [row for row in rows if any(row['fires'][n] is True for n in names)]
    uncovered = [row['id'] for row in rows if not any(row['fires'][n] is True for n in names)]
    for size in range(1, len(names) + 1):
        found = [list(c) for c in itertools.combinations(names, size)
                 if all(any(row['fires'][n] is True for n in c) for row in hosts_)]
        if found:
            return {'size': size, 'covers': found[:20], 'cover_count': len(found), 'hosts_without_any_kill': uncovered}
    return {'size': None, 'covers': [], 'hosts_without_any_kill': uncovered}


def table(mx):
    names = [f['name'] for f in mx['fields']]
    short = lambda v: 'X' if v is True else '.' if v is False else '?'
    lines = ['| host | cell | ' + ' | '.join(names) + ' | T1 forms |', '|' + '---|' * (len(names) + 3)]
    for row in mx['rows']:
        lines.append('| %s | %s | ' % (row['id'], row['cell']) + ' | '.join(short(row['fires'][n]) for n in names)
                     + ' | %s |' % ', '.join(row.get('T1_forms', [])))
    return '\n'.join(lines) + '\n'


def t4_reevaluation(path, caps=None):
    """Saved receipt (gzip or JSON) -> its saved T4/kill fields beside the exhaustive-boundary T4.

    The saved scoped T4 value is kept; only the exhaustive all-root box boundary is
    recomputed on the saved model. No catalog, call or chronology is regenerated.
    """
    import gzip, hashlib
    raw = Path(path).read_bytes(); raw = gzip.decompress(raw) if str(path).endswith('.gz') else raw
    r = json.loads(raw)['result']
    r = r.get('endpoint_audit', r) if 'catalog' not in r else r
    model = r['model']; led = r.get('ledger') or {}; old = (led.get('fields') or {}).get('T4_outside') or {}
    kill = led.get('kill') or {}
    boundary = exhaustive_exit(shift4_zs.system(model), {**CAPS, **(caps or {})})
    new = t4_field(['saved scoped fire'] if old.get('fires') else [], boundary)
    fired = sorted(set(kill.get('fired', [])) | ({'T4_outside'} if new['fires'] else set()))
    return {'receipt': str(path), 'receipt_decoded_sha256': hashlib.sha256(raw).hexdigest(), 'id': model['id'],
            'zone_kind': model['zone'].get('kind'), 'saved_ledger': bool(led),
            'saved_T4': {'fires': old.get('fires'), 'status': old.get('status')},
            'saved_fired': kill.get('fired'), 'saved_survivor_stage_I': kill.get('survivor_stage_I'),
            'exhaustive_boundary': {k: v for k, v in boundary.items() if k != 'witness'},
            'exhaustive_witness': None if not boundary['witness'] else {k: boundary['witness'][k] for k in ('tiles', 'last')},
            'new_T4': {'fires': new['fires'], 'status': new['status']}, 'new_fired': fired,
            'T4_changed': new['fires'] != old.get('fires')}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    ev = sub.add_parser('evaluate'); ev.add_argument('--host', required=True); ev.add_argument('--out', required=True)
    ev.add_argument('--extended', action='store_true', help='complete local catalog, R_history_least and both chronologies')
    mx = sub.add_parser('matrix'); mx.add_argument('--records', required=True); mx.add_argument('--out', required=True); mx.add_argument('--table', required=True)
    rt = sub.add_parser('reeval-t4'); rt.add_argument('--receipt', action='append', required=True); rt.add_argument('--out', required=True)
    a = ap.parse_args(argv)
    if a.cmd == 'reeval-t4':
        target = Path(a.out)
        if target.exists():
            raise SystemExit('refusing overwrite: %s' % target)
        rows = [t4_reevaluation(p) for p in a.receipt]
        target.write_text(json.dumps(snapshot({'status': 'MEASURED', 'rows': rows}), sort_keys=True, indent=1, default=str) + '\n')
        for r in rows:
            print(r['id'], r['saved_T4']['fires'], '->', r['new_T4']['fires'], r['exhaustive_boundary']['status'], r['exhaustive_witness'])
        return 0
    if a.cmd == 'evaluate':
        target = Path(a.out)
        if target.exists():
            raise SystemExit('refusing overwrite: %s' % target)
        sys.setrecursionlimit(100000)
        model = hosts.load_case3_host(a.host)
        rec = {'id': model['id'], 'status': 'UNKNOWN_IN_PROGRESS'}
        try:
            rec = evaluate(model, extended=a.extended); rec['status'] = 'MEASURED'
        except Exception as error:
            rec['error'] = type(error).__name__ + ': ' + str(error); raise
        finally:
            target.write_text(json.dumps(snapshot(rec), sort_keys=True, indent=1, default=str) + '\n')
        print(rec['id'], rec.get('status'), rec.get('kill', {}).get('fired'), rec.get('cpu_seconds'))
        return 0
    records = [json.loads(p.read_text()) for p in sorted(Path(a.records).glob('*.json'))]
    records = [r for r in records if r.get('status') == 'MEASURED']
    out = matrix(records)
    Path(a.out).write_text(json.dumps(snapshot(out), sort_keys=True, indent=1, default=str) + '\n')
    Path(a.table).write_text(table(out))
    print(len(records), 'records; universal', out['universal_fields']['all_hosts'], 'cover', out['minimum_cover']['size'], 'survivors', out['survivors'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
