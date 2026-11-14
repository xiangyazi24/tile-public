"""Isolated two-word host for the 470 late-order case (ii) record (473 step 2; LOCAL-ONLY).

The 470.9 record is a pair stage: an old complete P4 word X (470's W) and a
current word P with k_P < t_X whose stored word E_P leaves P before the X/P
fork. 461-C4b's (W,O) stage is its first executed geometry (468.7, 470.10). This
module rebuilds that pair as a host with only the two named words, so that
ports needed by C4b's third word no longer exist, and labels them for the
shared ledger: old 'O' := C4b W, current 'P' := C4b O.

Isolation option (``isolate=True``): W's common prefix detours through
(9,-3),(8,-3) before (8,-2) (the 466-C4c blocker), so the forced east port of
the fork type W43 at its original occurrence (7,-3) faces an occupied site.

``isolation_audit`` reports every full type whose occurrences in the named paths
use different input/output side pairs (extra ports) and every plane-adjacent,
non-consecutive pair of one named path with matching facing glues (chords),
marking the occurrences that sit on the Lemma 5.8 pair edges or the shared
prefix. Every value is a measurement on a literal table; no call, catalog or
history is designated here.
"""
import hashlib
import json
from pathlib import Path
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2])); __package__ = 'sim.mw17'
from . import copied_period, engine, hosts

SOURCE = Path(__file__).resolve().parents[1] / 'fixtures/hosts/legal-rows/461-C4b.json'
VARIANTS = ('I0', 'I1', 'I2', 'I3')


def _blocked(A):
    n = next(i for i, (p, _) in enumerate(A) if p == (9, -2))
    if A[n + 1][0] != (8, -2):
        raise ValueError('source common cap edge changed')
    return A[:n + 1] + [((9, -3), 'BlockA'), ((8, -3), 'BlockB')] + A[n + 1:]


def _pocket_wall(A):
    """Reroute the common approach (5,-2)->(5,-3) through (4,-2),(3,-2..-8),(4,-8),(5,-8..-4)."""
    n = next(i for i, (p, _) in enumerate(A) if p == (5, -2))
    if A[n + 1][0] != (5, -3):
        raise ValueError('source common approach changed')
    wall = copied_period.expand([(4, -2), (3, -2), (3, -8), (5, -8), (5, -4)])
    return A[:n + 1] + copied_period.word(wall, 'Wall') + A[n + 1:]


def _cap_through_receiver_port(A):
    """Reroute the common cap (30,-9)->(30,-8)->(30,-7) through (29,-8),(28,-8),(28,-7),(28,-6),(29,-6)."""
    n = next(i for i, (p, _) in enumerate(A) if p == (30, -9))
    if [p for p, _ in A[n + 1:n + 4]] != [(30, -8), (30, -7), (30, -6)]:
        raise ValueError('source common cap column changed')
    loop = copied_period.expand([(30, -8), (28, -8), (28, -6), (30, -6)])
    return A[:n + 1] + copied_period.word(loop, 'Hook') + A[n + 4:]


def build(variant='I1', ruler=None):
    """I0: C4b's W and O only. I1: plus the (8,-3) blocker. I2: I1 plus a pocket wall that
    occupies the W46 south-port translate (5,-7) on the common prefix (box-confinement attempt).
    I3: I2 plus a cap hook over the east port of P's j receiver.

    ruler=(L, r): shift every word tile by (L,0), insert a straight common prefix of L
    tiles on y=0 between the seed and the old first tile, and move ell to x=L+1.5 (the
    old selected edge). r=None gives L distinct types; an integer r gives a periodic
    ruler of r cyclic types (L a multiple of r). This is the ell-calibration study.
    """
    if variant not in VARIANTS:
        raise ValueError('unknown isolated variant: ' + str(variant))
    raw = SOURCE.read_bytes(); base = json.loads(raw)
    X, P = hosts._word(base['paths']['W']), hosts._word(base['paths']['O'])
    if variant in ('I1', 'I2', 'I3'):
        X, P = _blocked(X), _blocked(P)
    if variant in ('I2', 'I3'):
        X, P = _pocket_wall(X), _pocket_wall(P)
    if variant == 'I3':
        X, P = _cap_through_receiver_port(X), _cap_through_receiver_port(P)
    frame = {k: base[k] for k in ('m', 'h', 'ell2', 'zone')}
    shift = 0; ident = '473-' + variant
    if ruler is not None:
        L, r = ruler
        if L <= 0 or (r is not None and (r <= 0 or L % r)):
            raise ValueError('ruler length must be a positive multiple of its period')
        names = ['RU%04d' % n for n in range(L)] if r is None else ['RP%02d' % (n % r) for n in range(L)]
        prefix = [((n + 1, 0), t) for n, t in enumerate(names)]
        X, P = ([(engine.add(p, (L, 0)), t) for p, t in A] for A in (X, P))
        X, P = prefix + X, prefix + P
        shift = L; ident += '-ruler%d%s' % (L, '' if r is None else 'p%d' % r)
        box = list(frame['zone']['box']); box[1] += L
        frame = dict(frame, ell2=frame['ell2'] + 2 * L, zone=dict(frame['zone'], box=box))
    words = {'O': X, 'P': P}
    model = copied_period.compile_host(
        ident, words, {n: 0 for n in words}, hosts._word(base['seed']), [], frame,
        {'old': ('O', (5 + shift, -3), (12 + shift, -4)), 'current': ('P', (5 + shift, -3), (26 + shift, -8))},
        rank_hi=('W54',), designate=False,
        scope='LOCAL-ONLY isolated two-word late-order host; complete local domain, calls and history require measurement.',
        provenance={'source_fixture': str(SOURCE.relative_to(Path(__file__).resolve().parents[2])),
                    'source_fixture_sha256': hashlib.sha256(raw).hexdigest(),
                    'generator': 'sim/mw17/isolated_late_host.py:build',
                    'labels': {'O': '461-C4b W (470 old word X/W)', 'P': '461-C4b O (470 current word P)'}},
        design={'variant': variant, 'target': '470.9 late-order case (ii): E_P leaves P at or before the X/P fork',
                'isolation': ('common prefix detour (9,-2)->(9,-3)->(8,-3)->(8,-2) blocks the original W43 east port'
                              if variant in ('I1', 'I2', 'I3') else None),
                'dropped_word': '461-C4b P and every port only it needed',
                'scope': 'Nominal fields are construction targets, not selected-call or history evidence.'})
    extra = {'confinement_wall': ('common approach (5,-2)->(4,-2)->(3,-2..-8)->(4,-8)->(5,-8..-4)->(5,-3) occupies '
                                  'the (-7,1)-translate of the W46 south departure' if variant in ('I2', 'I3') else None),
             'receiver_port_hook': ('common cap (30,-9)->(30,-8)->(28,-8)->(28,-6)->(30,-6) occupies the east port of '
                                    "P's j receiver W42 at (27,-8)" if variant == 'I3' else None),
             'ell_ruler': None if ruler is None else {'length': ruler[0], 'period': ruler[1]}}
    model['design'].update({k: v for k, v in extra.items() if v is not None})
    return model


def fixture_text(model):
    return copied_period.fixture_text(model)


def _row(model, t):
    return tuple(model['table_NESW'][t])


def isolation_audit(model, exempt_sites=()):
    """Extra ports and chords of the named paths; exempt sites are reported, not hidden."""
    seed = {(x, y): t for x, y, t in model['seed']}
    exempt = {tuple(p) for p in exempt_sites}
    sides = {}
    for n, raw in model['paths'].items():
        A = hosts._word(raw)
        for i, (p, t) in enumerate(A):
            if i:
                d_in = engine.heading(p, A[i - 1][0])
            else:
                d_in = next((d for d, (dx, dy) in engine.DIRS.items() if (p[0] + dx, p[1] + dy) in seed), None)
            d_out = engine.heading(p, A[i + 1][0]) if i + 1 < len(A) else None
            sides.setdefault(_row(model, t), []).append({'path': n, 'index': i, 'site': list(p), 'type': t,
                                                         'in': d_in, 'out': d_out})
    extra = []
    for key, occ in sides.items():
        pairs = {(o['in'], o['out']) for o in occ}
        if len(pairs) > 1:
            extra.append({'types': sorted({o['type'] for o in occ}), 'side_pairs': sorted(map(list, pairs), key=str),
                          'occurrences': occ, 'exempt': all(tuple(o['site']) in exempt for o in occ if True)})
    chords = []
    for n, raw in model['paths'].items():
        A = hosts._word(raw); at = {p: i for i, (p, t) in enumerate(A)}
        for i, (p, t) in enumerate(A):
            for d, (dx, dy) in engine.DIRS.items():
                q = (p[0] + dx, p[1] + dy); j = at.get(q)
                if j is None or j <= i + 1:
                    continue
                g = model['table_NESW'][t]['NESW'.index(d)]
                h = model['table_NESW'][A[j][1]]['NESW'.index({'N': 'S', 'S': 'N', 'E': 'W', 'W': 'E'}[d])]
                if g is not None and g == h:
                    chords.append({'path': n, 'indices': [i, j], 'sites': [list(p), list(q)], 'glue': g,
                                   'exempt': p in exempt or q in exempt})
    return {'extra_port_types': extra, 'chords': chords,
            'counts': {'extra_port_types': len(extra), 'chords': len(chords),
                       'non_exempt_extra_port_types': sum(not e['exempt'] for e in extra),
                       'non_exempt_chords': sum(not c['exempt'] for c in chords)},
            'scope': 'named paths only; a stored word E is not a named path'}


# ---------------------------------------------------------------- 470.9 record fields
def _edge(A, k):
    return A[k:k + 2]


def _mid(A, k):
    return ((A[k][0][0] + A[k + 1][0][0]) / 2, A[k][0][1])


def _rank_after(S, A, n, eps, nxt):
    """eps turn rank (0 = left .. 2 = right for eps>0) of the step A[n] -> nxt after A[n-1] -> A[n]."""
    return engine.turn_rank(engine.heading(A[n - 1][0], A[n][0]), engine.heading(A[n][0], nxt), eps)


def _order_before(S, A, B):
    """True when A strictly precedes B in the printed order; None with the error otherwise."""
    from . import actual_history as ah
    if ah.physical_key(S, A) == ah.physical_key(S, B):
        return False, None
    try:
        return engine.order_H(S, [{'path': A}, {'path': B}])[0][0] == 0, None
    except (ValueError, KeyError, AssertionError, IndexError) as e:
        return None, str(e)


def record_fields(S, X, P, cX, cP, FX, alphaX, FP, alphaP):
    """The eight 470.9 fields of the stage (X old, P current), with the guard facts.

    X, P: named words; cX, cP: their fixed certificates (stored words E); FX, FP:
    retained words of the actual replays; alphaX: assembly after X's stage (before
    P); alphaP: after P's stage. Every field is a literal measurement.
    """
    from . import observe, same_key_audit as sk
    EX, EP = cX['E'], cP['E']; kX, kP = cX['k'], cP['k']; teq = lambda a, b: observe._type_equal(S, a, b)
    out = {}
    al = sk.align_selected(S, P, EX, kX); fork = observe.aligned_geometric_fork(S, P, FX)
    q = None if fork.get('delta') is None else fork['delta'] - 1; qX1 = fork.get('delta_old')
    out['1_complete_old_same_key_SIDE_false'] = {
        'old_leaf': cX['leaf'], 'E_X_tiles': len(EX), 'F_X_tiles': len(FX), 'F_X_equals_E_X': len(FX) == len(EX),
        'same_full_selected_edge_and_sign': al.get('same_full_selected_edge_and_sign'),
        'fork_q': q, 'old_successor_qX_plus_1': qX1, 'k_X': kX,
        'SIDE_false': fork.get('SIDE_FP') is False, 'qX1_ge_kX_plus_2': None if qX1 is None else qX1 >= kX + 2}
    meet = sk.meetings(S, P, EX)
    last = max(meet, key=lambda r: (r['P_index'], r['older_index'])) if meet else None
    row = {'global_last_P_E_X_meeting': last}
    eps = engine.ell_glue(P, S.ell2)['sign']
    if last:
        u, r = last['P_index'], last['older_index']
        row.update(installed=r < len(FX), same_fulltype=last['same_fulltype'])
        if 0 < r and r + 1 < len(EX) and u + 1 < len(P):
            rp = _rank_after(S, EX, r, eps, P[u + 1][0]); re = _rank_after(S, EX, r, eps, EX[r + 1][0])
            row.update(P_departure_rank=rp, E_X_continuation_rank=re,
                       priority_departure=None if rp is None or re is None else rp > re)
        H = EX[:r + 1] + P[u + 1:]
        row['H_before_P'], row['H_order_error'] = _order_before(S, H, P)
        if q is not None:
            HP = P[:q + 1] + FX[qX1:r + 1] + P[u + 1:]
            row['H_P_simple'] = len({p for p, t in HP}) == len(HP)
            row['H_P_before_P'], row['H_P_order_error'] = _order_before(S, HP, P) if row['H_P_simple'] else (None, 'not simple')
        else:
            HP = None
    out['2_row_A_exit'] = row
    tX = al.get('aligned_P_cutoff')
    mX, mP = _mid(EX, kX), _mid(P, kP)
    hits = sk.ray_tail_hits(P, q, _edge(EX, kX)) if q is not None else {'status': 'UNSUPPLIED'}
    col = [(t, c, y, d) for (t, c, y, d) in engine.hedges(P) if c == round(2 * mX[0]) and y < mX[1]]
    low = min(col, key=lambda e: e[2]) if col else None
    out['3_late_order'] = {'k_P': kP, 't_X': tX, 'k_P_lt_t_X': None if tX is None else kP < tX,
                           'x_P': mP[0], 'x_X': mX[0], 'x_P_lt_x_X': mP[0] < mX[0],
                           'e_low': None if low is None else {'index': low[0], 'y': low[2], 'dir': low[3],
                                                              'eastward': low[3] == 'E', 'after_fork': q is not None and low[0] > q},
                           'rho_X_tail_crossings': None if hits.get('hits') is None else len(hits['hits']),
                           'even_crossings': None if hits.get('hits') is None else len(hits['hits']) % 2 == 0,
                           'LATE': bool(hits.get('hits')), 'crossings': hits.get('hits')}
    fX = al.get('f')
    pre = {p for p, t in X[:fX]} if fX is not None else set()
    out['4_pre_ell_contact'] = {'f_X': fX, 'tail_meets_pre_ell_prefix': None if q is None else any(p in pre for p, t in P[q + 1:]),
                                'vacuous': fX == 0}
    b1 = next((n for n in range(min(len(EP), len(P))) if not (EP[n][0] == P[n][0] and teq(EP[n][1], P[n][1]))), None)
    kind = None
    if b1 is not None:
        if EP[b1][0] != P[b1][0]:
            rE = _rank_after(S, P, b1 - 1, eps, EP[b1][0]); rP = _rank_after(S, P, b1 - 1, eps, P[b1][0])
            kind = 'G_PRIORITY' if rE is not None and rP is not None and rE > rP else 'G_NONPRIORITY'
        else:
            kind = 'T_TYPE'
    out['5_E_P_first_difference'] = {'beta_prime': b1, 'kind': kind, 'le_q_plus_1': None if b1 is None or q is None else b1 <= q + 1,
                                     'case': None if b1 is None or q is None else ('ii' if b1 <= q + 1 else 'i'),
                                     'C9': {'G_PRIORITY': True, 'T_TYPE': None}.get(kind, False) if b1 is not None and q is not None and b1 <= q + 1 else False}
    mp = sk.meetings(S, P, EP)
    lp = max(mp, key=lambda r: (r['P_index'], r['older_index'])) if mp else None
    out['6_current_exit'] = None if lp is None else dict(lp, uninstalled=lp['older_index'] >= len(FP), u=len(FP),
        wrong_type_uninstalled=lp['older_index'] >= len(FP) and not lp['same_fulltype'],
        occupant_after_P=alphaP.get(tuple(lp['position'])))
    eP = _edge(P, kP)
    vis = {'H': None, 'H_P': None}
    if last:
        vis['H'] = sk.ray_tail_hits(H, 0, eP)['visible']
        if HP is not None:
            vis['H_P'] = sk.ray_tail_hits(HP, 0, eP)['visible']
    out['7_e_P_visible'] = vis
    i, j = cX['i'], cX['j']; D = engine.sub(X[j][0], X[i][0]) if cX['leaf'] in ('P4', 'P9') else None
    T = P[last['P_index'] + 1:] if last else []
    if D is not None:
        targets = {(p[0] + D[0], p[1] + D[1]) for p in list(S.seed) + [p for p, t in X[:i]]}
        contacts = [{'P_index': last['P_index'] + 1 + n, 'position': p} for n, (p, t) in enumerate(T) if p in targets]
        out['8_translate_contact'] = {'Delta_X': list(D), 'direction': 'backward (P4/P9)', 'contacts': contacts,
                                      'contact_side': bool(contacts)}
    else:
        out['8_translate_contact'] = {'status': 'UNSUPPLIED_P8A_OLD_FORM_NOT_IMPLEMENTED'}
    conflicts = lambda A, alpha: [{'index': n, 'position': p, 'requested': t, 'owner': alpha[p]}
                                  for n, (p, t) in enumerate(A) if p in alpha and not teq(alpha[p], t)]
    out['guard'] = {'X_conflicts_after_own_stage': conflicts(X, alphaX)[:3],
                    'X_blocked_after_own_stage': bool(conflicts(X, alphaX)),
                    'P_compatible_before_own_stage': not conflicts(P, alphaX),
                    'P_conflicts_after_own_stage': conflicts(P, alphaP)[:3],
                    'P_compatible_after_own_stage': not conflicts(P, alphaP)}
    return out


# ---------------------------------------------------------------- standard pipeline
def measure(model, caps=None, checkpoint=lambda r: None):
    """Complete box catalog, canonical calls, both chronologies, extended ledger, classes, record."""
    import copy
    from . import actual_history as ah, complete_old_rows, earlier_word_classes, legal_endpoint_rows, same_key_audit as sk, shift4_zs
    from ..core import replay_literal
    S = shift4_zs.system(model)
    out = {'id': model['id'], 'isolation_audit': isolation_audit(model), 'status': 'UNKNOWN_IN_PROGRESS'}
    base = complete_old_rows.audit_model(model, caps=caps, checkpoint=lambda b: checkpoint(dict(out, audit=b)))
    out['audit'] = base; checkpoint(out)
    cat = base.get('catalog', {})
    out['earlier_word_classes'] = earlier_word_classes.classify_catalog(model, cat) if cat else {'status': 'UNSUPPLIED'}
    out['positive_first_exit'] = sk.validate_first_exit(S, cat.get('census', {}))
    out['box_path_boundary'] = legal_endpoint_rows.path_boundary(S, node_cap=200000, seconds=20)
    proj = copy.deepcopy(model); proj['paths'] = dict(model['paths'], W=model['paths']['O'])
    out['old_word_true_zone_projection'] = sk.native_W_true_zone_projection(S, proj)
    chron = base.get('chronologies', {}).get('ledger_SKIP', {})
    steps = {n: s for s in chron.get('steps', []) for n in s.get('named_words', [])}
    out['admission'] = {'chronology_status': chron.get('status'), 'first_failed_rank': chron.get('first_failed_rank'),
                        'named_steps': {n: {k: steps[n].get(k) for k in ('rank', 'action', 'compatible_before', 'word_compatible_after',
                                                                         'stored_tiles', 'retained_tiles', 'leaf', 'pair')}
                                        for n in ('O', 'P') if n in steps}}
    if all(n in steps and steps[n]['action'] == 'REPLAY' for n in ('O', 'P')) and steps['O']['rank'] < steps['P']['rank']:
        calls = {c['catalog_index']: c for c in cat['fixed_calls']}
        alpha = dict(S.seed); stage = {}
        for s in chron['steps']:
            if s['action'] != 'REPLAY':
                continue
            cert = ah.replay_certificate(calls[s['catalog_index']]['certificate'])
            r = replay_literal(S.physical_system, cert['E'], initial=alpha)
            if ah.physical_key(S, r['retained_word']) != ah.physical_key(S, hosts._word(s['retained_word'])):
                raise ValueError('record replay binding mismatch')
            for n in s['named_words']:
                stage[n] = (cert, r['retained_word'], dict(alpha), r['assembly'])
            alpha = r['assembly']
            if 'P' in s['named_words']:
                break
        X, P = hosts._word(model['paths']['O']), hosts._word(model['paths']['P'])
        cX, FX, _, aX = stage['O']; cP, FP, aBefore, aP = stage['P']
        out['admission']['status'] = 'ADMITTED_NAMED_STAGE'
        out['admission']['unnamed_stages_between'] = [s['rank'] for s in chron['steps']
                                                      if steps['O']['rank'] < s['rank'] < steps['P']['rank'] and s['action'] == 'REPLAY']
        out['record_470_9'] = record_fields(S, X, P, cX, cP, FX, aBefore, FP, aP)
    else:
        out['admission']['status'] = 'NOT_ADMITTED'
    fields = base.get('ledger', {}).get('fields', {})
    out['ledger_RT'] = {n: {'fires': v.get('fires'), 'status': v.get('status')} for n, v in fields.items() if n[:2] in ('R_', 'T1', 'T2', 'T3', 'T4')}
    out['zone_scale_constraints'] = zone_scale_constraints(
        model, [{'pair': s.get('pair')} for s in chron.get('steps', []) if s.get('named_words')])
    out['status'] = 'MEASURED'
    return out


def zone_scale_constraints(model, calls):
    """Translation/scale bounds on m for the literal words: |Delta_x| >= 3m for every
    fixed pair versus the strip height 3m that must hold every tile before the final
    straight climb to h (flipped-L zone: strip rows [-m, 2m-1], arm rows >= 0)."""
    rows = []
    for n, raw in model['paths'].items():
        A = hosts._word(raw); k = len(A) - 1
        while k > 0 and A[k - 1][0][0] == A[k][0][0] and A[k - 1][0][1] == A[k][0][1] - 1:
            k -= 1
        ys = [p[1] for p, t in A[:k + 1]]
        rows.append({'word': n, 'climb_start_index': k, 'pre_climb_y_min': min(ys), 'pre_climb_y_max': max(ys)})
    span = max(r['pre_climb_y_max'] for r in rows) - min(r['pre_climb_y_min'] for r in rows) + 1
    deltas = [abs(c['pair']['delta'][0]) for c in calls if c.get('pair')]
    m_max = min(d // 3 for d in deltas) if deltas else None
    m_min = -(-span // 3)
    return {'words': rows, 'pre_climb_row_span': span, 'm_min_for_strip': m_min,
            'pair_abs_delta_x': sorted(set(deltas)), 'm_max_for_pairs': m_max,
            'payable_by_translation_and_scale': None if m_max is None else m_min <= m_max,
            'scope': 'literal words only; a redesigned table is not excluded'}


def ruler_study(rows, caps):
    """ell calibration: the I3 stage with a distinct or periodic straight common prefix."""
    from . import complete_old_rows, shift4_zs, legal_endpoint_rows, earlier_word_classes
    out = []
    for variant, L, r in rows:
        model = build(variant, ruler=(L, r)); S = shift4_zs.system(model)
        res = measure(model, caps=caps)
        a = res['audit']; cat = a.get('catalog', {})
        exit_word = res['box_path_boundary'].get('first_outside_word')
        label = None
        if exit_word:
            ix = earlier_word_classes.NamedIndex(S, {n: hosts._word(w) for n, w in model['paths'].items()})
            label = earlier_word_classes.classify_word(S, ix, hosts._word(exit_word))['label']
        order = cat.get('order', {})
        out.append({'variant': variant, 'ruler_length': L, 'ruler_period': r, 'id': model['id'],
                    'K': a['frame_checks']['K_final'], 'ell2': model['ell2'], 'required': a['expected_frame_values'],
                    'ell2_deficit': a['expected_frame_values']['ell2'] - model['ell2'],
                    'catalog_status': cat.get('census', {}).get('status'), 'catalog_words': cat.get('census', {}).get('word_count'),
                    'order_status': order.get('status'), 'words_without_ell_crossing': order.get('missing_ell_indices'),
                    'admission': res['admission']['status'], 'chronology': res['admission'].get('chronology_status'),
                    'ledger_fires': [n for n, v in res['ledger_RT'].items() if v['fires']],
                    'box_boundary': res['box_path_boundary']['status'],
                    'exit_word': None if not exit_word else {'tiles': len(exit_word), 'last': exit_word[-1],
                                                              'types': sorted({t for p, t in exit_word}), 'label': label}})
    return out


def main(argv=None):
    import argparse, resource, signal
    from . import actual_history as ah
    from ..results import snapshot
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--variant', choices=VARIANTS, default='I1'); p.add_argument('--out', required=True)
    p.add_argument('--emit-fixture'); p.add_argument('--study', action='store_true')
    a = p.parse_args(argv)
    target = Path(a.out)
    if target.exists():
        raise ValueError('refusing receipt overwrite')
    model = build(a.variant)
    if a.emit_fixture:
        f = Path(a.emit_fixture)
        if f.exists() and f.read_text() != fixture_text(model):
            raise ValueError('fixture differs from generator output')
        f.write_text(fixture_text(model))
    source = ah.source_manifest()
    rec = {'status': 'UNKNOWN_IN_PROGRESS', 'source_before': source, 'variant': a.variant,
           'scope': 'LOCAL-ONLY: explicit box, ell2=3, m=2, h=20; complete local H only; no frozen frame or confinement claim'}
    target.parent.mkdir(parents=True, exist_ok=True)
    def save(r):
        rec['result'] = r; target.write_text(json.dumps(snapshot(rec), sort_keys=True, default=str) + '\n')
    resource.setrlimit(resource.RLIMIT_CPU, (290, 300))
    caps = {'nodes': 500000, 'census_seconds': 30, 'words': 5000, 'call_seconds': 200, 'phase_seconds': 200,
            'ledger_search_seconds': 10, 'ledger_search_nodes': 100000}
    try:
        if a.study:
            rows = [('I3', L, r) for r in (None, 5) for L in (10, 20, 40)]
            save({'status': 'MEASURED', 'ruler_rows': ruler_study(rows, caps)})
        else:
            save(measure(model, caps=caps, checkpoint=save))
        rec['status'] = rec['result']['status']
    finally:
        rec['source_after'] = ah.source_manifest()
        if rec['source_after'] != source:
            rec['status'] = 'INVALIDATED_SOURCE_CHANGE'
        target.write_text(json.dumps(snapshot(rec), sort_keys=True, default=str) + '\n')
    r = rec.get('result', {})
    print(rec['status'], r.get('admission', {}).get('status'), json.dumps(r.get('ledger_RT', {}), sort_keys=True)[:2000])


if __name__ == '__main__':
    main()


# ---------------------------------------------------------------- 475 step A: frame prefix alone
# The 472.5 interleaved serpentine at the true MW17 frame (Figure 4.1, Lemma 5.8):
# m = 5, h = 10m, ell at x = |U|(3m+1)+m+1.5, zone = flipped L of T_{10|U|} at scale m
# (strip rows [-m, 2m-1], arm columns [mN, m(N+3)-1]). No Case-3 stage is attached.
FRAME_M = 5
FRAME_VARIANTS = ('FA1', 'FA2', 'FA3')


def paper_frame(K, m=FRAME_M):
    """Printed constants for |U| = K full types (L1196-1198, L764-775); plan_values for comparison."""
    from . import harness
    ell_x = K * (3 * m + 1) + m + 1.5
    return {'m': m, 'h': 10 * m, 'ell2': int(2 * ell_x), 'zone': {'kind': 'flippedL', 'm': m, 'N': 10 * K}}, \
        {'K': K, 'ell_x': ell_x, 'N': 10 * K, 'arm_columns': [m * 10 * K, m * (10 * K + 3) - 1],
         'strip_rows': [-m, 2 * m - 1], 'plan_values_for_comparison': harness.plan_values(K, m)}


def _run(cells, fmt):
    return [(tuple(p), fmt % (p[0],)) for p in cells]


def serpentine_core(variant, k0=10, k1=20, t3=12):
    """The 472.5 three-layer order in rows 0..4 (seed (-1,0)), and for FA3 one more
    downward level. Returns the core word and its design record.

    L1: row 0 east (0..k0), (k0,1), row 1 west back to (0,1).  L2: up column 0 to row 4,
    row 4 east (1..k1) [types R], (k1,3), row 3 west back to (1,3), (1,2).  L3: row 2,
    a fresh lead (2..dx+1) then the literal R types at offset (dx,-2) up to R(k1) at
    (k1+dx,2), whose added east port continues P with t3 fresh Y tiles. The forward copy
    (472.5) runs back west on row 1 and meets L1's return iff dx <= k0-1 (472.5's
    dx <= k0-3 in its own coordinates). FA1: dx = k0-1; FA2: dx = k0 (control).
    FA3: FA1 with a type-economical L1: its west return reuses L1's east types in reverse
    order (the same bonds traversed westward); the core sits one row up (seed (-1,1)) so the
    reversed run's mirror ends on row 0 inside the seed supertile. (Reversing L2's return as
    well was measured first: its mirror carries the row-2 lead west of x = 0, outside the strip.)
    """
    if variant not in FRAME_VARIANTS:
        raise ValueError('unknown frame variant')
    dx = k0 if variant == 'FA2' else k0 - 1
    if not (2 <= dx <= 3 * FRAME_M - 2 and k1 > k0 + 1):
        raise ValueError('parameters outside the designed family')
    ex = copied_period.expand
    econ = variant == 'FA3'
    W = _run(ex([(0, 0), (k0, 0)]), 'A%03d') + [((k0, 1), 'AT')]
    W += (_run(ex([(k0 - 1, 1), (1, 1)]), 'A%03d') + [((0, 1), 'B000')]) if econ else _run(ex([(k0 - 1, 1), (0, 1)]), 'B%03d')
    W += [((0, 2), 'C2'), ((0, 3), 'C3'), ((0, 4), 'C4')] + _run(ex([(1, 4), (k1, 4)]), 'R%03d')
    W += [((k1, 3), 'DT')] + _run(ex([(k1 - 1, 3), (1, 3)]), 'E%03d') + [((1, 2), 'FT')]
    s0 = 2  # first reused R index
    W += _run(ex([(2, 2), (s0 + dx - 1, 2)]), 'G%03d')
    W += [((x + dx, 2), 'R%03d' % x) for x in range(s0, k1 + 1)]
    e3 = k1 + dx + t3
    W += _run(ex([(k1 + dx + 1, 2), (e3, 2)]), 'Y%03d')
    if econ:  # one row up: the reversed-run mirror of L1 then ends on row 0, inside the seed supertile
        W = [((p[0], p[1] + 1), t) for p, t in W]
    design = {'k0': k0, 'k1': k1, 'dx': dx, 't3': t3, 'e3': e3, 'protected_472_5': dx <= k0 - 1, 'first_reused_R': s0, 'base_row': 1 if econ else 0,
              'leaks': ['R%03d east port at (%d,4) (L2 corner) for P at (%d,2)' % (k1, k1, k1 + dx + 1)]}
    return W, design


def frame_prefix(variant, *, core=False, k0=10, k1=20, t3=12, period=5):
    """Step A host: the serpentine core, then (unless core) a period-`period` ruler on the
    core's last row to the arm's east column x_c = m(N+3)-1, a turn and a fresh climb to h.
    The frame constants are those of the final full-row count K (two passes; K does not
    depend on the ruler length)."""
    W, design = serpentine_core(variant, k0, k1, t3)
    seed = [((-1, design['base_row']), 'Seed')]

    def compile_with(word, frame):
        return copied_period.compile_host(
            '475-%s%s' % (variant, '-core' if core else ''), {'P': word}, {'P': 0}, seed, [], frame, {},
            designate=False, scope='LOCAL-ONLY frame-prefix measurement (475 step A); no Case-3 stage',
            provenance={'generator': 'sim/mw17/isolated_late_host.py:frame_prefix', 'plan': '472.5 interleaved serpentine'},
            design=dict(design, variant=variant, core=core, period=None if core else period))

    def full(N):
        if core:
            return W
        (xe, ye), m = W[-1][0], FRAME_M
        xc = max(m * (N + 3) - 1, xe + period + 2)
        ruler = [((x, ye), 'RP%02d' % ((x - xe - 1) % period)) for x in range(xe + 1, xc)]
        climb = [((xc, ye), 'TURN')] + [((xc, y), 'UP%03d' % y) for y in range(ye + 1, 10 * m + 1)]
        return W + ruler + climb
    probe = compile_with(full(0), paper_frame(1)[0])
    frame, consts = paper_frame(probe['K'])
    model = compile_with(full(consts['N']), frame)
    if model['K'] != probe['K']:
        raise AssertionError('type count depends on ruler length')
    model['design']['frame_constants'] = consts
    return model


def frame_prefix_measure(model, *, node_cap=3000000, seconds=240, census_nodes=3000000, census_seconds=120):
    """Exact K, ell, zone membership of every production (deviation-ordered all-root
    boundary in the flipped-L zone), |H| (complete first-h census), and the outcome."""
    from . import actual_history as ah, legal_endpoint_rows as ler, shift4_zs
    S = shift4_zs.system(model); P = hosts._word(model['paths']['P'])
    c = model['design']['frame_constants']; ell_x = model['ell2'] / 2
    frontier = max(p[0] for p, t in P)
    out = {'id': model['id'], 'K': model['K'], 'm': model['m'], 'h': model['h'], 'ell_x': ell_x, 'N': model['zone']['N'],
           'frame_constants': c, 'P_tiles': len(P), 'P_native': hosts.native_validation(S, P)['status'],
           'P_in_zone': all(S.inbox(p) for p, t in P), 'P_max_x': frontier, 'P_crosses_ell': frontier > ell_x,
           'P_reaches_h': any(p[1] == S.h for p, t in P), 'advance_per_type': round(frontier / model['K'], 3),
           'required_advance_per_type_for_ell': round(ell_x / model['K'], 3), 'design': model['design']}
    b = ler.deviation_boundary(S, P, node_cap=node_cap, seconds=seconds)
    out['deviation_boundary'] = {k: v for k, v in b.items() if k != 'first_outside_word'}
    if b.get('first_outside_word'):
        w = b['first_outside_word']; a = b['first_exit']['deviation_index']
        out['first_exit_word_tail'] = [[list(p), t] for p, t in w[a + 1:a + 41]]
        out['first_exit_P_site'] = None if a < 0 else [list(P[a][0]), P[a][1]]
        out['first_exit_word_sha256'] = hashlib.sha256(json.dumps([[list(p), t] for p, t in w]).encode()).hexdigest()
    census = ah.local_first_height(S, node_cap=census_nodes, seconds=census_seconds, max_words=100000)
    out['H_census'] = {k: census[k] for k in ('status', 'cap_reason', 'nodes', 'word_count', 'zone_cut_prefixes', 'dead_ends', 'cpu_seconds')}
    confined = b['status'] == 'COMPLETE_DEVIATION_BOUNDARY_NO_EXIT'
    if confined and out['P_crosses_ell'] and census['status'] == 'COMPLETE_LOCAL_H' and census['word_count'] > 0:
        out['outcome'] = 'CONFINED_NONEMPTY'
    elif b['status'] == 'CHECKED_FIRST_EXIT':
        out['outcome'] = 'FIRST_EXIT'
    elif confined:
        out['outcome'] = 'CONFINED_FRAME_UNPAID' if not out['P_crosses_ell'] else 'CONFINED_H_' + census['status']
    else:
        out['outcome'] = 'UNKNOWN_' + b['status']
    return out


def frame_study(k0_values=(4, 6, 8, 10, 12), caps=None):
    """475 step A receipts: the three variants (core and frame-completed) plus a core sweep
    of the 472.5 protection bound (dx = k0-1 versus dx = k0) at k1 = k0+10."""
    caps = caps or {}
    rows = {'variants': [], 'bound_sweep': []}
    for v in FRAME_VARIANTS:
        for core in (True, False):
            rows['variants'].append(frame_prefix_measure(frame_prefix(v, core=core), **caps))
    for k0 in k0_values:
        for v in ('FA1', 'FA2'):
            r = frame_prefix_measure(frame_prefix(v, core=True, k0=k0, k1=k0 + 10), **caps)
            b = r['deviation_boundary']; e = b.get('first_exit') or {}
            rows['bound_sweep'].append({'variant': v, 'k0': k0, 'k1': k0 + 10, 'dx': r['design']['dx'], 'K': r['K'],
                                        'boundary': b['status'], 'first_exit_last': e.get('last'),
                                        'first_exit_offset': ((e.get('pump') or {}).get('best') or {}).get('offset'),
                                        'deviation_index': e.get('deviation_index')})
    return rows


# ---------------------------------------------------------------- 476: repair knobs on 473-I3 (471.3, 471.5)
KNOB_HOSTS = ('legal-rows/473-I3', 'legal-rows/473-I1', 'legal-rows/461-P1', 'legal-rows/461-P2',
              'carrier-rows/460-E1', 'carrier-rows/460-E2', 'carrier-rows/460-E3', 'carrier-rows/460-E4',
              'legal-rows/461-E1', 'legal-rows/461-E2')
KNOB_CAPS = {'nodes': 100000, 'census_seconds': 10, 'words': 200, 'call_seconds': 60, 'phase_seconds': 90,
             'ledger_search_seconds': 3, 'ledger_search_nodes': 30000}


def knob_host(name):
    path = Path(__file__).resolve().parents[1] / 'fixtures/hosts' / (name + '.json')
    return json.loads(path.read_text()), hashlib.sha256(path.read_bytes()).hexdigest()


def _kill(k):
    return None if not k else {key: k.get(key) for key in ('fired', 'unknown_or_unsupplied', 'survivor_stage_I', 'cell', 'survivor', 'endpoint_stage')}


def _ledger_view(led):
    """Stage-I kill, SIDE_FP and both designated-call schedules of one c3_ledger record."""
    f = led.get('fields', {}); sch = led.get('schedules', {})
    out = {'stage_I_kill': _kill(led.get('kill')), 'G_SIDE_FP': (f.get('G_SIDE_FP') or {}).get('value'),
           'order': (led.get('details') or {}).get('order'), 'catalog': (led.get('details') or {}).get('catalog')}
    for name in ('ledger_SKIP', 'source_every_E'):
        s = sch.get(name) or {}
        out[name] = {'chronology_status': s.get('chronology_status'), 'stage_status': s.get('stage_status'),
                     'kill': _kill(s.get('kill')),
                     'G_SIDE_FP': ((s.get('fields') or {}).get('G_SIDE_FP') or {}).get('value'),
                     'history': [{k: r.get(k) for k in ('word', 'action', 'retained', 'stored', 'complete')} for r in s.get('history') or []]}
    return out


def exists_calls(model, caps=None):
    """EXISTS-CALLS (471.5, 397 LR.9): every legal Lemma 5.10 call of both named words.

    A call is fixed by its Lemma 5.8 pair (i,j): engine.rep_pairs lists every pair
    meeting Conclusions 1-6 (visible same-sign edges right of ell after the visible
    glue, equal glue, |dx| >= 3m, |dy| <= 3m); the leaf, k and the enclosing branch
    then follow from the P1-P9 case analysis (P5's maximum is geometric). For each
    (old pair, current pair) combination the ledger is rerun with those designated
    calls (c3_ledger.evaluate --extended: stage I, complete catalog, both
    chronologies with the designated calls for the named words and the first
    (j,i) call for every other word).
    """
    import copy
    import itertools
    from . import actual_history as ah, c3_ledger, history, shift4_zs
    S = shift4_zs.system(model); words = {n: hosts._word(w) for n, w in model['paths'].items()}
    lc = {'search_nodes': (caps or KNOB_CAPS)['ledger_search_nodes'], 'search_seconds': (caps or KNOB_CAPS)['ledger_search_seconds'],
          'closure_seconds': (caps or KNOB_CAPS)['ledger_search_seconds'], 'closure_words': 100, 'closure_rounds': 4,
          'catalog_nodes': (caps or KNOB_CAPS)['nodes'], 'catalog_seconds': (caps or KNOB_CAPS)['census_seconds'],
          'catalog_words': (caps or KNOB_CAPS)['words'], 'pair_cap': 50}
    listed = list(words.values()); pairs = {}; calls = {}
    for n in ('O', 'P'):
        pairs[n] = engine.rep_pairs(S, words[n], S.m)[0]
        calls[n] = []
        for q in pairs[n]:
            c, _, _ = history.call_at_complete_local_H(S, words[n], q, listed, node_cap=lc['search_nodes'], seconds=10)
            calls[n].append({'pair': [q['i'], q['j']], 'delta': list(q['delta']), 'leaf': c.get('leaf'), 'k': c.get('k'),
                             'class': hosts.classify_call(c), 'E_tiles': len(c.get('E') or []), 'scope': c.get('call_scope')})
    census = ah.local_first_height(S, node_cap=lc['catalog_nodes'], seconds=lc['catalog_seconds'], max_words=lc['catalog_words'])
    other = [{'catalog_index': n, 'pairs': [[q['i'], q['j']] for q in engine.rep_pairs(S, hosts._word(r['path']), S.m)[0]]}
             for n, r in enumerate(census['words'])]
    rows = []
    for qo, qp in itertools.product(pairs['O'], pairs['P']):
        m2 = copy.deepcopy(model)
        m2['designated_pairs'] = {'old': {'i': qo['i'], 'j': qo['j'], 'delta': list(qo['delta'])},
                                  'current': {'i': qp['i'], 'j': qp['j'], 'delta': list(qp['delta'])}}
        led = c3_ledger.evaluate(m2, caps=lc, extended=True)
        rows.append({'old_pair': [qo['i'], qo['j']], 'current_pair': [qp['i'], qp['j']], **_ledger_view(led)})
    return {'id': model['id'], 'pairs': {n: [[q['i'], q['j'], list(q['delta'])] for q in v] for n, v in pairs.items()},
            'calls': calls, 'combinations': len(rows), 'rows': rows, 'catalog_status': census['status'],
            'catalog_word_pairs': other,
            'scope': 'LOCAL-ONLY; every Lemma 5.8 pair of O and P; one call per pair (P1-P9 deterministic given the pair)'}


def order_reversal(model, caps=None):
    """471.3 knob: the standard pipeline under the printed order and with clause (B) reversed."""
    from . import complete_old_rows
    caps = caps or KNOB_CAPS; out = {'id': model['id']}
    for mode in ('printed', 'reversed'):
        with engine.clause_b_reversed(mode == 'reversed'):
            a = complete_old_rows.audit_model(model, caps=caps)
        cat = a.get('catalog', {}); chron = a.get('chronologies', {})
        steps = lambda name: [{k: s.get(k) for k in ('rank', 'catalog_index', 'named_words', 'action', 'compatible_before',
                                                     'word_compatible_after', 'retained_tiles', 'stored_tiles', 'leaf')}
                              for s in (chron.get(name) or {}).get('steps', [])]
        out[mode] = {'catalog_status': (cat.get('census') or {}).get('status'), 'catalog_words': (cat.get('census') or {}).get('word_count'),
                     'order_status': (cat.get('order') or {}).get('status'), 'order_indices': (cat.get('order') or {}).get('indices'),
                     'chronology': {n: {'status': (chron.get(n) or {}).get('status'), 'first_failed_rank': (chron.get(n) or {}).get('first_failed_rank'),
                                        'steps': steps(n)} for n in ('ledger_SKIP', 'source_every_E')},
                     'independent_ledger_fires': a.get('independent_ledger_fires'),
                     'ledger_unknown': a.get('local_ledger_unknown_fields'),
                     'ledger': _ledger_view(a.get('ledger') or {}), 'error': a.get('catalog_or_chronology_error')}
    return out


def knob_study(hosts_=KNOB_HOSTS, caps=None, checkpoint=lambda r: None):
    out = {'exists_calls': None, 'order_reversal': []}
    m3, sha = knob_host('legal-rows/473-I3')
    out['exists_calls'] = dict(exists_calls(m3, caps), fixture_sha256=sha); checkpoint(out)
    for name in hosts_:
        m, sha = knob_host(name)
        out['order_reversal'].append(dict(order_reversal(m, caps), fixture=name, fixture_sha256=sha)); checkpoint(out)
    return out


# ---------------------------------------------------------------- 481 GLOBAL-BLOCK truth test
# MW17 Section 6 goal at temperature one: SOME terminal assembly of the system has no
# tile at height h. "Tile at h" is a non-seed tile at y == h (a seed tile at h, as in
# 461-P1/P2, is not an h-successful path). Fair random growth first; then an exact
# place/forbid search over producible nowhere-h assemblies. LOCAL-ONLY measurement.
GLOBAL_BLOCK_HOSTS = ('legal-rows/473-I3', 'legal-rows/473-I1', 'legal-rows/477-R1',
                      'legal-rows/461-P1', 'legal-rows/461-P2')


def _at_h(S, p):
    return p[1] == S.h and p not in S.seed


def random_terminal(S, seed, *, tile_cap=100000, initial=None):
    """One fair run: from the full seed (or a producible `initial` assembly), every frontier
    attachment (site, canonical type) equally likely, until none is possible (temperature
    one). Returns the attachment order after `initial`; reaches_h counts the whole assembly."""
    import random
    from ..core import positive_successors
    PS = S.physical_system; rng = random.Random(seed)
    alpha = dict(PS.seed if initial is None else initial); order = []; items = []; where = {}; bysite = {}

    def offer(node):
        for q, u in positive_successors(PS, node):
            if q in alpha or (q, u) in where:
                continue
            where[(q, u)] = len(items); items.append((q, u)); bysite.setdefault(q, []).append((q, u))
    for node in alpha.items():
        offer(node)
    status = 'TERMINAL'
    while items:
        if len(order) >= tile_cap:
            status = 'TILE_CAP'; break
        q, u = items[rng.randrange(len(items))]
        alpha[q] = u; order.append((q, u))
        for c in bysite.pop(q):
            i = where.pop(c); last = items.pop()
            if i < len(items):
                items[i] = last; where[last] = i
        offer((q, u))
    hs = [p for p in alpha if _at_h(S, p)]
    return {'run_seed': seed, 'status': status, 'tiles': len(order), 'reaches_h': bool(hs),
            'h_tiles': len(hs), 'outside_box': sum(not S.inbox(p) for p, t in order),
            'max_y': max([p[1] for p in alpha]), 'order': order}


def verify_terminal(S, order):
    """Replay the attachment order literally from the seed and check no legal attachment remains."""
    from ..core import legal_attachments, replay_literal
    r = replay_literal(S.physical_system, order)
    left = next(legal_attachments(S.physical_system, r['assembly']), None)
    return {'replay_stop': r['stop'], 'births': len(r['retained_word']), 'producible': r['stop'] is None,
            'terminal': left is None, 'first_remaining_attachment': None if left is None else [left['position'], left['type']],
            'tile_at_h': any(_at_h(S, p) for p in r['assembly'])}


def possible_types(S, *, cap=2000000):
    """Superset of the canonical types any producible assembly can hold at each site:
    the (site, type) bond-walk closure from the seed inside the box. Sound for a system
    whose production is confined to the box (legal_endpoint_rows.path_boundary)."""
    from ..core import positive_successors
    PS = S.physical_system; poss = {}; stack = list(PS.seed.items()); seen = set(stack); n = 0
    while stack:
        node = stack.pop()
        for q, u in positive_successors(PS, node):
            if q in PS.seed or not S.inbox(q) or (q, u) in seen:
                continue
            n += 1
            if n > cap:
                raise RuntimeError('possible-type closure cap')
            seen.add((q, u)); poss.setdefault(q, set()).add(u); stack.append((q, u))
    return poss


def exact_global_block(S, *, node_cap=2000000, seconds=600, poss=None, initial=None):
    """Exact search for a terminal nowhere-h assembly (the GLOBAL-BLOCK goal).

    Branch on a frontier pair (q,u) of the current producible assembly alpha: either
    the target terminal T has u at q (place it), or T(q) != u (forbid (q,u)). A frontier
    site whose possible-type superset is {u} is placed without branching (T terminal and
    alpha <= T force q to be filled, and only u can fill it). A branch dies when a
    frontier site lies at height h (T would have to fill it), when every frontier pair is
    forbidden, or when a frontier site has no unforbidden possible type. alpha with an
    empty frontier is terminal. Memo key: 128-bit BLAKE2b digest of (alpha, forbidden
    pairs at empty sites); a digest collision is the only non-exact step.
    Complete exhaustion is a NO certificate under the box confinement premise of poss.
    initial: a producible start assembly (default the seed); the search is then over
    its terminal extensions.
    """
    import time
    from ..core import positive_successors
    PS = S.physical_system; start = time.process_time(); poss = possible_types(S) if poss is None else poss
    competing = sorted(q for q, v in poss.items() if len(v) > 1)
    stats = {'nodes': 0, 'decision_points': 0, 'branches': 0, 'memo_hits': 0, 'dead_h_frontier': 0,
             'dead_all_forbidden': 0, 'dead_no_type': 0, 'max_tiles': 0, 'decided_sites': set()}
    memo = set()

    def frontier(alpha):
        out = {}
        for node in alpha.items():
            for q, u in positive_successors(PS, node):
                if q not in alpha:
                    out.setdefault(q, set()).add(u)
        return out

    # iterative DFS over (alpha, forbidden, order)
    stack = [(dict(PS.seed if initial is None else initial), frozenset(), ())]
    while stack:
        if stats['nodes'] >= node_cap or time.process_time() - start >= seconds:
            return dict(_gb_stats(stats, competing), status='UNKNOWN_CAP', cpu_seconds=time.process_time() - start,
                        caps={'nodes': node_cap, 'cpu_seconds': seconds})
        alpha, forb, order = stack.pop()
        while True:  # forced closure
            fr = frontier(alpha); forced = None; dead = None
            for q, us in fr.items():
                if _at_h(S, q):
                    dead = 'dead_h_frontier'; break
                live = poss.get(q, set()) - {u for (r, u) in forb if r == q}
                if not live:
                    dead = 'dead_no_type'; break
                if forced is None and len(poss.get(q, ())) == 1:
                    forced = (q, next(iter(us)))
            if dead or forced is None:
                break
            alpha = dict(alpha); alpha[forced[0]] = forced[1]; order = order + (forced,)
        stats['nodes'] += 1; stats['max_tiles'] = max(stats['max_tiles'], len(order))
        if dead:
            stats[dead] += 1; continue
        forb = frozenset(c for c in forb if c[0] not in alpha)
        key = hashlib.blake2b(repr((sorted(alpha.items()), sorted(forb))).encode(), digest_size=16).digest()
        if key in memo:
            stats['memo_hits'] += 1; continue
        memo.add(key)
        if not fr:
            return dict(_gb_stats(stats, competing), status='YES_NOWHERE_H_TERMINAL', order=list(order),
                        cpu_seconds=time.process_time() - start)
        cand = sorted(((q, u) for q, us in fr.items() for u in us if (q, u) not in forb),
                      key=lambda c: (c[0][1], c[0][0], S.rank.get(c[1], 0)))
        if not cand:
            stats['dead_all_forbidden'] += 1; continue
        c = cand[0]; stats['decision_points'] += 1; stats['branches'] += 2; stats['decided_sites'].add(c[0])
        placed = dict(alpha); placed[c[0]] = c[1]
        stack.append((alpha, forb | {c}, order))          # T(q) != u
        stack.append((placed, forb, order + (c,)))         # T(q) == u, explored first
    return dict(_gb_stats(stats, competing), status='NO_COMPLETE_SEARCH', cpu_seconds=time.process_time() - start)


def _gb_stats(stats, competing):
    s = dict(stats); s['decided_sites'] = sorted(map(list, stats['decided_sites']))
    s['decided_site_count'] = len(stats['decided_sites'])
    return dict(s, competing_sites=len(competing), competing_site_list=[list(q) for q in competing])


def _conflicts(S, alpha, A):
    """First site of word A whose occupant in alpha has a different canonical type."""
    al = S.physical_system.aliases
    k = next((i for i, (p, t) in enumerate(A) if p in alpha and al.get(t, t) != alpha[p]), None)
    return None if k is None else {'index': k, 'site': list(A[k][0]), 'required': al.get(A[k][1], A[k][1]),
                                   'occupant': alpha[A[k][0]]}


def printed_vs_blocker(model, S, H, blocker_order, *, caps=None, search_caps=(200000, 60)):
    """Step 3: the printed SKIP chronology (complete_old_rows.audit_model) beside the blocker.

    For every REPLAY stage the assembly alpha^(n+1) is rebuilt by literal replay of the
    stored word E; each stage reports which members of the complete local H remain
    compatible. At the failed stage it reports the blocker's conflict sites and what
    alpha^(n+1) holds there, and runs exact_global_block from alpha^(n+1) (capped).
    """
    from . import complete_old_rows, actual_history as ah
    from ..core import replay_literal
    a = complete_old_rows.audit_model(model, caps=caps or KNOB_CAPS)
    chron = (a.get('chronologies') or {}).get('ledger_SKIP') or {}
    calls = {c['catalog_index']: c for c in a['catalog']['fixed_calls']}
    blocker = dict(S.physical_system.seed); blocker.update(dict(blocker_order))
    bconf = [_conflicts(S, blocker, A) for A in H]
    alpha = dict(S.physical_system.seed); stages = []
    for st in chron.get('steps', []):
        row = {'rank': st['rank'], 'named_words': st['named_words'], 'action': st['action'], 'leaf': st.get('leaf')}
        if st['action'] == 'REPLAY':
            cert = ah.replay_certificate(calls[st['catalog_index']]['certificate'])
            r = replay_literal(S.physical_system, cert['E'], initial=alpha); alpha = r['assembly']
            row.update(stored_tiles=len(cert['E']), retained_tiles=len(r['retained_word']))
        row['alpha_tiles'] = len(alpha) - len(S.physical_system.seed)
        row['H_compatible_after'] = [n for n, A in enumerate(H) if _conflicts(S, alpha, A) is None]
        row['alpha_at_blocker_sites'] = [None if c is None else alpha.get(tuple(c['site'])) for c in bconf]
        row['alpha_tile_at_h'] = any(_at_h(S, p) for p in alpha)
        stages.append(row)
        if chron.get('first_failed_rank') == st['rank']:
            break
    final = dict(alpha); stage_words = []
    for st in chron.get('steps', [])[:len(stages)]:
        if st['action'] == 'REPLAY':
            stage_words += [tuple(x) for x in hosts._word(st['retained_word'])]
    out = {'chronology_status': chron.get('status'), 'first_failed_rank': chron.get('first_failed_rank'),
           'stages': stages, 'blocker_conflicts': bconf,
           'blocker_compatible_with_final_alpha': all(blocker.get(p, t) == t for p, t in final.items()),
           'final_alpha_tiles': len(final) - len(S.physical_system.seed)}
    try:
        poss = possible_types(S)
        out['exact_from_final_alpha'] = {k: v for k, v in exact_global_block(
            S, node_cap=search_caps[0], seconds=search_caps[1], poss=poss, initial=final).items() if k != 'competing_site_list'}
        x = out['exact_from_final_alpha']
        if x['status'].startswith('YES'):
            x['verification_from_seed'] = verify_terminal(S, stage_words + [tuple(c) for c in x['order']])
    except RuntimeError as e:
        out['exact_from_final_alpha'] = {'status': 'UNKNOWN_POSSIBLE_TYPE_CAP', 'error': str(e)}
    return out


def global_block(name, *, runs=1000, tile_cap=100000, census_caps=(500000, 60, 5000), search_caps=(200000, 60), model=None):
    """GLOBAL-BLOCK on one fixture: complete local H, fair random terminals, exact search
    when sampling finds no nowhere-h terminal, and the printed chronology for YES hosts."""
    import collections
    from . import actual_history as ah, legal_endpoint_rows, shift4_zs
    model, sha = knob_host(name) if model is None else (model, hashlib.sha256(fixture_text(model).encode()).hexdigest())
    S = shift4_zs.system(model)
    census = ah.local_first_height(S, node_cap=census_caps[0], seconds=census_caps[1], max_words=census_caps[2])
    H = [hosts._word(w['path']) for w in census['words']]
    named = {n: ah.physical_key(S, hosts._word(w)) for n, w in model['paths'].items()}
    out = {'fixture': name, 'fixture_sha256': sha, 'id': model['id'], 'h': S.h, 'box': S.box,
           'seed_tiles_at_h': sum(p[1] == S.h for p in S.seed),
           'H': {'status': census['status'], 'members': len(H), 'lengths': [len(A) for A in H],
                 'named': [[n for n, k in named.items() if k == ah.physical_key(S, A)] for A in H],
                 'zone_cut_prefixes': census['zone_cut_prefixes'], 'nodes': census['nodes']},
           'box_path_boundary': legal_endpoint_rows.path_boundary(S, node_cap=200000, seconds=20)['status']}
    rows = [random_terminal(S, s, tile_cap=tile_cap) for s in range(runs)]
    yes = [r for r in rows if not r['reaches_h'] and r['status'] == 'TERMINAL']
    sig = collections.Counter()
    for r in yes:
        al = dict(S.physical_system.seed); al.update(dict(r['order']))
        sig[json.dumps(sorted({json.dumps(c, sort_keys=True) for c in (_conflicts(S, al, A) for A in H) if c}))] += 1
    out['sampling'] = {'runs': runs, 'run_seeds': [0, runs - 1], 'rule': 'uniform over frontier (site, canonical type) pairs, temperature 1',
                       'status_counts': dict(collections.Counter(r['status'] for r in rows)),
                       'nowhere_h_terminals': len(yes), 'reaching_h': sum(r['reaches_h'] for r in rows),
                       'sizes': {'min': min(r['tiles'] for r in rows), 'max': max(r['tiles'] for r in rows)},
                       'outside_box_runs': sum(r['outside_box'] > 0 for r in rows),
                       'nowhere_h_run_seeds': [r['run_seed'] for r in yes][:200],
                       'blocker_signatures': [{'conflicts': [json.loads(c) for c in json.loads(k)], 'runs': v}
                                              for k, v in sig.most_common(10)],
                       'distinct_blocker_signatures': len(sig),
                       'runs_table': [{k: r[k] for k in ('run_seed', 'status', 'tiles', 'reaches_h', 'h_tiles', 'outside_box', 'max_y')} for r in rows]}
    if yes:
        b = min(yes, key=lambda r: (r['tiles'], r['run_seed']))
        al = dict(S.physical_system.seed); al.update(dict(b['order']))
        out['blocker'] = {'run_seed': b['run_seed'], 'tiles': b['tiles'], 'order': b['order'],
                          'verification': verify_terminal(S, b['order']),
                          'conflict_per_H_member': [_conflicts(S, al, A) for A in H]}
        v = out['blocker']['verification']
        out['status'] = 'YES' if v['producible'] and v['terminal'] and not v['tile_at_h'] else 'UNKNOWN_BLOCKER_VALIDATION'
        try:
            out['printed_vs_blocker'] = printed_vs_blocker(model, S, H, b['order'], search_caps=search_caps)
        except (KeyError, ValueError, TypeError, AssertionError) as e:
            out['printed_vs_blocker'] = {'status': 'UNKNOWN_PRINTED_CHRONOLOGY', 'error': type(e).__name__ + ': ' + str(e)}
    else:
        if out['box_path_boundary'] != 'COMPLETE_PATH_BOUNDARY_NO_EXIT':
            out['exact'] = {'status': 'UNKNOWN_NOT_BOX_CONFINED'}
        else:
            out['exact'] = {k: v for k, v in exact_global_block(S, node_cap=search_caps[0], seconds=search_caps[1]).items()}
        st = out['exact']['status']
        out['status'] = 'YES' if st.startswith('YES') else 'NO' if st == 'NO_COMPLETE_SEARCH' else 'UNKNOWN'
    return out


def global_block_main(argv=None):
    """Receipt writer: one gzip JSON per host under --out-dir (refuses overwrite)."""
    import argparse, gzip, subprocess
    from . import actual_history as ah
    from ..results import snapshot
    p = argparse.ArgumentParser(description='481 GLOBAL-BLOCK truth test')
    p.add_argument('--out-dir', required=True); p.add_argument('--runs', type=int, default=1000)
    p.add_argument('--hosts', nargs='*', default=list(GLOBAL_BLOCK_HOSTS))
    a = p.parse_args(argv); d = Path(a.out_dir); d.mkdir(parents=True, exist_ok=True)
    head = subprocess.check_output(['git', '-C', str(Path(__file__).resolve().parents[2]), 'rev-parse', 'HEAD'], text=True).strip()
    for name in a.hosts:
        target = d / (name.split('/')[-1] + '.json.gz')
        if target.exists():
            raise ValueError('refusing receipt overwrite: ' + str(target))
        before = ah.source_manifest()
        rec = {'source_commit': head, 'source_before': before, 'scope': 'LOCAL-ONLY measurement, not proof'}
        rec['result'] = global_block(name, runs=a.runs)
        rec['source_after'] = ah.source_manifest()
        rec['status'] = rec['result']['status'] if rec['source_after'] == before else 'INVALIDATED_SOURCE_CHANGE'
        target.write_bytes(gzip.compress((json.dumps(snapshot(rec), sort_keys=True, default=str) + '\n').encode(), mtime=0))
        r = rec['result']; s = r['sampling']
        print(name, rec['status'], 'H', r['H']['members'], r['H']['status'], 'nowhere-h %d/%d' % (s['nowhere_h_terminals'], s['runs']),
              'blocker', r.get('blocker', {}).get('tiles'), 'printed', (r.get('printed_vs_blocker') or {}).get('chronology_status'),
              'exact-from-alpha', ((r.get('printed_vs_blocker') or {}).get('exact_from_final_alpha') or {}).get('status'))


# ---------------------------------------------------------------- 482 abstract AMBIENT-BLOCK obstructions
# Literal transcriptions of the PLAN G-b row tables (no REP pair on any of them). Each type
# has one designated position; the plan checkers assert that every positive attachment lands
# there, and path_boundary re-measures confinement on the box spanned by those positions.
AMBIENT_HOSTS = ('AB-B1', 'AB-C4', 'AB-B3.1', 'AB-H2', 'AB-H2vis', 'AB-H3')
_AB_SOURCES = {
    'AB-B1': ('[historical locator omitted]', '8c4a77a2aa80ba5fe3087a559f9e1e7dc7fd1a901318e2f67d93f8ca0c7ee17c', 'P r03 B1 (26 types)'),
    'AB-C4': ('[historical locator omitted]', '8c4a77a2aa80ba5fe3087a559f9e1e7dc7fd1a901318e2f67d93f8ca0c7ee17c', 'P r03 C4 (13 types)'),
    'AB-B3.1': ('[historical locator omitted]', 'eb464e1fdf992914bfba1ddfed67ff7a00ea22536b88e75d3122a43185837f9d', 'D r04 B3.1 (22 types)'),
    'AB-H2': ('[historical locator omitted]', 'a6bab50af6ad9e522f26a3164d81af7f5bc72bb2264b0eb314c2babae817c631',
              'F r05 B1.1 H2 (28 types); F r06 B3 AMBIENT-BLOCK obstruction is on this system'),
    'AB-H2vis': ('[historical locator omitted]', 'b53940886b52801a25224613d1fcfd81b32646ba735a388b366a5421af3252f0',
                 'P r06 B1.4 H2_vis (34 types); P r06 B3.1 AMBIENT-BLOCK obstruction is on this system'),
    'AB-H3': ('[historical locator omitted]', '3e4899279f07418ff4b8897303605b125c676737bdd413afaa1273e677af1134', 'F r06 B1.2 H3 (35 types)'),
}
_AB_TAIL = [(0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (2, -1), (1, -1), (0, -1), (0, -2), (1, -2),
            (2, -2), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3)]


def _ab_rows(name):
    """{type: (position, [N,E,S,W])}, seed type, h, ell2, rank order (types listed first rank lower)."""
    T = {}
    def add(t, xy, ports):
        T[t] = (xy, [None if g == '0' else g for g in ports.split()])
    if name == 'AB-B1':
        for row in ('S -1 0 0 s 0 0', 'A 0 0 0 a 0 s', 'B 1 0 0 b 0 a', 'C 2 0 p c 0 b', 'D 3 0 d 0 0 c',
                    'E 3 1 e 0 d q', 'F 3 2 0 0 e f', 'G 2 2 0 f 0 g', 'H 1 2 0 g t 0', 'I 1 1 t 0 z x',
                    'Z 1 0 z 0 0 0', 'J 2 1 u q p 0', 'U 2 2 v 0 u 0', 'V 2 3 w 0 v 0', 'W 2 4 0 0 w 0',
                    'X 0 1 x1 x 0 0', 'Y 0 2 x2 0 x1 0', 'K 0 3 x3 0 x2 0', 'L 0 4 0 0 x3 0',
                    'E_R 3 1 0 0 r q', 'D_R 3 0 r 0 0 r1', 'C_R 2 0 0 r1 0 0', 'D_T 3 0 t1 0 0 c',
                    'E_T 3 1 0 0 t1 t2', 'J_T 2 1 0 t2 t3 0', 'C_T 2 0 t3 0 0 0'):
            t, x, y, *g = row.split(); add(t, (int(x), int(y)), ' '.join(g))
        return T, 'S', 4, 1, list(T)
    if name == 'AB-C4':
        add('S', (-2, 0), '0 s 0 0'); add('A', (-1, 0), '0 a 0 s'); add('B', (0, 0), '0 g 0 a')
        for b in (1, 0):  # rank C_1 < C_0 (r03 C4)
            add('C%d' % b, (1, 0), 'c%d 0 0 g' % b); add('D%d' % b, (1, 1), '0 0 c%d d%d' % (b, b))
            add('E%d' % b, (0, 1), 'h%d d%d f%d 0' % (b, b, b)); add('Z%d' % b, (0, 0), 'f%d 0 0 0' % b)
            add('H%d' % b, (0, 2), '0 0 h%d 0' % b)
        return T, 'S', 2, -1, list(T)
    if name == 'AB-B3.1':
        for row in ('S -3 -1 0 s 0 0', 'T -2 -1 0 t 0 s', 'U -1 -1 u z 0 t', 'A -1 0 0 a u 0', 'B 0 0 0 0 b a',
                    'V 0 -1 b v 0 z', 'W 1 -1 w 0 0 v', 'C 1 0 0 g w 0'):
            t, x, y, *g = row.split(); add(t, (int(x), int(y)), ' '.join(g))
        for b in (1, 0):  # rank D_1 < D_0 (r04 B3.1.2)
            add('D_%d' % b, (2, 0), '0 d_%d 0 g' % b); add('E_%d' % b, (3, 0), 'e_%d 0 0 d_%d' % (b, b))
            add('F_%d' % b, (3, 1), '0 0 e_%d f_%d' % (b, b)); add('G_%d' % b, (2, 1), '0 f_%d 0 g_%d' % (b, b))
            add('H_%d' % b, (1, 1), 'h_%d g_%d z_%d 0' % (b, b, b)); add('Z_%d' % b, (1, 0), 'z_%d 0 0 0' % b)
            add('L_%d' % b, (1, 2), '0 0 h_%d 0' % b)
        return T, 'S', 2, -1, list(T)
    if name == 'AB-H2':
        add('S', (-2, 0), '0 s 0 0'); add('A', (-1, 0), '0 a 0 s'); add('B', (0, 0), '0 g 0 a')
        for b in (0, 1):
            add('C%d' % b, (1, 0), 'c%d 0 0 g' % b); add('D%d' % b, (1, 1), '0 0 c%d d%d' % (b, b))
            add('E%d' % b, (0, 1), 'h d%d f%d 0' % (b, b)); add('Z%d' % b, (0, 0), 'f%d 0 0 0' % b)
        ports = ['0 n1 h 0', '0 n2 0 n1', '0 0 n3 n2', 'n3 0 n4 0', 'n4 0 n5 0', 'n5 0 0 n6', '0 n6 0 n7', '0 n7 n8 0',
                 'n8 n9 0 0', '0 n10 0 n9', '0 n11 0 n10', 'n12 0 0 n11', 'n13 0 n12 0', 'n14 0 n13 0', 'n15 0 n14 0',
                 'n16 0 n15 0', '0 0 n16 0']
        for i, (xy, g) in enumerate(zip(_AB_TAIL, ports), 1):
            add('N%d' % i, xy, g)
        return T, 'S', 3, -1, list(T)
    if name == 'AB-H2vis':
        pos = {'S': (-3, 0), 'A': (-2, 0), 'B': (-1, 0), 'C': (0, 0), 'D0': (1, 0), 'E0': (1, 1), 'F0': (0, 1),
               'D1': (1, 0), 'E1': (1, 1), 'F1': (0, 1), 'H0': (0, 2), 'T0': (0, 3), 'Z1': (0, 0), 'X': (0, 0),
               'U': (0, 1), 'V': (-1, 1), 'Z': (-1, 0)}
        pos.update({'N%d' % k: q for k, q in enumerate(_AB_TAIL, 1)})
        routes = [['S', 'A', 'B', 'C', 'D0', 'E0', 'F0', 'H0', 'T0'],
                  ['S', 'A', 'B', 'C', 'D1', 'E1', 'F1'] + ['N%d' % k for k in range(1, 18)], ['F1', 'Z1'], ['B', 'X', 'U', 'V', 'Z']]
        ports = {t: [None] * 4 for t in pos}
        for r in routes:
            for t, v in zip(r, r[1:]):
                d = 'NESW'.index(engine.heading(pos[t], pos[v]))
                lab = 'g' if {t, v} in ({'C', 'D0'}, {'C', 'D1'}) else 'a' if {t, v} in ({'B', 'C'}, {'B', 'X'}) else t + '-' + v
                for tile, side in ((t, d), (v, (d + 2) % 4)):
                    assert ports[tile][side] in (None, lab); ports[tile][side] = lab
        T = {t: (pos[t], ports[t]) for t in pos}
        order = [t for t in T if t != 'D0']; order.insert(order.index('D1') + 1, 'D0')  # rank D1 < D0
        return T, 'S', 3, -3, order
    if name == 'AB-H3':
        rows = [('S', (-2, 0), '0 s 0 0'), ('A', (-1, 0), '0 a 0 s'), ('B', (0, 0), '0 b 0 a'), ('C', (1, 0), '0 g 0 b'),
                ("C'", (1, 0), "x' 0 0 b")]
        for b in (0, 1):
            rows += [('D%d' % b, (2, 0), 'e%d 0 0 g' % b), ('E%d' % b, (2, 1), '0 0 e%d f%d' % (b, b)),
                     ('F%d' % b, (1, 1), 'n%d f%d z%d 0' % (b, b, b)), ('Z%d' % b, (1, 0), 'z%d 0 0 0' % b)]
        rows += [('H0', (1, 2), 't0 0 n0 0'), ('T0', (1, 3), '0 0 t0 0'), ('X', (1, 1), "0 0 x' y"), ('Y', (0, 1), '0 y z 0'),
                 ('Z', (0, 0), 'z 0 0 0'), ('N1', (1, 2), '0 m1 n1 0')]
        tail = [(2, 2), (3, 2), (3, 1), (3, 0), (3, -1), (2, -1), (1, -1), (1, -2), (2, -2), (3, -2), (4, -2), (4, -1),
                (4, 0), (4, 1), (4, 2), (4, 3)]
        tp = ['0 m2 0 m1', '0 0 m3 m2', 'm3 0 m4 0', 'm4 0 m5 0', 'm5 0 0 m6', '0 m6 0 m7', '0 m7 m8 0', 'm8 m9 0 0',
              '0 m10 0 m9', '0 m11 0 m10', 'm12 0 0 m11', 'm13 0 m12 0', 'm14 0 m13 0', 'm15 0 m14 0', 'm16 0 m15 0', '0 0 m16 0']
        rows += [('N%d' % k, xy, g) for k, (xy, g) in enumerate(zip(tail, tp), 2)]
        for t, xy, g in rows:
            add(t, xy, g)
        return T, 'S', 3, -1, list(T)
    raise ValueError('unknown ambient obstruction ' + name)


def ambient_obstruction(name):
    """Fixture model of one abstract AMBIENT-BLOCK obstruction (LOCAL-ONLY, abstract scope)."""
    T, seed, h, ell2, order = _ab_rows(name)
    for t, (xy, ports) in T.items():  # designated-coordinate invariance (finite support)
        for d, g in enumerate(ports):
            if g is None:
                continue
            q = engine.add(xy, engine.DIRS['NESW'[d]])
            for v, (vxy, vp) in T.items():
                if vp[(d + 2) % 4] == g and vxy != q:
                    raise AssertionError(('coordinate', name, t, v))
    xs = [xy[0] for xy, _ in T.values()]; ys = [xy[1] for xy, _ in T.values()]
    src, sha, label = _AB_SOURCES[name]
    return {'schema_version': 'zs-local-full-table-v1', 'id': name, 'table_NESW': {t: r[1] for t, r in T.items()},
            'rank': {t: n for n, t in enumerate(order)}, 'seed': [[*T[seed][0], seed]], 'K': len({tuple(r[1]) for r in T.values()}),
            'm': 1, 'h': h, 'ell2': ell2, 'zone': {'kind': 'box', 'box': [min(xs), max(xs), min(ys), max(ys)]},
            'paths': {}, 'designated_positions': {t: list(r[0]) for t, r in T.items()},
            'scope': 'LOCAL-ONLY abstract AMBIENT-BLOCK obstruction (PLAN G-b row); no REP pair, no frame; box = span of designated positions',
            'provenance': {'source': 'plan:' + src, 'source_sha256': sha, 'label': label,
                           'generator': 'sim/mw17/isolated_late_host.py:ambient_obstruction'}}


# ---------------------------------------------------------------- 482 SHORTCUT-GREEDY
def forced_closure(S, alpha, poss):
    """Place every frontier pair whose site has a single possible type, to a fixed point."""
    from ..core import positive_successors
    alpha = dict(alpha); order = []
    while True:
        step = None
        for node in list(alpha.items()):
            for q, u in positive_successors(S.physical_system, node):
                if q not in alpha and len(poss.get(q, ())) == 1:
                    step = (q, u); break
            if step:
                break
        if step is None:
            return alpha, order
        alpha[step[0]] = step[1]; order.append(step)


def recorded_pair(S, A):
    """The recorded fixed call pair of a word (actual_history.one_fixed_call: first (j,i))."""
    pairs = engine.rep_pairs(S, A, S.m)[0]
    return min(pairs, key=lambda p: (p['j'], p['i'])) if pairs else None


def ancestry_to_h(S, alpha):
    """A seed-rooted positive-bond path inside alpha ending at a non-seed tile at h (BFS)."""
    from collections import deque
    PS = S.physical_system; goal = [p for p in alpha if _at_h(S, p)]
    if not goal:
        return None
    prev = {p: None for p in PS.seed}; dq = deque(PS.seed)
    while dq:
        p = dq.popleft()
        if _at_h(S, p):
            path = []
            while p not in PS.seed:
                path.append((p, alpha[p])); p = prev[p]
            return path[::-1]
        for d, v in engine.DIRS.items():
            q = engine.add(p, v)
            if q in alpha and q not in prev and PS.bond_strength(alpha[p], alpha[q], 'NESW'.index(d)) > 0:
                prev[q] = p; dq.append(q)
    return None


def _shortcut_label(S, alpha, A, i, j):
    """483 labels for the shortcut type(A[j+1]) at A[i+1] against alpha (A compatible):
    PREFIX_UNREPLAYABLE, CONCORDANT (same canonical type), RECEIVER_NATIVE (A[i+1] already
    holds A's own type), GLUE_MISMATCH, else AVAILABLE."""
    from ..core import replay_literal
    PS = S.physical_system; al = PS.aliases
    if any(p in alpha and alpha[p] != al.get(t, t) for p, t in A[:i + 1]):
        return 'PREFIX_UNREPLAYABLE'
    typ = al.get(A[j + 1][1], A[j + 1][1])
    if typ == al.get(A[i + 1][1], A[i + 1][1]):
        return 'CONCORDANT'
    if A[i + 1][0] in alpha:
        return 'RECEIVER_NATIVE' if alpha[A[i + 1][0]] == al.get(A[i + 1][1], A[i + 1][1]) else 'SITE_FOREIGN'
    r = replay_literal(PS, A[:i + 1], initial=alpha)
    if r['stop'] is not None:
        return 'PREFIX_UNREPLAYABLE'
    return 'AVAILABLE' if PS.strength(r['assembly'], A[i + 1][0], typ)[0] >= PS.temperature else 'GLUE_MISMATCH'


def glue_pairs(S, A):
    """Every (i,j), i<j, whose edges A[i]->A[i+1] and A[j]->A[j+1] have the same direction
    and the same glue on that face (type(A[j+1]) bonds to A[i] at A[i+1])."""
    out = []
    edge = [(engine.heading(A[k][0], A[k + 1][0]), S.types[A[k][1]][engine.heading(A[k][0], A[k + 1][0])]) for k in range(len(A) - 1)]
    for i in range(len(A) - 1):
        for j in range(i + 1, len(A) - 1):
            if edge[i] == edge[j] and edge[i][1] is not None:
                out.append((i, j))
    return out


def _member_audit(S, alpha, A):
    pr = recorded_pair(S, A)
    row = {'recorded_pair': None if pr is None else [pr['i'], pr['j']],
           'label': 'NO_REP_PAIR' if pr is None else _shortcut_label(S, alpha, A, pr['i'], pr['j'])}
    if row['label'] != 'AVAILABLE':
        reps = [(q['i'], q['j']) for q in engine.rep_pairs(S, A, S.m)[0]]
        row['rep_pairs'] = len(reps)
        row['rechoice_rep_fix'] = next(([i, j] for i, j in sorted(reps) if _shortcut_label(S, alpha, A, i, j) == 'AVAILABLE'), None)
        gp = glue_pairs(S, A); row['glue_pairs'] = len(gp)
        row['rechoice_glue_fix'] = next(([i, j] for i, j in gp if _shortcut_label(S, alpha, A, i, j) == 'AVAILABLE'), None)
    return row


def shortcut_greedy(S, H, poss, *, max_rounds=200):
    """Deterministic SHORTCUT-GREEDY. alpha := forced closure of the seed. While some member
    of the complete H is compatible with alpha: over the compatible members with a REP pair,
    ordered by the recorded pair's i and then catalog index (earliest i first), take the first
    whose shortcut is AVAILABLE: grow P[0..i] (literal replay), then place type(P[j+1]) at P[i+1].
    Only the recorded pair is used for the choice. Every compatible member of every round is
    audited with the 483 labels and whether another REP pair, or any equal-directed-glue pair,
    would be AVAILABLE. Each shortcut is followed by forced closure."""
    import collections
    from ..core import replay_literal
    PS = S.physical_system; al = PS.aliases
    alpha, forced = forced_closure(S, dict(PS.seed), poss)
    rounds = []; reason = None; history = list(forced)
    for _ in range(max_rounds):
        if any(_at_h(S, p) for p in alpha):
            reason = 'FORCED_GROWTH_REACHES_H'; break
        comp = [n for n, A in enumerate(H) if _conflicts(S, alpha, A) is None]
        if not comp:
            break
        audit = {n: _member_audit(S, alpha, H[n]) for n in comp}
        order = sorted((n for n in comp if audit[n]['recorded_pair']), key=lambda n: (audit[n]['recorded_pair'][0], n))
        attempted = []; chosen = None
        for n in order:
            attempted.append(n)
            if audit[n]['label'] == 'AVAILABLE':
                chosen = n; break
        rd = {'compatible': comp, 'audit': audit, 'attempted': attempted}
        if chosen is None:
            reason = 'NO_REP_PAIR' if not order else audit[order[0]]['label']
            rounds.append(dict(rd, failure=reason)); break
        A = H[chosen]; i, j = audit[chosen]['recorded_pair']
        r = replay_literal(PS, A[:i + 1], initial=alpha)
        site = A[i + 1][0]; typ = al.get(A[j + 1][1], A[j + 1][1])
        grown = [(p, t) for p, t in r['retained_word'] if p not in alpha]
        beta = dict(r['assembly']); beta[site] = typ
        starts = [m for m, B in enumerate(H) if (site, typ) in [(p, al.get(t, t)) for p, t in B] and _conflicts(S, beta, B) is None]
        beta, forced = forced_closure(S, beta, poss)
        history += grown + [(site, typ)] + forced
        rounds.append(dict(rd, member=chosen, pair=[i, j], grown_prefix_tiles=len(grown), shortcut=[list(site), typ],
                           replaces=al.get(A[i + 1][1], A[i + 1][1]), shortcut_at_h=_at_h(S, site),
                           shortcut_starts_H_members=starts, forced_after=len(forced)))
        alpha = beta
    else:
        reason = 'ROUND_CAP'
    remaining = [n for n, A in enumerate(H) if _conflicts(S, alpha, A) is None]
    att = collections.Counter(); allc = collections.Counter(); rep_fix = collections.Counter(); glue_fix = collections.Counter()
    for rd in rounds:
        for n, row in rd['audit'].items():
            allc[row['label']] += 1
            if row['label'] != 'AVAILABLE':
                rep_fix[row['label']] += row.get('rechoice_rep_fix') is not None
                glue_fix[row['label']] += row.get('rechoice_glue_fix') is not None
        for n in rd['attempted']:
            att[rd['audit'][n]['label']] += 1
    return {'alpha': alpha, 'order': history, 'rounds': rounds, 'loop_failure': reason, 'compatible_after': remaining,
            'label_counts': {'attempted': dict(att), 'all_compatible': dict(allc),
                             'fixed_by_other_REP_pair': dict(rep_fix), 'fixed_by_equal_glue_pair': dict(glue_fix)},
            'choice_rule': 'earliest recorded-pair i, then catalog index; recorded pair = first (j,i) REP pair'}


def shortcut_host(name, *, model=None, runs=200, census_caps=(500000, 60, 5000), search_caps=(200000, 60)):
    """SHORTCUT-GREEDY on one host, with fair random completions and the exact search."""
    import collections
    from . import actual_history as ah, legal_endpoint_rows, shift4_zs
    model, sha = knob_host(name) if model is None else (model, hashlib.sha256(fixture_text(model).encode()).hexdigest())
    S = shift4_zs.system(model)
    census = ah.local_first_height(S, node_cap=census_caps[0], seconds=census_caps[1], max_words=census_caps[2])
    H = [hosts._word(w['path']) for w in census['words']]
    out = {'host': name, 'fixture_sha256': sha, 'id': model['id'], 'h': S.h, 'zone': model['zone'],
           'H': {'status': census['status'], 'members': len(H), 'lengths': [len(A) for A in H],
                 'zone_cut_prefixes': census['zone_cut_prefixes'],
                 'recorded_pairs': [None if p is None else [p['i'], p['j'], list(p['delta'])] for p in (recorded_pair(S, A) for A in H)]},
           'boundary': legal_endpoint_rows.path_boundary(S, node_cap=200000, seconds=20)['status'] if S.box else 'UNSUPPORTED_ZONE_KIND'}
    if census['status'] != 'COMPLETE_LOCAL_H':
        return dict(out, status='SG-UNKNOWN', reason='H_CATALOG_' + census['status'])
    try:
        poss = possible_types(S); out['possible_types'] = 'COMPLETE'
    except RuntimeError:
        poss = {}; out['possible_types'] = 'CAP_NO_FORCED_CLOSURE'
    g = shortcut_greedy(S, H, poss); alpha = g.pop('alpha')
    out['greedy'] = dict(g, alpha_tiles=len(alpha) - len(S.physical_system.seed), verification=verify_terminal(S, g['order']) if g['order'] else None)
    out['greedy']['alpha_producible'] = out['greedy']['verification']['producible'] if g['order'] else True
    rows = [random_terminal(S, s, initial=alpha) for s in range(runs)]
    ok = [r for r in rows if r['status'] == 'TERMINAL' and not r['reaches_h']]
    out['completions'] = {'runs': runs, 'nowhere_h': len(ok), 'reaching_h': sum(r['reaches_h'] for r in rows),
                          'status_counts': dict(collections.Counter(r['status'] for r in rows)),
                          'outside_zone_runs': sum(r['outside_box'] > 0 for r in rows)}
    x = exact_global_block(S, node_cap=search_caps[0], seconds=search_caps[1], poss=poss, initial=alpha) if poss else {'status': 'UNKNOWN_NO_POSSIBLE_TYPES'}
    out['exact_from_alpha'] = {k: v for k, v in x.items() if k not in ('competing_site_list', 'decided_sites')}
    if x['status'].startswith('YES'):
        out['exact_from_alpha']['verification_from_seed'] = verify_terminal(S, g['order'] + [tuple(c) for c in x['order']])
    some = bool(ok) or x['status'].startswith('YES')
    hit = [r for r in rows if r['reaches_h']]
    if not g['compatible_after'] and not hit and g['loop_failure'] is None:
        out['status'] = 'SG-YES'
    elif some:
        out['status'] = 'SG-SOME'
    else:
        out['status'] = 'SG-FAIL'
    out['first_reason'] = g['loop_failure'] or (('COMPLETION_REACHES_H_OUTSIDE_H' if not g['compatible_after'] else 'COMPATIBLE_MEMBER_REMAINS') if hit else None)
    if hit:
        w = min(hit, key=lambda r: (r['tiles'], r['run_seed'])); beta = dict(alpha); beta.update(dict(w['order']))
        path = ancestry_to_h(S, beta); keys = {ah.physical_key(S, A) for A in H}
        first = next((n for n, (p, t) in enumerate(path) if p[1] == S.h), None) if path else None
        out['witness'] = {'run_seed': w['run_seed'], 'completion_tiles': w['tiles'], 'assembly_tiles': len(beta) - len(S.physical_system.seed),
                          'completion_order': w['order'], 'path_to_h': path,
                          'path_in_old_H': None if path is None else ah.physical_key(S, path[:first + 1]) in keys,
                          'path_outside_zone': None if path is None else any(not S.inbox(p) for p, t in path),
                          'verification': verify_terminal(S, g['order'] + [tuple(c) for c in w['order']])}
    return out


def shortcut_main(argv=None):
    """482 receipts: GLOBAL-BLOCK on the obstructions and SHORTCUT-GREEDY on every host."""
    import argparse, gzip, subprocess
    from . import actual_history as ah
    from ..results import snapshot
    p = argparse.ArgumentParser(description='482 shortcut study')
    p.add_argument('--out-dir', required=True); p.add_argument('--task', choices=('global', 'shortcut'), required=True)
    p.add_argument('--hosts', nargs='*'); p.add_argument('--runs', type=int, default=200)
    p.add_argument('--source-commit', help='commit of a pinned `git archive <commit> sim` snapshot this code runs from')
    a = p.parse_args(argv); d = Path(a.out_dir); d.mkdir(parents=True, exist_ok=True)
    head = a.source_commit or subprocess.check_output(['git', '-C', str(Path(__file__).resolve().parents[2]), 'rev-parse', 'HEAD'], text=True).strip()
    for name in a.hosts:
        model = frame_prefix(name.split('/')[-1]) if name.startswith('frame-prefix/') else None
        target = d / ('%s-%s.json.gz' % (a.task, name.split('/')[-1]))
        if target.exists():
            raise ValueError('refusing receipt overwrite: ' + str(target))
        before = ah.source_manifest(); rec = {'source_commit': head, 'source_before': before, 'scope': 'LOCAL-ONLY measurement, not proof'}
        rec['result'] = global_block(name, runs=a.runs, model=model) if a.task == 'global' else shortcut_host(name, runs=a.runs, model=model)
        rec['source_after'] = ah.source_manifest()
        rec['status'] = rec['result']['status'] if rec['source_after'] == before else 'INVALIDATED_SOURCE_CHANGE'
        target.write_bytes(gzip.compress((json.dumps(snapshot(rec), sort_keys=True, default=str) + '\n').encode(), mtime=0))
        r = rec['result']
        print(name, rec['status'], r.get('first_reason') or r.get('reason') or '', 'H', r['H']['members'], r['H']['status'], flush=True)


# ---------------------------------------------------------------- 486 CONF-CALL => GLOBAL-BLOCK
def t_cycle():
    """Pro 485-pro-S312 section 2 instance T_cycle (CLAIMED), literal transcription."""
    T = {}
    seed = sorted({(-4, y) for y in range(8)} | {(x, 7) for x in range(-4, 10)} | {(9, y) for y in range(2, 8)}
                  | {(x, 0) for x in range(-4, 9)} | {(x, 5) for x in range(-4, 1)})
    sk = {p: 'K_%d_%d' % p for p in seed}
    for p in seed:
        T[sk[p]] = [None] * 4
    for p in seed:
        for d, (dx, dy) in (('N', (0, 1)), ('E', (1, 0))):
            q = (p[0] + dx, p[1] + dy)
            if q in sk:
                lab = 'k_%d_%d_%s' % (p[0], p[1], d)
                T[sk[p]]['NESW'.index(d)] = lab; T[sk[q]]['NESW'.index(engine.OPP[d])] = lab
    T[sk[(-4, 6)]][1] = 's'
    def add(t, N=None, E=None, S=None, W=None):
        T[t] = [N, E, S, W]
    add('L0', E='ellg', W='s'); add('L1', E='a', W='ellg'); add('A', E='g', W='a')
    for b in (0, 1):
        add('N_%d' % b, E='x_%d' % b, S='t_%d' % b, W='g')
    add('Z', W='g')
    ya = {0: 4, 1: 2}; da = {0: 3, 1: 1}
    for a in (0, 1):
        y0 = ya[a]
        add('C_%d_6' % a, W='x_%d' % a, S='v_%d_5' % a)
        for y in range(y0 + 1, 6):
            add('C_%d_%d' % (a, y), N='v_%d_%d' % (a, y), S='v_%d_%d' % (a, y - 1))
        add('C_%d_%d' % (a, y0), N='v_%d_%d' % (a, y0), E='w_%d_2' % a)
        for x in range(2, 7):
            add('R_%d_%d' % (a, x), W='w_%d_%d' % (a, x), E='w_%d_%d' % (a, x + 1))
        add('B_%d' % a, W='w_%d_7' % a, E='g')
    dg = lambda b, r: 't_%d' % b if r == 0 else 'dglue_%d_%d' % (b, r)
    for b in (0, 1):
        for r in (1, 2, 3):
            add('T_%d_%d' % (b, r), N=dg(b, r - 1), S=dg(b, r), E='turn_%d_%d' % (b, r))
        for d in (1, 3):
            add('U_%d_%d' % (b, d), W='turn_%d_%d' % (b, d), E='out_%d_%d' % (b, d))
            add('V_%d_%d_1' % (b, d), W='out_%d_%d' % (b, d), N='up_%d_%d_2' % (b, d))
            for y in range(2, 12):
                add('V_%d_%d_%d' % (b, d, y), S='up_%d_%d_%d' % (b, d, y), N='up_%d_%d_%d' % (b, d, y + 1))
            add('H_%d_%d' % (b, d), S='up_%d_%d_12' % (b, d))
    return {'schema_version': 'zs-local-full-table-v1', 'id': 'T_cycle', 'table_NESW': T, 'rank': {t: n for n, t in enumerate(T)},
            'seed': [[p[0], p[1], sk[p]] for p in seed], 'K': len({tuple(r) for r in T.values()}), 'm': 2, 'h': 12, 'ell2': -5,
            'zone': {'kind': 'box', 'box': [-4, 10, 0, 12]}, 'paths': {},
            'scope': 'LOCAL-ONLY transcription of the CLAIMED instance T_cycle (485-pro-S312 section 2)',
            'provenance': {'source': 'plan:plans/conj14/case3/485-pro-S312.md#2@ec4207386',
                           'generator': 'sim/mw17/isolated_late_host.py:t_cycle'}}


def own_calls(S, H, *, max_pairs=8):
    """Every REP pair of every H member with its Lemma 5.10 call over the complete H
    (history.lemma_510_bounded, as actual_history.one_fixed_call) and its own word E
    replayed from the seed as far as it is legal: nowhere-h? conflicts with the member?"""
    from . import history
    from ..core import replay_literal
    D = tuple(H); out = []
    for n, A in enumerate(H):
        rows = []
        for pr in sorted(engine.rep_pairs(S, A, S.m)[0], key=lambda p: (p['j'], p['i']))[:max_pairs]:
            try:
                cert, _ = history.lemma_510_bounded(S, D, A, pr)
            except (AssertionError, ValueError, KeyError, IndexError) as e:
                rows.append({'pair': [pr['i'], pr['j']], 'error': type(e).__name__ + ': ' + str(e)}); continue
            row = {'pair': [pr['i'], pr['j']], 'delta': list(pr['delta']), 'leaf': cert.get('leaf'), 'class': hosts.classify_call(cert),
                   'good': ord2_good(cert)}
            E = cert.get('E')
            if E:
                r = replay_literal(S.physical_system, [(tuple(p), t) for p, t in E])
                al = r['assembly']
                row.update(E_tiles=len(E), E_word=[(tuple(p), t) for p, t in E], replayed=len(r['retained_word']), own_nowhere_h=not any(_at_h(S, p) for p in al),
                           own_conflicts=_conflicts(S, al, A) is not None, own_word=[(tuple(p), t) for p, t in r['retained_word']])
            rows.append(row)
        out.append({'member': n, 'tiles': len(A), 'calls': rows,
                    'legal_call': any(c.get('good') for c in rows),
                    'own_conflict': any(c.get('good') and c.get('own_nowhere_h') and c.get('own_conflicts') for c in rows)})
    return out


def ord2_good(cert):
    from . import ord2
    return bool(ord2.good(cert))


def own_words_block(S, H, calls, *, cap=20000, require_good=True):
    """OWN-WORDS: some order of members' own legal-call words, each replayed as far as legal
    on the current assembly, gives a nowhere-h assembly conflicting with every member of H
    (then every terminal extension is nowhere-h). DFS over orders, memo on the assembly."""
    from ..core import replay_literal
    words = [c['own_word'] for m in calls for c in m['calls'] if (c.get('good') or not require_good) and c.get('own_word')]
    PS = S.physical_system; seen = set(); stack = [(dict(PS.seed), ())]; nodes = 0
    while stack:
        alpha, used = stack.pop(); nodes += 1
        if nodes > cap:
            return {'status': 'UNKNOWN_CAP', 'nodes': nodes, 'words': len(words)}
        key = frozenset(alpha.items())
        if key in seen:
            continue
        seen.add(key)
        if any(_at_h(S, p) for p in alpha):
            continue
        if all(_conflicts(S, alpha, A) is not None for A in H):
            return {'status': 'YES', 'order': list(used), 'nodes': nodes, 'words': len(words), 'tiles': len(alpha) - len(PS.seed)}
        for k, w in enumerate(words):
            if k in used:
                continue
            r = replay_literal(PS, w, initial=alpha)
            if len(r['assembly']) > len(alpha):
                stack.append((r['assembly'], used + (k,)))
    return {'status': 'NO', 'nodes': nodes, 'words': len(words)}


def blocker_kind(S, H, alpha, calls=None):
    """Per-member conflict of a blocker: SHORTCUT_COPY (occupant = type(P[j+1]) at P[i+1] for a
    REP pair), OWN_WORD (occupant site/type lies on some member's own legal-call word),
    DEAD_COMPETITOR (occupant type lies on no H member), OTHER."""
    al = S.physical_system.aliases; kinds = []
    own = {(p, al.get(t, t)) for m in (calls or []) for c in m['calls'] if c.get('good') for p, t in c.get('own_word', [])}
    ontypes = {al.get(t, t) for A in H for p, t in A}
    for A in H:
        c = _conflicts(S, alpha, A)
        site, occ = tuple(c['site']), c['occupant']
        pairs = engine.rep_pairs(S, A, S.m)[0]
        if any(A[q['i'] + 1][0] == site and al.get(A[q['j'] + 1][1], A[q['j'] + 1][1]) == occ for q in pairs):
            kinds.append('SHORTCUT_COPY')
        elif (site, occ) in own:
            kinds.append('OWN_WORD')
        elif occ not in ontypes:
            kinds.append('DEAD_COMPETITOR')
        else:
            kinds.append('OTHER')
    return kinds


def random_confcall_system(rng, ident, *, h_range=(3, 6), width=9, max_types=30, walled=False, pair_prob=1.0, walks_range=(1, 4), inherit_pair=False, pump_branch=0.0, two_roots=False):
    """A small random temperature-1 system aimed at the CONF-CALL filter (m = 1, ell x = 1/2).

    Seed: one tile at (-1,0) exporting E. One to four random self-avoiding walks first reach
    height h at their last tile (the first leaves the seed east across ell); later walks branch
    from a random tile of an earlier walk. Every walk edge gets a private glue, then with
    probability pair_prob per walk one pair of its east edges with dx >= 3, |dy| <= 3 is identified
    (a candidate Lemma 5.8 pair), and up to six random competitor types are added: one input
    face copying an existing positive glue, other faces null or an existing glue. The box is
    [-2, width] x [-3, h]. walled=True adds a seed frame on the box boundary (private seed
    glues, null exposed faces; the root (-1,0) bonds to it at (-2,0)), so every production is
    confined to the interior, as with T_cycle's seed walls. Glue matching is position-free, so
    production is whatever the table allows; the caller filters."""
    h = rng.randint(*h_range); box = [-2, width, -3, h]
    table = {'S0': [None, 'g0', None, None]}; glue_n = [1]; occupied = {(-1, 0)}; seed = [[-1, 0, 'S0']]
    if walled:
        box = [-2, width + 1, -3, h + 1]
        ring = [(x, box[2]) for x in range(box[0], box[1] + 1)] + [(box[1], y) for y in range(box[2] + 1, box[3] + 1)] + \
               [(x, box[3]) for x in range(box[1] - 1, box[0] - 1, -1)] + [(box[0], y) for y in range(box[3] - 1, box[2], -1)]
        if walled == 'open_top':  # 493 addendum 4: seed strictly below h (a U-shaped frame up to h-1)
            east = [(box[1], y) for y in range(h - 1, box[2] - 1, -1)]
            ring = east + [(x, box[2]) for x in range(box[1] - 1, box[0] - 1, -1)] + [(box[0], y) for y in range(box[2] + 1, h)]
        for k, q in enumerate(ring):
            table['F%d' % k] = [None] * 4; occupied.add(q); seed.append([q[0], q[1], 'F%d' % k])
        for k, (q, r) in enumerate(zip(ring, ring[1:])):
            d = engine.heading(q, r); lab = 'f%d' % k
            table['F%d' % k]['NESW'.index(d)] = lab; table['F%d' % (k + 1)]['NESW'.index(engine.OPP[d])] = lab
        kroot = ring.index((-2, 0)); table['F%d' % kroot][1] = 'f_root'; table['S0'][3] = 'f_root'
    inbox = lambda p: box[0] <= p[0] <= box[1] and box[2] <= p[1] <= box[3] and p not in occupied
    def fresh():
        glue_n[0] += 1; return 'g%d' % glue_n[0]
    walks = []; pair_end = {}; first_pair = None
    def walk(start, prev_type, d0, in_glue, extra=(), wts_map=None):
        path = []; p = start; t_prev = prev_type; d = d0; glue = in_glue; used = set(occupied) | set(extra)
        for _ in range(60):
            if p in used or not inbox(p):
                return None
            t = 'T%d' % len(table); table[t] = [None] * 4
            table[t]['NESW'.index(engine.OPP[d])] = glue; used.add(p); path.append((p, t))
            if p[1] == h:
                for q, _ in path:
                    occupied.add(q)
                occupied.update(extra)
                return path
            opts = [e for e in 'NESW' if engine.add(p, engine.DIRS[e]) not in used and inbox(engine.add(p, engine.DIRS[e]))]
            if not opts:
                return None
            wts = [(wts_map or {'N': 3, 'E': 3, 'S': 1, 'W': 1})[e] for e in opts]
            e = rng.choices(opts, wts)[0]; glue = fresh(); table[t]['NESW'.index(e)] = glue
            p = engine.add(p, engine.DIRS[e]); d = e
        return None
    for attempt in range(rng.randint(*walks_range)):
        if not walks:
            snap = {k: list(v) for k, v in table.items()}
            w = walk((0, 0), 'S0', 'E', 'g0')
        elif two_roots and len(walks) == 1:
            # 493 addendum 2: a second, disjoint root (south face of the seed tile), so that no
            # single member's word need meet every member of H.
            snap = {k: list(v) for k, v in table.items()}; table['S0'][2] = 'g0s'
            w = walk((-1, -1), 'S0', 'S', 'g0s')
        elif pump_branch and first_pair and rng.random() < pump_branch:
            # 486d bias toward P8a: a branch from the pumped copy of the first walk's period
            # (w[:b+1] then w[a+1..k] + delta), steered west/south so its back-translate tends
            # to collide with the prefix, the seed or the lower ell line.
            w0, a, b = first_pair; dl = engine.sub(w0[b][0], w0[a][0]); k = rng.randint(a + 1, b)
            shifted = [engine.add(q, dl) for q, _ in w0[a + 1:k + 1]]
            if any(not inbox(q) for q in shifted) or len(set(shifted)) < len(shifted) or any(q[1] >= h for q in shifted):
                continue
            p, t = engine.add(w0[k][0], dl), w0[k][1]
            free = [e for e in 'NESW' if table[t]['NESW'.index(e)] is None and engine.add(p, engine.DIRS[e]) not in occupied
                    and engine.add(p, engine.DIRS[e]) not in shifted]
            if not free:
                continue
            e = rng.choice(free); snap = {k2: list(v) for k2, v in table.items()}
            g = fresh(); table[t]['NESW'.index(e)] = g
            w = walk(engine.add(p, engine.DIRS[e]), t, e, g, extra=shifted, wts_map={'N': 2, 'E': 1, 'S': 2, 'W': 3})
        else:
            base = rng.choice(walks)
            if len(base) < 2:
                continue
            if inherit_pair:
                lo = pair_end.get(id(base), 0)
                if lo >= len(base) - 1:
                    continue
                k = rng.randrange(lo, len(base) - 1)
            else:
                k = rng.randrange(len(base) - 1)
            p, t = base[k]
            free = [e for e in 'NESW' if table[t]['NESW'.index(e)] is None and engine.add(p, engine.DIRS[e]) not in occupied]
            if not free:
                continue
            e = rng.choice(free); snap = {k2: list(v) for k2, v in table.items()}
            g = fresh(); table[t]['NESW'.index(e)] = g
            w = walk(engine.add(p, engine.DIRS[e]), t, e, g)
        if w is None:
            table.clear(); table.update(snap); continue
        walks.append(w)
        if inherit_pair and (len(walks) == 1 or (two_roots and len(walks) == 2 and w[0][0] == (-1, -1))):
            # 486d bias: place the first walk's pair now and branch only after it, so every branch
            # path inherits a candidate Lemma 5.8 pair.
            east = [k for k in range(len(w) - 1) if w[k + 1][0] == engine.add(w[k][0], (1, 0)) and w[k][0][0] >= 1]
            cand = [(a, b) for a in east for b in east if b > a and w[b][0][0] - w[a][0][0] >= 3 and abs(w[b][0][1] - w[a][0][1]) <= 3]
            if not cand:
                return None
            a, b = rng.choice(cand); g = table[w[a][1]][1]
            table[w[b][1]][1] = g; table[w[b + 1][1]][3] = g; pair_end[id(w)] = b + 1
            if len(walks) == 1:
                first_pair = (w, a, b)
        if sum(not t.startswith('F') for t in table) > max_types:
            break
    if not walks:
        return None
    for w in (walks if not inherit_pair else [x for x in walks if id(x) not in pair_end]):
        if rng.random() < pair_prob:
            east = [k for k in range(len(w) - 1) if w[k + 1][0] == engine.add(w[k][0], (1, 0)) and w[k][0][0] >= 1]
            cand = [(a, b) for a in east for b in east if w[b][0][0] - w[a][0][0] >= 3 and abs(w[b][0][1] - w[a][0][1]) <= 3]
            if cand:
                a, b = rng.choice(cand); g = table[w[a][1]][1]
                table[w[b][1]][1] = g; table[w[b + 1][1]][3] = g
    glues = sorted({(d, x) for t, r in table.items() if not t.startswith('F') for d, x in enumerate(r) if x is not None and x != 'f_root'})
    for _ in range(rng.randint(0, 6)):
        if sum(not t.startswith('F') for t in table) >= max_types:
            break
        d, x = rng.choice(glues); row = [None] * 4; row[(d + 2) % 4] = x
        if rng.random() < .4:
            d2, x2 = rng.choice(glues)
            if (d2 + 2) % 4 != (d + 2) % 4:
                row[d2] = x2
        table['Z%d' % len(table)] = row
    if sum(not t.startswith('F') for t in table) < 5:
        return None
    return {'schema_version': 'zs-local-full-table-v1', 'id': ident, 'table_NESW': table, 'rank': {t: n for n, t in enumerate(table)},
            'seed': seed, 'walled': walled, 'K': len({tuple(r) for r in table.values()}), 'm': 1, 'h': h, 'ell2': 1,
            'zone': {'kind': 'box', 'box': box}, 'paths': {},
            'scope': 'LOCAL-ONLY random CONF-CALL search system (486)', 'provenance': {'generator': 'sim/mw17/isolated_late_host.py:random_confcall_system'}}


def confcall_eval(model, *, exact_caps=(200000, 10)):
    """Filter and decide one system: confined, H complete and nonempty, every member a GOOD
    legal call whose own word (replayed from the seed) is nowhere-h and conflicts with it;
    then GLOBAL-BLOCK by exact search and the OWN-WORDS / FOREIGN split."""
    from . import actual_history as ah, legal_endpoint_rows, shift4_zs
    try:
        S = shift4_zs.system(model)
    except ValueError as e:
        return {'stage': 'SYSTEM', 'error': str(e)}
    c = ah.local_first_height(S, node_cap=20000, seconds=2, max_words=200)
    if c['status'] != 'COMPLETE_LOCAL_H' or not c['word_count']:
        return {'stage': 'H', 'H': c['status'], 'words': c['word_count']}
    if legal_endpoint_rows.path_boundary(S, node_cap=20000, seconds=2)['status'] != 'COMPLETE_PATH_BOUNDARY_NO_EXIT':
        return {'stage': 'CONFINED'}
    H = [hosts._word(w['path']) for w in c['words']]
    if any(not engine.rep_pairs(S, A, S.m)[0] for A in H):
        return {'stage': 'REP', 'H': len(H)}
    calls = own_calls(S, H)
    if not all(m['legal_call'] for m in calls):
        return {'stage': 'CALL', 'H': len(H)}
    out = {'stage': 'CONF-CALL', 'H': len(H), 'types': len(model['table_NESW'])}
    if not all(m['own_conflict'] for m in calls):
        return dict(out, stage='CONF-CALL-ONLY')
    out['stage'] = 'KEPT'
    try:
        poss = possible_types(S)
    except RuntimeError:
        return dict(out, decision='UNKNOWN_POSSIBLE_TYPE_CAP')
    x = exact_global_block(S, node_cap=exact_caps[0], seconds=exact_caps[1], poss=poss)
    out['exact'] = {k: x.get(k) for k in ('status', 'decision_points', 'branches', 'nodes', 'competing_sites')}
    if x['status'].startswith('YES'):
        v = verify_terminal(S, x['order'])
        alpha = dict(S.physical_system.seed); alpha.update(dict(x['order']))
        ow = own_words_block(S, H, calls)
        out.update(decision='YES' if v['producible'] and v['terminal'] and not v['tile_at_h'] else 'UNKNOWN_VALIDATION',
                   blocker_tiles=len(x['order']), blocker_kinds=blocker_kind(S, H, alpha, calls), own_words=ow['status'],
                   split='OWN-WORDS' if ow['status'] == 'YES' else 'FOREIGN' if ow['status'] == 'NO' else 'UNKNOWN')
    else:
        out['decision'] = 'NO' if x['status'] == 'NO_COMPLETE_SEARCH' else 'UNKNOWN'
    return out


def confcall_search(n, seed, *, walled, exact_caps=(200000, 10)):
    """n random systems (random_confcall_system, run seed `seed`), filtered and decided."""
    import collections, random, time
    rng = random.Random(seed); stages = collections.Counter(); kept = []; no = []; t0 = time.process_time()
    for k in range(n):
        width = rng.randint(6, 11)
        m = random_confcall_system(rng, 'R%d-%d-%d' % (seed, int(walled), k), width=width, walled=walled,
                                   max_types=rng.randint(5, 30))
        if m is None:
            stages['GEN_NONE'] += 1; continue
        r = confcall_eval(m, exact_caps=exact_caps); stages[r['stage']] += 1
        if r['stage'] in ('KEPT', 'CONF-CALL-ONLY'):
            row = dict(r, id=m['id'], nonseed_types=sum(not t.startswith('F') and t != 'S0' for t in m['table_NESW']))
            kept.append(row)
            if r.get('decision') == 'NO':
                no.append(dict(row, model=m))
    dec = collections.Counter((r['stage'], r.get('decision'), r.get('split')) for r in kept)
    kinds = collections.Counter(k for r in kept if r.get('decision') == 'YES' for k in r.get('blocker_kinds', []))
    return {'n': n, 'seed': seed, 'walled': walled, 'stages': dict(stages),
            'kept_decisions': {' / '.join(map(str, k)): v for k, v in dec.items()},
            'kept_H_sizes': dict(collections.Counter(r['H'] for r in kept if r['stage'] == 'KEPT')),
            'yes_blocker_kinds_per_member': dict(kinds),
            'no_instances': sorted(no, key=lambda r: (r['nonseed_types'], r['H'])),
            'kept': kept, 'cpu_seconds': time.process_time() - t0}


def confcall_main(argv=None):
    """486 receipts: T_cycle reproduction (--task tcycle) or the random CONF-CALL search (--task search)."""
    import argparse, gzip, subprocess
    from . import actual_history as ah
    from ..results import snapshot
    p = argparse.ArgumentParser(description='486 CONF-CALL study')
    p.add_argument('--out', required=True); p.add_argument('--task', choices=('tcycle', 'search', 'ownorder', 'leaf-hosts', 'leaf-search', 'leaf-mutate', 'leaf-separator-random', 'force-p9', 'check-497'), required=True)
    p.add_argument('--n', type=int, default=1000); p.add_argument('--seeds', type=int, nargs='*', default=[0])
    p.add_argument('--source-commit'); p.add_argument('--fixtures', nargs='*', default=[])
    a = p.parse_args(argv); target = Path(a.out)
    if target.exists():
        raise ValueError('refusing receipt overwrite')
    head = a.source_commit or subprocess.check_output(['git', '-C', str(Path(__file__).resolve().parents[2]), 'rev-parse', 'HEAD'], text=True).strip()
    before = ah.source_manifest(); rec = {'source_commit': head, 'source_before': before, 'scope': 'LOCAL-ONLY measurement, not proof'}
    if a.task == 'tcycle':
        rec['result'] = tcycle_check()
    elif a.task == 'ownorder':
        rec['result'] = {'hosts': [dict(own_order_test(h), host=h) for h in GLOBAL_BLOCK_HOSTS]
                         + [dict(own_order_test(model=t_cycle()), host='conf-call/T_cycle')]}
    elif a.task == 'leaf-hosts':
        rec['result'] = {'hosts': [leaf_order_host(h, model=frame_prefix(h.split('/')[-1]) if h.startswith('frame-prefix/') else None)
                                   for h in leaf_order_hosts()]}
    elif a.task == 'leaf-search':
        rec['result'] = {'runs': [leaf_order_search(a.n, s, walled=w) for s in a.seeds for w in (False, True)]}
    elif a.task == 'leaf-separator-random':
        rec['result'] = {'runs': [separator_random(a.n, s, walled=w, gen=g) for s in a.seeds for w in (False, True, 'open_top')
                                  for g in (None, TWO_ROOT_GEN)]}
    elif a.task == 'force-p9':
        rec['result'] = {'runs': [force_p9(a.n, s, blocker=b) for s in a.seeds for b in (False, True, 'late')]}
    elif a.task == 'check-497':
        rec['result'] = check_497(a.fixtures)
    elif a.task == 'leaf-mutate':
        rec['result'] = {'runs': [leaf_order_mutate(a.n, s, bases=tuple(a.fixtures) or MUTATE_BASES) for s in a.seeds]}
    else:
        rec['result'] = {'runs': [confcall_search(a.n, s, walled=w) for s in a.seeds for w in (False, True)]}
    rec['source_after'] = ah.source_manifest()
    rec['status'] = 'MEASURED' if rec['source_after'] == before else 'INVALIDATED_SOURCE_CHANGE'
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(gzip.compress((json.dumps(snapshot(rec), sort_keys=True, default=str) + '\n').encode(), mtime=0))
    print(rec['status'])


def tcycle_check():
    """486(a): T_cycle facts of 485-pro-S312 sections 2.3, 2.4, 5, 6 plus own-call words."""
    from . import actual_history as ah, legal_endpoint_rows, shift4_zs
    from ..core import replay_literal
    m = t_cycle(); S = shift4_zs.system(m); PS = S.physical_system; al = PS.aliases
    c = ah.local_first_height(S, node_cap=100000, seconds=20, max_words=100); H = [hosts._word(w['path']) for w in c['words']]
    facts = {'types': len(m['table_NESW']), 'seed_tiles': len(m['seed']), 'H_status': c['status'], 'H_size': len(H),
             'H_lengths': [len(A) for A in H], 'H_receivers': [[A[3][1], A[-1][1]] for A in H],
             'boundary': legal_endpoint_rows.path_boundary(S, node_cap=100000, seconds=10)['status'],
             'rep_pairs': [[[q['i'], q['j'], list(q['delta'])] for q in engine.rep_pairs(S, A, S.m)[0]] for A in H],
             'equal_glue_pairs': [len(glue_pairs(S, A)) for A in H]}
    calls = own_calls(S, H)
    facts['calls'] = [{k: v for k, v in x.items() if k not in ('own_word', 'E_word')} for mm in calls for x in mm['calls']]
    facts['exists_good_call'] = [mm['legal_call'] for mm in calls]; facts['own_conflict'] = [mm['own_conflict'] for mm in calls]
    facts['own_words_block'] = own_words_block(S, H, calls)
    facts['own_words_block_any_call'] = own_words_block(S, H, calls, require_good=False)
    first = []
    for n, A in enumerate(H):
        q = engine.rep_pairs(S, A, S.m)[0][0]; i, j = q['i'], q['j']
        r = replay_literal(PS, A[:i + 1]); beta = dict(r['assembly']); beta[A[i + 1][0]] = al.get(A[j + 1][1], A[j + 1][1])
        comp = [k for k, B in enumerate(H) if _conflicts(S, beta, B) is None]
        labels = {k: _member_audit(S, beta, H[k]) for k in comp}
        first.append({'first_member': n, 'placed': [list(A[i + 1][0]), beta[A[i + 1][0]]], 'compatible_after': comp,
                      'labels_after': {k: v['label'] for k, v in labels.items()},
                      'stalls': bool(comp) and all(v['label'] != 'AVAILABLE' for v in labels.values())})
    facts['every_first_shortcut'] = first
    poss = possible_types(S); g = shortcut_greedy(S, H, poss); g.pop('alpha')
    facts['greedy'] = g
    az = [((-3, 6), 'L0'), ((-2, 6), 'L1'), ((-1, 6), 'A'), ((0, 6), 'Z')]
    alz = dict(PS.seed); alz.update(dict(az))
    facts['alpha_Z'] = dict(verify_terminal(S, az), conflicts=[_conflicts(S, alz, A) for A in H])
    facts['exact_global_block'] = {k: v for k, v in exact_global_block(S, node_cap=200000, seconds=60, poss=poss).items()
                                   if k not in ('competing_site_list', 'decided_sites')}
    checks = [('H complete with four members O_ab', c['status'] == 'COMPLETE_LOCAL_H' and len(H) == 4),
              ('productions confined', facts['boundary'] == 'COMPLETE_PATH_BOUNDARY_NO_EXIT'),
              ('one REP pair per member, Delta (8,y_a-6)', all(len(r) == 1 for r in facts['rep_pairs'])
               and sorted(tuple(r[0][2]) for r in facts['rep_pairs']) == [(8, -4), (8, -4), (8, -2), (8, -2)]),
              ('no other repeated directed glue', all(x == 1 for x in facts['equal_glue_pairs'])),
              ('every first shortcut stalls', all(f['stalls'] for f in first)),
              ('alpha_Z producible, terminal, nowhere-h, blocks all of H', facts['alpha_Z']['terminal'] and facts['alpha_Z']['producible']
               and not facts['alpha_Z']['tile_at_h'] and all(facts['alpha_Z']['conflicts']))]
    facts['checks'] = [{'claim': k, 'holds': bool(v)} for k, v in checks]
    facts['label'] = 'REPRODUCED' if all(v for k, v in checks) else 'MISMATCH: ' + next(k for k, v in checks if not v)
    return facts


def own_order_test(name=None, *, model=None, rechoice_cap=64, order_cap=120):
    """486c OWN-WORD ORDER TEST. Each member P of the complete local H has its recorded call
    (actual_history.one_fixed_call: first (j,i) REP pair, history.lemma_510_bounded over H) and
    its own stored word E_P. For EVERY order of H and both policies (ALL: replay every word;
    SKIP: replay only words of members still compatible), replay the words in turn from the
    current alpha as far as legal; record the orders whose final alpha is nowhere-h and
    conflicts with every member. Then the same with adaptive re-choice: each member may use any
    of its GOOD calls (product of choices <= rechoice_cap)."""
    import itertools
    from . import actual_history as ah, shift4_zs
    from ..core import replay_literal
    if model is None:
        model, _ = knob_host(name)
    S = shift4_zs.system(model); PS = S.physical_system
    c = ah.local_first_height(S, node_cap=500000, seconds=60, max_words=5000)
    H = [hosts._word(w['path']) for w in c['words']]
    named = {n: ah.physical_key(S, hosts._word(w)) for n, w in model['paths'].items()}
    calls = own_calls(S, H)
    rec = []
    for mm in calls:
        cs = [x for x in mm['calls'] if 'own_word' in x]
        rec.append(cs[0] if cs else None)
    out = {'id': model['id'], 'H_status': c['status'], 'H_size': len(H),
           'H_named': [[n for n, k in named.items() if k == ah.physical_key(S, A)] for A in H],
           'recorded_calls': [None if r is None else {k: r[k] for k in ('pair', 'leaf', 'class', 'good', 'E_tiles', 'own_conflicts', 'own_nowhere_h')} for r in rec],
           'good_calls_per_member': [sum(bool(x.get('good')) for x in mm['calls']) for mm in calls]}
    if c['status'] != 'COMPLETE_LOCAL_H' or len(H) > 5 or any(r is None for r in rec):
        return dict(out, status='UNSUPPORTED', reason='H incomplete, |H| > 5, or a member without a call word')

    def run(order, words, skip):
        alpha = dict(PS.seed)
        for n in order:
            if skip and _conflicts(S, alpha, H[n]) is not None:
                continue
            alpha = replay_literal(PS, words[n], initial=alpha)['assembly']
        ok = not any(_at_h(S, p) for p in alpha) and all(_conflicts(S, alpha, A) is not None for A in H)
        return ok, alpha
    # the stored words are the certificates' E (own_word is only E's legal replay from the seed)
    from . import history
    D = tuple(H); Ew = []
    for A in H:
        pr = sorted(engine.rep_pairs(S, A, S.m)[0], key=lambda p: (p['j'], p['i']))[0]
        cert, _ = history.lemma_510_bounded(S, D, A, pr); Ew.append([(tuple(p), t) for p, t in cert['E']])
    perms = list(itertools.permutations(range(len(H))))[:order_cap]
    res = {}
    for skip in (False, True):
        hits = []
        for o in perms:
            ok, _ = run(o, Ew, skip)
            if ok:
                hits.append(list(o))
        res['SKIP' if skip else 'ALL'] = {'orders_tested': len(perms), 'blocking_orders': hits}
    out['recorded_call_orders'] = res
    goods = []
    for A, mm in zip(H, calls):
        g = []
        for x in mm['calls']:
            if x.get('good'):
                pr = next(q for q in engine.rep_pairs(S, A, S.m)[0] if [q['i'], q['j']] == x['pair'])
                cert, _ = history.lemma_510_bounded(S, D, A, pr); g.append((x['pair'], [(tuple(p), t) for p, t in cert['E']]))
        goods.append(g)
    prod = 1
    for g in goods:
        prod *= max(len(g), 1)
    if all(goods) and prod <= rechoice_cap:
        hits = []
        for choice in itertools.product(*goods):
            W = [w for _, w in choice]
            for skip in (False, True):
                for o in perms:
                    if run(o, W, skip)[0]:
                        hits.append({'pairs': [p for p, _ in choice], 'order': list(o), 'policy': 'SKIP' if skip else 'ALL'})
        out['rechoice'] = {'choices': prod, 'blocking': hits[:50], 'blocking_count': len(hits)}
    else:
        out['rechoice'] = {'status': 'NOT_RUN', 'reason': 'some member has no GOOD call' if not all(goods) else 'choice product > cap', 'choices': prod}
    any_hit = res['ALL']['blocking_orders'] or res['SKIP']['blocking_orders'] or (out['rechoice'].get('blocking_count') or 0)
    out['status'] = 'ORDER_BLOCKS' if any_hit else 'NONE'
    if not any_hit:
        poss = possible_types(S); x = exact_global_block(S, node_cap=200000, seconds=60, poss=poss)
        if x['status'].startswith('YES'):
            alpha = dict(PS.seed); alpha.update(dict(x['order']))
            own = {(p, PS.aliases.get(t, t)) for w in Ew for p, t in w}
            out['foreign'] = {'blocker_tiles': len(x['order']), 'conflicts': [_conflicts(S, alpha, A) for A in H],
                              'conflict_tiles_on_own_words': [(tuple(cc['site']), cc['occupant']) in own for cc in (_conflicts(S, alpha, A) for A in H)],
                              'order': x['order']}
        else:
            out['foreign'] = {'exact': x['status']}
    return out



# ---------------------------------------------------------------- 486d LEAF-ORDER
LEAF_RANK = {'P8a': 0, 'P4': 1, 'P9': 2}


def printed_ranks(S, census):
    """Printed path-order rank of every catalog index (actual_history.ordered_catalog); None if unavailable."""
    from . import actual_history as ah
    order, _ = ah.ordered_catalog(S, census)
    if order.get('status') != 'COMPLETE_LOCAL_ORDER':
        return None, order.get('status')
    return {n: r for r, n in enumerate(order['indices'])}, order['status']


def member_words(S, H, calls):
    """Per member: the recorded call if GOOD, else its first GOOD call (None if none):
    pair, leaf, stored word E (as audit_model replays it) and its seed-alone replay."""
    out = []
    for mm in calls:
        cs = [x for x in mm['calls'] if 'E_word' in x]
        pick = cs[0] if cs and cs[0].get('good') else next((x for x in cs if x.get('good')), None)
        out.append(None if pick is None else {'pair': pick['pair'], 'leaf': pick['leaf'], 'recorded': pick is (cs[0] if cs else None),
                                              'E': pick['E_word'], 'E_tiles': pick['E_tiles'], 'own_word': pick['own_word']})
    return out


def conflict_matrix(S, H, words):
    """Row n: members whose path the seed-alone replay of member n's own word conflicts with."""
    PS = S.physical_system; rows = []
    for n, w in enumerate(words):
        alpha = dict(PS.seed); alpha.update(dict(w['own_word']))
        rows.append({'member': n, 'leaf': w['leaf'], 'pair': w['pair'], 'E_tiles': w['E_tiles'], 'replayed_from_seed': len(w['own_word']),
                     'blocks': [k for k, A in enumerate(H) if _conflicts(S, alpha, A) is not None]})
    return rows


def replay_order(S, H, words, order, *, skip=True):
    """Replay members' stored words in `order` from the seed (SKIP: only members still compatible),
    each as far as legal. Returns (blocks_all_and_nowhere_h, alpha, step log)."""
    from ..core import replay_literal
    PS = S.physical_system; alpha = dict(PS.seed); log = []; owner = {}
    for n in order:
        if skip and _conflicts(S, alpha, H[n]) is not None:
            log.append({'member': n, 'action': 'SKIPPED'}); continue
        r = replay_literal(PS, words[n]['E'], initial=alpha); alpha = r['assembly']; st = r['stop']
        stop = None if st is None else {'index': st.get('index'), 'position': st.get('position'), 'requested': st.get('requested_type'),
                                        'owner': st.get('owner_type'), 'reason': st.get('reason')}
        if st is not None and st.get('reason') == 'WRONG_OWNER':
            stop['separator'] = separator_record(S, H, words, n, st, owner)
        for ev in r['events']:
            if ev.get('action') == 'GROW':
                owner[tuple(ev['position'])] = (n, ev['index'])
        log.append({'member': n, 'action': 'REPLAY', 'retained': len(r['retained_word']), 'stored': len(words[n]['E']),
                    'stop': stop, 'own_blocked_after': _conflicts(S, alpha, H[n]) is not None})
    ok = not any(_at_h(S, p) for p in alpha) and all(_conflicts(S, alpha, A) is not None for A in H)
    return ok, alpha, log


def first_conflict_index(S, A, E):
    """c(P): the first index of word E whose site lies on P = A with a different canonical type (None if none)."""
    al = S.physical_system.aliases; on = {p: al.get(t, t) for p, t in A}
    return next((b for b, (q, t) in enumerate(E) if q in on and on[q] != al.get(t, t)), None)


def separator_record(S, H, words, n, st, owner):
    """494-pro-S317 LEAF-FIRST-STOP discriminator for the first stop of E_P (P = member n) on an
    occupied site: owner and current leaf, owner index a in E_W, request index b in E_P, the owner
    tile against the original P (NATIVE: on P with P's type; OFF_P: site off P; CONFLICT: on P
    with another type), c(P), and VIOLATION = b <= c(P) (or no c(P)) with the owner compatible with P."""
    al = S.physical_system.aliases; site = tuple(st['position']); o = st.get('owner_type')
    onP = {p: al.get(t, t) for p, t in H[n]}
    rel = 'OFF_P' if site not in onP else 'NATIVE' if onP[site] == o else 'CONFLICT'
    w, a = owner.get(site, ('seed', None))
    c = first_conflict_index(S, H[n], words[n]['E']); b = st['index']
    return {'current': n, 'current_leaf': words[n]['leaf'], 'owner_member': w,
            'owner_leaf': 'seed' if w == 'seed' else words[w]['leaf'], 'a': a, 'b': b, 'site': list(site),
            'owner_type': o, 'requested': st.get('requested_type'), 'owner_vs_P': rel, 'site_off_P': site not in onP,
            'c_P': c, 'violation': (c is None or b <= c) and rel != 'CONFLICT'}


SEPARATOR_CELLS = ('P8a->P8a', 'P8a->P4', 'P8a->P9', 'P4->P4', 'P4->P9', 'P9->P9', 'P4->P8a')


def separator_tally(S, H, words, orders, *, leaf_order_=None, keep=4):
    """Distinct first stops on occupied sites over the given orders (SKIP), keyed by the replay
    prefix, tallied per owner->current leaf cell: stops, violations, and in LEAF-ORDER alone."""
    import collections
    seen = {}; lo = tuple(leaf_order_) if leaf_order_ is not None else None
    for o in orders:
        _, _, log = replay_order(S, H, words, o)
        prefix = []
        for x in log:
            if x['action'] == 'REPLAY' and x['stop'] and 'separator' in x['stop']:
                key = (tuple(prefix), x['member'])
                rec = seen.setdefault(key, dict(x['stop']['separator'], prefix=list(prefix), in_leaf_order=False))
                if lo is not None and tuple(o) == lo:
                    rec['in_leaf_order'] = True
            prefix.append((x['member'], x['action']))
    cells = collections.defaultdict(lambda: {'stops': 0, 'violations': 0, 'leaf_order_stops': 0, 'leaf_order_violations': 0,
                                             'owner_vs_P': collections.Counter(), 'examples': []})
    for rec in seen.values():
        c = cells['%s->%s' % (rec['owner_leaf'], rec['current_leaf'])]
        c['stops'] += 1; c['violations'] += rec['violation']; c['owner_vs_P'][rec['owner_vs_P']] += 1
        c['leaf_order_stops'] += rec['in_leaf_order']; c['leaf_order_violations'] += rec['in_leaf_order'] and rec['violation']
        if rec['violation'] and len(c['examples']) < keep:
            c['examples'].append(rec)
    return {k: dict(v, owner_vs_P=dict(v['owner_vs_P'])) for k, v in sorted(cells.items())}


def leaf_order(words, ranks):
    """LEAF-ORDER: P8a-leaf members, then P4, then P9; ties by printed rank (catalog index if none)."""
    key = lambda n: (LEAF_RANK.get(words[n]['leaf'], 3), ranks[n] if ranks else n, n)
    return sorted(range(len(words)), key=key)


def leaf_order_report(S, H, census, words, *, any_cap=720):
    """LEAF-ORDER, the printed order (both SKIP) and, for |H|! <= any_cap, every order."""
    import itertools, math
    ranks, rank_status = printed_ranks(S, census)
    lo = leaf_order(words, ranks)
    ok, alpha, log = replay_order(S, H, words, lo)
    out = {'printed_order_status': rank_status, 'leaf_order': lo, 'leaf_order_blocks': ok}
    if not ok:
        left = [n for n in lo if _conflicts(S, alpha, H[n]) is None]
        first = left[0]; step = next(x for x in log if x['member'] == first)
        full = dict(S.physical_system.seed); full.update(dict(words[first]['own_word']))
        cc = _conflicts(S, full, H[first])
        site = None if cc is None else tuple(cc['site'])
        holder = None
        if site is not None and site in alpha:
            holder = [k for k in lo if any(p == site for p, t in words[k]['E'])]
        out['failure'] = {'left_compatible': left, 'first_left': first, 'its_step': step,
                          'own_conflict_site': None if cc is None else cc['site'],
                          'own_conflict_tile': None if cc is None else cc['occupant'],
                          'site_in_final_alpha': None if site is None else alpha.get(site),
                          'words_covering_site': holder}
    if ranks:
        po = sorted(range(len(H)), key=lambda n: ranks[n])
        out['printed_order'] = po; out['printed_order_blocks'] = replay_order(S, H, words, po)[0]
    orders = [lo] + ([out['printed_order']] if ranks else [])
    if math.factorial(len(H)) <= any_cap:
        perms = [list(o) for o in itertools.permutations(range(len(H)))]
        hits = [o for o in perms if replay_order(S, H, words, o)[0]]
        out['any_order'] = {'orders': math.factorial(len(H)), 'blocking': len(hits), 'first_blocking': hits[0] if hits else None}
        orders = perms
    out['separator_scope'] = 'all orders' if len(orders) > 2 or len(H) <= 2 else 'LEAF-ORDER and printed order'
    out['separator'] = separator_tally(S, H, words, orders, leaf_order_=lo)
    out['stop_graph'] = stop_graph_report(S, H, words, lo)
    out['rules'] = rules_report(S, H, words, ranks, lo)
    return out


def leaf_order_host(name=None, *, model=None):
    """486d on one host: member leaves, word lengths, conflict matrix, LEAF-ORDER / printed / any order."""
    from . import actual_history as ah, shift4_zs
    model, sha = knob_host(name) if model is None else (model, hashlib.sha256(fixture_text(model).encode()).hexdigest())
    S = host_system(model)
    c = ah.local_first_height(S, node_cap=500000, seconds=60, max_words=5000)
    out = {'host': name or model['id'], 'fixture_sha256': sha, 'H_status': c['status'], 'H_size': c['word_count'],
           'seed_below_h': seed_below_h(model)}
    if c['status'] != 'COMPLETE_LOCAL_H' or not c['word_count']:
        return dict(out, status='UNSUPPORTED_H')
    H = [hosts._word(w['path']) for w in c['words']]
    named = {n: ah.physical_key(S, hosts._word(w)) for n, w in model['paths'].items()}
    out['H_named'] = [[n for n, k in named.items() if k == ah.physical_key(S, A)] for A in H]
    calls = own_calls(S, H); words = member_words(S, H, calls)
    out['members'] = [None if w is None else {k: w[k] for k in ('pair', 'leaf', 'recorded', 'E_tiles')} for w in words]
    if any(w is None for w in words):
        return dict(out, status='NOT_ALL_GOOD', members_without_good_call=[n for n, w in enumerate(words) if w is None])
    out['conflict_matrix'] = conflict_matrix(S, H, words)
    out.update(leaf_order_report(S, H, c, words))
    out['status'] = 'LEAF-ORDER_BLOCKS' if out['leaf_order_blocks'] else 'LEAF-ORDER_FAILS'
    return out



def leaf_order_eval(model, *, exact_caps=(200000, 10), any_cap=720, census_caps=(20000, 2, 200), require_confined=True,
                    need_leaves=('P4', 'P8a')):
    """486d(2): CONF-CALL (tightened) plus |H| >= 3 with at least one P4-leaf and one P8a-leaf
    member; then LEAF-ORDER, the printed order, every order (|H|! <= any_cap) and exact GLOBAL-BLOCK."""
    from . import actual_history as ah, legal_endpoint_rows
    try:
        S = host_system(model)
    except ValueError:
        return {'stage': 'SYSTEM'}
    c = ah.local_first_height(S, node_cap=census_caps[0], seconds=census_caps[1], max_words=census_caps[2])
    if c['status'] != 'COMPLETE_LOCAL_H' or c['word_count'] < 3:
        return {'stage': 'H<3' if c['status'] == 'COMPLETE_LOCAL_H' else 'H'}
    confined = legal_endpoint_rows.path_boundary(S, node_cap=census_caps[0], seconds=census_caps[1])['status'] == 'COMPLETE_PATH_BOUNDARY_NO_EXIT'
    if require_confined and not confined:
        return {'stage': 'CONFINED'}
    H = [hosts._word(w['path']) for w in c['words']]
    if any(not engine.rep_pairs(S, A, S.m)[0] for A in H):
        return {'stage': 'REP'}
    calls = own_calls(S, H)
    if not all(m['legal_call'] for m in calls):
        return {'stage': 'CALL'}
    if not all(m['own_conflict'] for m in calls):
        return {'stage': 'OWN'}
    words = member_words(S, H, calls); leaves = [w['leaf'] for w in words]
    if any(x not in leaves for x in need_leaves):
        return {'stage': 'LEAVES', 'leaves': sorted(set(leaves))}
    out = {'stage': 'KEPT', 'H': len(H), 'leaves': leaves, 'types': sum(not t.startswith('F') for t in model['table_NESW']),
           'confined': confined, 'word_tiles': [w['E_tiles'] for w in words]}
    out.update(leaf_order_report(S, H, c, words, any_cap=any_cap))
    out['conflict_matrix'] = [m['blocks'] for m in conflict_matrix(S, H, words)]
    try:
        poss = possible_types(S); x = exact_global_block(S, node_cap=exact_caps[0], seconds=exact_caps[1], poss=poss)
        out['global_block'] = 'YES' if x['status'].startswith('YES') else 'NO' if x['status'] == 'NO_COMPLETE_SEARCH' and confined else 'UNKNOWN'
    except RuntimeError:
        out['global_block'] = 'UNKNOWN'
    if out['global_block'] == 'UNKNOWN' and out.get('any_order', {}).get('blocking'):
        out['global_block'] = 'YES_BY_OWN_ORDER'
    return out


def _walk_to_h(rng, table, start, d0, glue, used, inbox, h, fresh, new_type, wts, steps=80):
    """A random self-avoiding walk of fresh types from start (entered by direction d0 with glue)
    until it first reaches height h; returns the path or None (table rows added only on success)."""
    path = []; p = start; d = d0; rows = {}; used = set(used)
    for _ in range(steps):
        if p in used or not inbox(p):
            return None
        t = new_type(len(rows)); rows[t] = [None] * 4; rows[t]['NESW'.index(engine.OPP[d])] = glue
        used.add(p); path.append((p, t))
        if p[1] == h:
            table.update(rows); return path
        opts = [e for e in 'NESW' if engine.add(p, engine.DIRS[e]) not in used and inbox(engine.add(p, engine.DIRS[e]))]
        if not opts:
            return None
        e = rng.choices(opts, [wts[x] for x in opts])[0]; glue = fresh(); rows[t]['NESW'.index(e)] = glue
        p = engine.add(p, engine.DIRS[e]); d = e
    return None


def mutate_host_system(rng, base, H, ident, *, branches=(1, 3), competitors=(0, 4), lo=None, sources=None):
    """486d(2) biased generator: the pure random generator never yields a nonempty R+ (no P8a
    leaf), so mutate a host that has P8a and P4 members: one to three random branches of fresh
    types from a random tile of a random complete-H member (a free face of its type, to height h,
    avoiding every H cell), then up to four random competitor types copying an existing glue.
    Types are position-free, so a branch glue acts at every placement of that type. lo[a]: the
    least branch index on member a (past its first REP pair, so the branch path keeps a pair)."""
    import copy
    m = copy.deepcopy(base); table = m['table_NESW']; box = m['zone']['box']; h = m['h']
    occupied = {(x, y) for x, y, _ in m['seed']} | {p for A in H for p, _ in A}
    if sources is not None:  # branch from these words instead (e.g. P8a backward words W, to force S+ / P9)
        H, lo = [x[0] for x in sources], [x[1] for x in sources]
        occupied |= {p for A in H for p, _ in A}
    inbox = lambda p: box[0] <= p[0] <= box[1] and box[2] <= p[1] <= box[3]
    n = [0]
    def fresh():
        n[0] += 1; return 'mg%d' % n[0]
    made = []
    for b in range(rng.randint(*branches)):
        for attempt in range(40):
            a = rng.randrange(len(H)); A = H[a]; k0 = 1 if lo is None else lo[a]
            if k0 >= len(A) - 1:
                continue
            k = rng.randrange(k0, len(A) - 1); p, t = A[k]
            free = [e for e in 'NESW' if table[t]['NESW'.index(e)] is None and engine.add(p, engine.DIRS[e]) not in occupied
                    and inbox(engine.add(p, engine.DIRS[e]))]
            if not free:
                continue
            e = rng.choice(free); g = fresh(); table[t]['NESW'.index(e)] = g
            wts = {'N': 3, 'E': rng.choice((1, 2, 3)), 'S': 1, 'W': rng.choice((1, 2, 3))}
            w = _walk_to_h(rng, table, engine.add(p, engine.DIRS[e]), e, g, occupied, inbox, h, fresh,
                           lambda j, b=b: 'M%d_%d' % (b, j), wts, steps=300)
            if w is None:
                table[t]['NESW'.index(e)] = None; continue
            occupied.update(q for q, _ in w)
            made.append({'from': [list(p), t, e], 'source': a, 'member_index': k, 'tiles': len(w), 'cells': [list(q) for q, _ in w]}); break
    if not made:
        return None
    glues = sorted({(d, x) for t, r in table.items() for d, x in enumerate(r) if x is not None})
    for c in range(rng.randint(*competitors)):
        d, x = rng.choice(glues); row = [None] * 4; row[(d + 2) % 4] = x
        if rng.random() < .4:
            d2, x2 = rng.choice(glues)
            if (d2 + 2) % 4 != (d + 2) % 4:
                row[d2] = x2
        table['MZ%d' % c] = row
    m['rank'] = {t: r for r, t in enumerate(table)}; m['K'] = len({tuple(r) for r in table.values()}); m['id'] = ident
    m['paths'] = {}; m['provenance'] = {'generator': 'sim/mw17/isolated_late_host.py:mutate_host_system', 'base': base['id'], 'branches': made}
    m['scope'] = 'LOCAL-ONLY 486d mutated host (random branches and competitors)'
    return m


def leaf_order_search(n, seed, *, walled=True, walks_range=(3, 6), pump_branch=0.5):
    import collections, random, time
    rng = random.Random(seed); stages = collections.Counter(); kept = []; t0 = time.process_time()
    for k in range(n):
        m = random_confcall_system(rng, 'L%d-%d-%d' % (seed, int(walled), k), width=rng.randint(6, 11), walled=walled,
                                   max_types=rng.randint(10, 40), walks_range=walks_range, inherit_pair=True, pump_branch=pump_branch)
        if m is None:
            stages['GEN_NONE'] += 1; continue
        r = leaf_order_eval(m); stages[r['stage']] += 1
        if r['stage'] == 'KEPT':
            r['id'] = m['id']
            if not r['leaf_order_blocks']:
                r['model'] = m
            kept.append(r)
    summ = collections.Counter((r['leaf_order_blocks'], r.get('printed_order_blocks'),
                                None if 'any_order' not in r else r['any_order']['blocking'] > 0, r['global_block']) for r in kept)
    return {'n': n, 'seed': seed, 'walled': walled, 'stages': dict(stages),
            'kept_outcomes': {'leaf=%s printed=%s any=%s GB=%s' % k: v for k, v in summ.items()},
            'counterexamples': sorted([r for r in kept if not r['leaf_order_blocks']], key=lambda r: (r['types'], r['H'])),
            'kept': [{k: v for k, v in r.items() if k != 'model'} for r in kept], 'cpu_seconds': time.process_time() - t0}



MUTATE_BASES = ('legal-rows/473-I3', 'legal-rows/473-I1', 'legal-rows/461-P1', 'legal-rows/461-P2', 'legal-rows/477-R1')


def leaf_order_mutate(n, seed, *, bases=MUTATE_BASES, census_caps=(500000, 30, 500), exact_caps=(100000, 10)):
    """486d(2): n mutated systems per base; filter |H| >= 3 with P4 and P8a members (all GOOD,
    own word nowhere-h and conflicting); LEAF-ORDER / printed / every order / exact GLOBAL-BLOCK."""
    import collections, random, time
    from . import actual_history as ah, shift4_zs
    t0 = time.process_time(); per_base = {}; kept = []; cells = {}; graph = {}; rules = {}
    for bname in bases:
        if bname.endswith('.json'):
            raw = Path(bname).read_bytes(); base, sha = json.loads(raw)['model'], hashlib.sha256(raw).hexdigest()
        else:
            base, sha = knob_host(bname)
        S = host_system(base)
        c = ah.local_first_height(S, node_cap=census_caps[0], seconds=60, max_words=5000)
        H = [hosts._word(w['path']) for w in c['words']]
        lo = [min(p['j'] for p in engine.rep_pairs(S, A, S.m)[0]) + 1 for A in H]
        rng = random.Random('%s/%d' % (Path(bname).name if bname.endswith('.json') else bname, seed)); stages = collections.Counter()
        need = sorted({w for w in ('P4', 'P8a', 'P9')} & set(base_leaves(S, H))) if bname.endswith('.json') else ('P4', 'P8a')
        for k in range(n):
            m = mutate_host_system(rng, base, H, '%s-mut%d-%d' % (base['id'], seed, k), lo=lo)
            if m is None:
                stages['GEN_NONE'] += 1; continue
            r = leaf_order_eval(m, census_caps=census_caps, require_confined=False, exact_caps=exact_caps, need_leaves=need); stages[r['stage']] += 1
            if r['stage'] == 'KEPT':
                _merge_cells(cells, r['separator'], m['id'], (r['H'], r['types']), None)
                _graph_tally(graph, r['stop_graph'], m['id'], (r['H'], r['types']), r['global_block'], None if r['stop_graph']['acyclic'] else m)
                rr = r['rules']; keep = rr['win_seed']['WIN'] is not True or not (rr['wins']['K-ORDER'] and rr['wins']['C-ORDER'])
                _rules_tally(rules, rr, m['id'], (r['H'], r['types']), seed_below_h(m), r['global_block'], m if keep else None)
            if r['stage'] == 'KEPT':
                r.update(id=m['id'], base=bname, mutation=m['provenance']['branches'],
                         competitors=sum(t.startswith('MZ') for t in m['table_NESW']))
                if not r['leaf_order_blocks']:
                    r['model'] = m
                kept.append(r)
        per_base[bname] = {'fixture_sha256': sha, 'stages': dict(stages)}
    summ = collections.Counter((r['leaf_order_blocks'], r.get('printed_order_blocks'),
                                None if 'any_order' not in r else r['any_order']['blocking'] > 0, r['global_block']) for r in kept)
    cex = sorted([r for r in kept if not r['leaf_order_blocks']], key=lambda r: (r['H'], r['types'], sum(r['word_tiles'])))
    return {'n_per_base': n, 'seed': seed, 'per_base': per_base, 'kept': len(kept),
            'kept_outcomes': {'leaf=%s printed=%s any=%s GB=%s' % k: v for k, v in summ.items()},
            'counterexamples': cex, 'separator_cells': cells, 'stop_graph': graph, 'rules': rules,
            'kept_rows': [{k: v for k, v in r.items() if k not in ('model', 'conflict_matrix', 'separator', 'stop_graph', 'rules')}
                          | {'rule_wins': r['rules']['wins'], 'WIN': r['rules']['win_seed']['WIN']}
                          | {'stop_graph_acyclic': r['stop_graph']['acyclic'], 'stop_graph_edges': r['stop_graph']['edge_count']} for r in kept],
            'cpu_seconds': time.process_time() - t0}


def leaf_order_hosts():
    """486d(1) host list: every legal-row and carrier-row fixture (461/466/473/477, 460), the
    482 AMBIENT-BLOCK obstructions, T_cycle and the 475 frame-prefix variants."""
    root = Path(__file__).resolve().parents[1] / 'fixtures/hosts'
    rows = ['%s/%s' % (d, f.stem) for d in ('legal-rows', 'carrier-rows') for f in sorted((root / d).glob('*.json'))]
    return rows + ['ambient-block/' + h for h in AMBIENT_HOSTS] + ['conf-call/T_cycle'] + ['frame-prefix/' + v for v in FRAME_VARIANTS]


def backward_sources(S, H):
    """Backward words W (with branch index lo = i+1) of the members whose first REP-pair call is P8a."""
    from . import history
    out = []
    for A in H:
        pr = sorted(engine.rep_pairs(S, A, S.m)[0], key=lambda q: (q['j'], q['i']))
        if not pr:
            continue
        cert, _ = history.lemma_510_bounded(S, tuple(H), A, pr[0])
        if cert.get('leaf') == 'P8a' and cert.get('W'):
            out.append(([(tuple(p), t) for p, t in cert['W']], cert['i'] + 1, tuple(cert['delta'])))
    return out


def force_p9(n, seed, *, bases=MUTATE_BASES, census_caps=(500000, 30, 500), blocker=True):
    """Try to force a P9 call: branch from the backward word W of a P8a member (so a member of H
    follows W past i and may enter S+), then look for any P9 call among the members' REP pairs.
    The forward word E = A[:j+1] + (A_S[i+1:] + delta) carries the branch translated by delta,
    which leaves the zone or completes; blocker=True also adds one null-glue seed tile at the
    delta-translate of one of the branch's first eight cells (off every H cell and the seed)."""
    import collections, random, time
    from . import actual_history as ah, shift4_zs, history
    t0 = time.process_time(); per_base = {}; found = []; cells = {}
    for bname in bases:
        base, _ = knob_host(bname); S = shift4_zs.system(base)
        c = ah.local_first_height(S, node_cap=census_caps[0], seconds=60, max_words=5000)
        H = [hosts._word(w['path']) for w in c['words']]; src = backward_sources(S, H)
        rng = random.Random('p9/%s/%d' % (bname, seed)); tally = collections.Counter()
        for k in range(n if src else 0):
            m = mutate_host_system(rng, base, H, '%s-p9-%d-%d' % (base['id'], seed, k), sources=src, competitors=(0, 0))
            if m is None:
                tally['GEN_NONE'] += 1; continue
            if blocker:
                box = m['zone']['box']; taken = {(x, y) for x, y, _ in m['seed']} | {q for A in H for q, _ in A}
                cand = []
                for b in m['provenance']['branches']:
                    d = src[b['source']][2]; tr = [(q[0] + d[0], q[1] + d[1]) for q in b['cells']]
                    # a site after the translate has crossed an H cell (so E can conflict with A), else the first eight
                    late = [tr[u] for u in range(1, len(tr)) if any(x in taken for x in tr[:u])][:6]
                    cand += late if late and blocker == 'late' else tr[:8]
                cand = [q for q in cand if box[0] <= q[0] <= box[1] and box[2] <= q[1] <= box[3] and q not in taken
                        and not any(q == tuple(c) for b in m['provenance']['branches'] for c in b['cells'])]
                if not cand:
                    tally['NO_BLOCKER_SITE'] += 1; continue
                q = rng.choice(cand); m['table_NESW']['XB'] = [None] * 4; m['rank']['XB'] = len(m['rank'])
                m['seed'] = m['seed'] + [[q[0], q[1], 'XB']]; m['provenance']['blocker'] = list(q)
            S2 = shift4_zs.system(m)
            c2 = ah.local_first_height(S2, node_cap=census_caps[0], seconds=census_caps[1], max_words=census_caps[2])
            if c2['status'] != 'COMPLETE_LOCAL_H':
                tally['H'] += 1; continue
            H2 = [hosts._word(w['path']) for w in c2['words']]; leaves = collections.Counter()
            for A in H2:
                for q in sorted(engine.rep_pairs(S2, A, S2.m)[0], key=lambda q: (q['j'], q['i']))[:4]:
                    try:
                        cert, _ = history.lemma_510_bounded(S2, tuple(H2), A, q)
                    except (AssertionError, ValueError, KeyError, IndexError):
                        leaves['ERROR'] += 1; continue
                    lf = cert.get('leaf'); leaves[lf if lf != 'ESCAPE' else 'ESCAPE:' + cert.get('reason', '')[:2]] += 1
                    if lf == 'ESCAPE' and cert.get('reason', '').startswith('P9'):
                        leaves['E_stop:' + str((cert.get('E_stop') or {}).get('kind'))] += 1
                    if lf == 'P8a' or lf == 'P9':
                        leaves['Splus>0'] += bool(cert.get('Splus_size'))
            tally.update(leaves)
            if leaves.get('P9'):
                lr = leaf_order_host(model=m)
                row = {'id': m['id'], 'base': bname, 'H': len(H2), 'call_leaves': dict(leaves), 'status': lr['status'],
                       'members': lr.get('members'), 'leaf_order': lr.get('leaf_order'), 'leaf_order_blocks': lr.get('leaf_order_blocks'),
                       'printed_order_blocks': lr.get('printed_order_blocks'), 'any_order': lr.get('any_order'),
                       'failure': lr.get('failure'), 'conflict_matrix': lr.get('conflict_matrix'), 'blocker': m['provenance']['blocker'] if blocker else None}
                if 'separator' in lr:
                    _merge_cells(cells, lr['separator'], m['id'], (len(H2), len(m['table_NESW'])), None)
                    row['separator'] = {k: {f: v[f] for f in ('stops', 'violations', 'leaf_order_stops', 'leaf_order_violations')} for k, v in lr['separator'].items()}
                row['model'] = m
                found.append(row)
        per_base[bname] = {'backward_sources': len(src), 'tally': dict(tally)}
    return {'n_per_base': n, 'seed': seed, 'blocker': blocker, 'per_base': per_base, 'found': found, 'separator_cells': cells,
            'cpu_seconds': time.process_time() - t0}


def _merge_cells(total, cells, ident, size, model=None):
    """Add one system's separator cells into total; keep the smallest violating instance per cell."""
    for k, v in cells.items():
        t = total.setdefault(k, {'systems': 0, 'stops': 0, 'violations': 0, 'leaf_order_stops': 0, 'leaf_order_violations': 0,
                                 'owner_vs_P': {}, 'minimal_violation': None})
        t['systems'] += 1
        for f in ('stops', 'violations', 'leaf_order_stops', 'leaf_order_violations'):
            t[f] += v[f]
        for r, c in v['owner_vs_P'].items():
            t['owner_vs_P'][r] = t['owner_vs_P'].get(r, 0) + c
        if v['examples'] and (t['minimal_violation'] is None or size < t['minimal_violation']['size']):
            t['minimal_violation'] = {'id': ident, 'size': size, 'record': v['examples'][0], 'model': model}


def separator_random(n, seed, *, walled, gen=None):
    """494 discriminator on the unbiased 486 generator: systems with complete confined H, |H| >= 2,
    every member GOOD; separator cells over every order (|H|! <= 720), LEAF-ORDER outcome."""
    import collections, math, random, time
    from . import actual_history as ah, legal_endpoint_rows, shift4_zs
    rng = random.Random(seed); stages = collections.Counter(); total = {}; leafsets = collections.Counter()
    lo_fail = []; t0 = time.process_time(); graph = {}; rules = {}
    for k in range(n):
        m = random_confcall_system(rng, 'SR%d-%s-%d%s' % (seed, walled, k, '-2r' if gen else ''), walled=walled, **(gen or {}))
        if m is None:
            stages['GEN_NONE'] += 1; continue
        try:
            S = shift4_zs.system(m)
        except ValueError:
            stages['SYSTEM'] += 1; continue
        c = ah.local_first_height(S, node_cap=20000, seconds=2, max_words=200)
        if c['status'] != 'COMPLETE_LOCAL_H' or c['word_count'] < 2 or math.factorial(c['word_count']) > 720:
            stages['H'] += 1; continue
        confined = legal_endpoint_rows.path_boundary(S, node_cap=20000, seconds=2)['status'] == 'COMPLETE_PATH_BOUNDARY_NO_EXIT'
        if not confined and walled != 'open_top':
            stages['CONFINED'] += 1; continue
        H = [hosts._word(w['path']) for w in c['words']]
        if any(not engine.rep_pairs(S, A, S.m)[0] for A in H):
            stages['REP'] += 1; continue
        words = member_words(S, H, own_calls(S, H))
        if any(w is None for w in words):
            stages['NOT_ALL_GOOD'] += 1; continue
        stages['KEPT'] += 1; leafsets[','.join(sorted(w['leaf'] for w in words))] += 1
        r = leaf_order_report(S, H, c, words)
        if not r['leaf_order_blocks']:
            lo_fail.append({'id': m['id'], 'H': len(H), 'any_order': r.get('any_order'), 'failure': r.get('failure'), 'model': m})
        size = (sum(not t.startswith('F') for t in m['table_NESW']), len(H))
        _merge_cells(total, r['separator'], m['id'], size, m)
        gb = None
        if not r['stop_graph']['acyclic'] or r['rules']['win_seed']['WIN'] is not True:
            try:
                x = exact_global_block(S, node_cap=200000, seconds=20, poss=possible_types(S))
                gb = 'YES' if x['status'].startswith('YES') else ('NO' if confined else 'NO_UNCONFINED') if x['status'] == 'NO_COMPLETE_SEARCH' else 'UNKNOWN'
            except RuntimeError:
                gb = 'UNKNOWN'
        _graph_tally(graph, r['stop_graph'], m['id'], size, gb, m)
        _rules_tally(rules, r['rules'], m['id'], size, seed_below_h(m), gb, m)
    return {'n': n, 'seed': seed, 'walled': walled, 'generator_options': gen or {}, 'stages': dict(stages), 'leaf_multisets': dict(leafsets),
            'cells': total, 'stop_graph': graph, 'rules': rules, 'leaf_order_failures': lo_fail, 'cpu_seconds': time.process_time() - t0}


# ---------------------------------------------------------------- 493 addendum 2 (496-pro-S318 6): potential-stop graph
def stop_graph(S, H, words):
    """W -> P (W != P, any leaves) when some a and b <= c(P) have pos(E_W[a]) = pos(E_P[b]),
    type(E_W[a]) != type(E_P[b]) and E_W[a] does not conflict with P (site off P, or P's native
    tile there). Returns edges with one witness each, acyclicity, a shortest cycle, and one
    reverse topological order (if acyclic: every edge W -> P has P before W)."""
    import collections
    al = S.physical_system.aliases; n = len(H)
    onP = [{p: al.get(t, t) for p, t in A} for A in H]
    pre = []
    for k in range(n):
        E = words[k]['E']; c = first_conflict_index(S, H[k], E); lim = len(E) - 1 if c is None else c
        pre.append({tuple(q): (b, al.get(t, t)) for b, (q, t) in enumerate(E[:lim + 1])})
    edges = {}
    for w in range(n):
        for a, (q, t) in enumerate(words[w]['E']):
            q = tuple(q); t = al.get(t, t)
            for k in range(n):
                if k == w or (w, k) in edges or q not in pre[k]:
                    continue
                b, tp = pre[k][q]
                if tp != t and (q not in onP[k] or onP[k][q] == t):
                    edges[(w, k)] = {'a': a, 'b': b, 'site': list(q), 'W_type': t, 'P_type': tp}
    succ = collections.defaultdict(list); rev_all = collections.defaultdict(list)
    for (w, k) in edges:
        succ[w].append(k); rev_all[k].append(w)
    best = None
    for s0 in range(n):  # shortest cycle through s0 by BFS
        par = {s0: None}; dq = collections.deque([s0]); hit = None
        while dq and hit is None:
            u = dq.popleft()
            for v in succ[u]:
                if v == s0:
                    hit = u; break
                if v not in par:
                    par[v] = u; dq.append(v)
        if hit is not None:
            cyc = [hit]
            while par[cyc[-1]] is not None:
                cyc.append(par[cyc[-1]])
            cyc = cyc[::-1]
            if best is None or len(cyc) < len(best):
                best = cyc
    indeg = collections.Counter(k for (w, k) in edges); order = []; ready = [k for k in range(n) if not indeg[k]]
    rev = collections.defaultdict(list)
    for (w, k) in edges:
        rev[k].append(w)
    # reverse topological: P before W for W -> P, i.e. a topological order of the reversed graph
    outdeg = collections.Counter(w for (w, k) in edges); ready = sorted(k for k in range(n) if not outdeg[k])
    while ready:
        u = ready.pop(0); order.append(u)
        for w in rev[u]:
            outdeg[w] -= 1
            if not outdeg[w]:
                ready.append(w)
        ready.sort()
    # nontrivial strongly connected components (Kosaraju)
    seen, fin = set(), []
    for s0 in range(n):
        if s0 in seen:
            continue
        stack = [(s0, iter(succ[s0]))]; seen.add(s0)
        while stack:
            u, it = stack[-1]; v = next(it, None)
            if v is None:
                fin.append(u); stack.pop()
            elif v not in seen:
                seen.add(v); stack.append((v, iter(succ[v])))
    comp = {}; sccs = []
    for s0 in reversed(fin):
        if s0 in comp:
            continue
        cur = [s0]; comp[s0] = len(sccs); st = [s0]
        while st:
            u = st.pop()
            for v in rev_all[u]:
                if v not in comp:
                    comp[v] = len(sccs); cur.append(v); st.append(v)
        sccs.append(sorted(cur))
    return {'edges': [[w, k] for (w, k) in sorted(edges)], 'witness': {'%d->%d' % e: v for e, v in sorted(edges.items())},
            'nontrivial_sccs': [c for c in sccs if len(c) > 1],
            'acyclic': best is None, 'shortest_cycle': best, 'reverse_topological_order': order if best is None else None}


def is_reverse_topological(edges, order):
    pos = {k: i for i, k in enumerate(order)}
    return all(pos[k] < pos[w] for w, k in edges)


def _ready_state(S, H, words, alpha, done):
    """Members not processed: SKIP the ones already conflicting; READY = replay of E_P on alpha not
    stopped at some b <= c(P) by an installed tile compatible with P."""
    from ..core import replay_literal
    al = S.physical_system.aliases; skipped, ready = [], {}
    for k in range(len(H)):
        if k in done:
            continue
        if _conflicts(S, alpha, H[k]) is not None:
            skipped.append(k); continue
        r = replay_literal(S.physical_system, words[k]['E'], initial=alpha); st = r['stop']
        bad = False
        if st is not None and st.get('reason') == 'WRONG_OWNER':
            c = first_conflict_index(S, H[k], words[k]['E']); site = tuple(st['position'])
            onP = {p: al.get(t, t) for p, t in H[k]}; o = st.get('owner_type')
            bad = (c is None or st['index'] <= c) and (site not in onP or onP[site] == o)
        if not bad:
            ready[k] = r['assembly']
    return skipped, ready


def ready_rule(S, H, words, pick, *, all_choices=False, cap=20000):
    """Dynamic READY rule: at each state process the first READY member in `pick` order (replay
    as far as legal); stuck when compatible members remain and none is READY. all_choices=True:
    DFS over every READY choice (memo on the assembly), reporting whether some / every maximal
    run blocks all of H."""
    import hashlib as _h
    def ok(alpha):
        return not any(_at_h(S, p) for p in alpha) and all(_conflicts(S, alpha, A) is not None for A in H)
    if not all_choices:
        alpha = dict(S.physical_system.seed); done = set(); trace = []
        while True:
            skipped, ready = _ready_state(S, H, words, alpha, done); done |= set(skipped)
            left = [k for k in range(len(H)) if k not in done]
            if not left:
                break
            nxt = next((k for k in pick if k in ready), None)
            if nxt is None:
                return {'blocks': False, 'stuck': True, 'stuck_members': left, 'trace': trace}
            alpha = ready[nxt]; done.add(nxt); trace.append(nxt)
        return {'blocks': ok(alpha), 'stuck': False, 'trace': trace}
    seen = {}; nodes = [0]
    def key(alpha):
        return _h.blake2b(repr(sorted(alpha.items())).encode(), digest_size=16).digest()
    def dfs(alpha, done):
        kk = (key(alpha), frozenset(done))
        if kk in seen:
            return seen[kk]
        nodes[0] += 1
        if nodes[0] > cap:
            raise RuntimeError('cap')
        skipped, ready = _ready_state(S, H, words, alpha, done); done = done | set(skipped)
        left = [k for k in range(len(H)) if k not in done]
        if not left:
            res = (ok(alpha), ok(alpha), 0)
        elif not ready:
            res = (False, False, 1)
        else:
            subs = [dfs(ready[k], done | {k}) for k in sorted(ready)]
            res = (any(x[0] for x in subs), all(x[1] for x in subs), sum(x[2] for x in subs))
        seen[kk] = res
        return res
    try:
        some, every, stuck = dfs(dict(S.physical_system.seed), frozenset())
        return {'some_run_blocks': some, 'every_run_blocks': every, 'stuck_leaves': stuck, 'nodes': nodes[0]}
    except RuntimeError:
        return {'status': 'UNKNOWN_CAP', 'nodes': nodes[0]}


def stop_graph_report(S, H, words, lo, *, ready_cap=20000):
    g = stop_graph(S, H, words)
    full = [len(H)] * 0
    single = []
    for k, w in enumerate(words):
        alpha = dict(S.physical_system.seed); alpha.update(dict(w['own_word']))
        single.append(all(_conflicts(S, alpha, A) is not None for A in H))
    out = {'graph': g, 'nodes': len(H), 'edge_count': len(g['edges']), 'acyclic': g['acyclic'],
           'some_single_word_blocks_all': any(single), 'leaf_order_reverse_topological': is_reverse_topological(g['edges'], lo)}
    if not g['acyclic'] or len(H) <= 8:
        out['ready_leaf_pick'] = ready_rule(S, H, words, lo)
        out['ready_all_choices'] = ready_rule(S, H, words, lo, all_choices=True, cap=ready_cap) if len(H) <= 30 else {'status': 'NOT_RUN_LARGE_H'}
    if g['acyclic']:
        rt = g['reverse_topological_order']; out['reverse_topological_blocks'] = replay_order(S, H, words, rt)[0]
    return out


def _graph_tally(t, sg, ident, size, gb=None, model=None):
    """Aggregate stop_graph_report rows: acyclic / cyclic, with and without a single own word
    blocking all of H; LEAF-ORDER reverse topological; on cyclic: READY (leaf pick, every choice), GB."""
    sub = 'all' if sg['some_single_word_blocks_all'] else 'no_single_word_blocks_all'
    for part in ('total', sub):
        c = t.setdefault(part, {'systems': 0, 'acyclic': 0, 'cyclic': 0, 'acyclic_leaf_order_reverse_topological': 0,
                                'acyclic_reverse_topological_blocks': 0, 'cyclic_ready_leaf_pick_blocks': 0,
                                'cyclic_ready_some_run_blocks': 0, 'cyclic_ready_every_run_blocks': 0, 'cyclic_ready_unknown': 0,
                                'cyclic_global_block': {}, 'minimal_cyclic': None, 'acyclic_leaf_order_not_rt_examples': []})
        c['systems'] += 1
        if sg['acyclic']:
            c['acyclic'] += 1; c['acyclic_leaf_order_reverse_topological'] += sg['leaf_order_reverse_topological']
            c['acyclic_reverse_topological_blocks'] += bool(sg.get('reverse_topological_blocks'))
            if not sg['leaf_order_reverse_topological'] and len(c['acyclic_leaf_order_not_rt_examples']) < 3:
                c['acyclic_leaf_order_not_rt_examples'].append({'id': ident, 'edges': sg['graph']['edges']})
        else:
            c['cyclic'] += 1; c['cyclic_ready_leaf_pick_blocks'] += bool(sg.get('ready_leaf_pick', {}).get('blocks'))
            rc = sg.get('ready_all_choices', {})
            if 'some_run_blocks' in rc:
                c['cyclic_ready_some_run_blocks'] += rc['some_run_blocks']; c['cyclic_ready_every_run_blocks'] += rc['every_run_blocks']
            else:
                c['cyclic_ready_unknown'] += 1
            c['cyclic_global_block'][str(gb)] = c['cyclic_global_block'].get(str(gb), 0) + 1
            if c['minimal_cyclic'] is None or size < c['minimal_cyclic']['size']:
                c['minimal_cyclic'] = {'id': ident, 'size': size, 'cycle': sg['graph']['shortest_cycle'],
                                       'cycle_witness': {k: v for k, v in sg['graph']['witness'].items()
                                                         if any(k == '%d->%d' % (u, v2) for u, v2 in zip(sg['graph']['shortest_cycle'], sg['graph']['shortest_cycle'][1:] + sg['graph']['shortest_cycle'][:1]))},
                                       'ready_leaf_pick': sg.get('ready_leaf_pick'), 'ready_all_choices': rc, 'global_block': gb, 'model': model}


TWO_ROOT_GEN = {'two_roots': True, 'inherit_pair': True, 'walks_range': (2, 5), 'width': 16}


def host_system(model):
    """shift4_zs.system plus the fixture's code_exception_words (497 fixtures): listed words get
    code (index,), every other word 4 + the big-endian integer of b'\\x01' + its compact JSON."""
    from . import shift4_zs
    S = shift4_zs.system(model)
    exc = {tuple(hosts._word(w)): i for i, w in enumerate(model.get('code_exception_words') or [])}
    if exc:
        def code(word, exc=exc):
            if tuple(word) in exc:
                return (exc[tuple(word)],)
            return (4 + int.from_bytes(b'\x01' + json.dumps(word, separators=(',', ':')).encode(), 'big'),)
        S.code = code
    return S


def seed_cut(model, top):
    """The model with every seed tile above y = top removed (and its now unused seed types)."""
    import copy
    m = copy.deepcopy(model); keep = [r for r in m['seed'] if r[1] <= top]; gone = {r[2] for r in m['seed']} - {r[2] for r in keep}
    m['seed'] = keep
    for t in gone:
        if not any(t == r[2] for r in keep):
            m['table_NESW'].pop(t, None); m['rank'].pop(t, None)
    m['id'] = m['id'] + '-seedcut%d' % top
    return m


def seed_cut_rooted(model, top):
    """seed_cut at y <= top, then keep only the seed component (positive matching glues between
    adjacent seed tiles) containing the most seed tiles adjacent to a path start; returns
    (model, kept, dropped) or (None, reason) when no component remains."""
    m = seed_cut(model, top); T = m['table_NESW']; pos = {(x, y): t for x, y, t in m['seed']}
    def bonded(p, q):
        d = 'NESW'.index(engine.heading(p, q)); e = (d + 2) % 4
        g, g2 = T[pos[p]][d], T[pos[q]][e]
        return g is not None and g == g2
    comp = {}; comps = []
    for p0 in pos:
        if p0 in comp:
            continue
        comp[p0] = len(comps); cur = [p0]; st = [p0]
        while st:
            u = st.pop()
            for v in (engine.add(u, engine.DIRS[d]) for d in 'NESW'):
                if v in pos and v not in comp and bonded(u, v):
                    comp[v] = len(comps); cur.append(v); st.append(v)
        comps.append(cur)
    starts = {tuple(w[0][:2]) for w in (model.get('paths') or {}).values()}
    score = [sum(any(engine.add(q, engine.DIRS[d]) in starts for d in 'NESW') for q in c) for c in comps]
    if not comps:
        return None, 'EMPTY_SEED'
    k = max(range(len(comps)), key=lambda i: (score[i], len(comps[i])))
    keep = set(comps[k]); m['seed'] = [r for r in m['seed'] if (r[0], r[1]) in keep]
    used = {r[2] for r in m['seed']}
    for t in [t for t in T if t not in used and any(t == r[2] for r in model['seed'])]:
        T.pop(t, None); m['rank'].pop(t, None)
    m['id'] += '-rooted'
    return m, {'components': len(comps), 'kept_tiles': len(keep), 'dropped_tiles': len(model['seed']) - len(keep)}


def check_497(fixture_paths):
    """493 addendum 3: independent LEAF-ORDER / stop-graph / READY run on source 497 fixtures
    (JSON with a 'model'), the facts 497 states for its first failing stage, the fixed
    P9-first alternative, and the seed-above-h question (also for 461-P1/P2)."""
    from . import actual_history as ah
    from ..core.physical import validate_assembly
    out = {'fixtures': [], 'seed_cut': []}
    for fp in fixture_paths:
        raw = Path(fp).read_bytes(); model = json.loads(raw)['model']
        r = leaf_order_host(model=model); r['fixture_file'] = str(fp); r['fixture_file_sha256'] = hashlib.sha256(raw).hexdigest()
        S = host_system(model); c = ah.local_first_height(S, node_cap=500000, seconds=60, max_words=5000)
        H = [hosts._word(w['path']) for w in c['words']]; words = member_words(S, H, own_calls(S, H))
        r['census_nodes'] = c.get('nodes'); r['zone_cut_prefixes'] = c.get('zone_cut_prefixes')
        r['member_calls'] = [{'n': n, 'leaf': w['leaf'], 'pair': w['pair'], 'E_tiles': w['E_tiles'],
                              'c_P': first_conflict_index(S, H[n], w['E'])} for n, w in enumerate(words)]
        r['seed_max_y'] = max(q[1] for q in model['seed']); r['h'] = model['h']
        if r.get('failure'):
            first = r['failure']['first_left']; alt = [first] + [k for k in r['leaf_order'] if k != first]
            ok, _, log = replay_order(S, H, words, alt)
            r['first_left_first'] = {'order_head': first, 'blocks_all': ok, 'replayed': [x['member'] for x in log if x['action'] == 'REPLAY']}
        r.pop('conflict_matrix', None)
        out['fixtures'].append(r)
    hosts_ = [('497-combined', json.loads(Path(fp).read_bytes())['model']) for fp in fixture_paths if 'combined' in str(fp)]
    hosts_ += [(h, knob_host(h)[0]) for h in ('legal-rows/461-P1', 'legal-rows/461-P2')]
    for name, m in hosts_:
        rec = {'host': name, 'h': m['h'], 'seed_tiles': len(m['seed']), 'seed_at_or_above_h': sum(q[1] >= m['h'] for q in m['seed'])}
        mc = seed_cut(m, m['h'] - 1); S2 = host_system(mc)
        try:
            validate_assembly(S2.physical_system, dict(S2.physical_system.seed)); rec['cut_at_h_minus_1'] = 'LEGAL'
        except ValueError as e:
            rec['cut_at_h_minus_1'] = 'ILLEGAL: ' + str(e)[:120]
        mr, info = seed_cut_rooted(m, m['h'] - 1); rec['rooted_cut'] = info
        lr = leaf_order_host(model=mr)
        rec['rooted_cut_result'] = {k: lr.get(k) for k in ('status', 'H_status', 'H_size', 'members_without_good_call', 'leaf_order', 'leaf_order_blocks')}
        out['seed_cut'].append(rec)
    return out


# ---------------------------------------------------------------- 493 addendum 4 (499-pro-S319): scalar orders and WIN(seed)
def cutoff_k(w):
    """Call cutoff k_P: i for a P8a call, j for P4 and P9 (engine.lemma_510)."""
    return w['pair'][0] if w['leaf'] == 'P8a' else w['pair'][1]


def scalar_orders(S, H, words, ranks):
    """K-ORDER (increasing k_P), C-ORDER (increasing c(P), none last); ties by printed rank, then index."""
    tie = lambda n: (ranks[n] if ranks else n, n)
    cs = [first_conflict_index(S, H[n], w['E']) for n, w in enumerate(words)]
    cv = lambda n: float('inf') if cs[n] is None else cs[n]
    return {'K-ORDER': sorted(range(len(H)), key=lambda n: (cutoff_k(words[n]),) + tie(n)),
            'C-ORDER': sorted(range(len(H)), key=lambda n: (cv(n),) + tie(n)),
            'C-ORDER/K': sorted(range(len(H)), key=lambda n: (cv(n), cutoff_k(words[n])) + tie(n))}, cs


def win_search(S, H, words, *, cap=50000):
    """WIN(seed) over the own-word state DAG: a state is (assembly, processed members); a move
    replays (maximally, accepting agreements, stopping at the first wrong owner) the stored word of
    an unprocessed member still compatible with the assembly. A state with no such member wins
    iff the assembly is nowhere-h and conflicts with every member. Returns WIN, a winning
    schedule, states and the number of losing terminal states."""
    import hashlib as _h
    from ..core import replay_literal
    PS = S.physical_system; memo = {}; nodes = [0]; losing = [0]
    def ok(alpha):
        return not any(_at_h(S, p) for p in alpha) and all(_conflicts(S, alpha, A) is not None for A in H)
    def dfs(alpha, done):
        key = (_h.blake2b(repr(sorted(alpha.items())).encode(), digest_size=16).digest(), done)
        if key in memo:
            return memo[key]
        nodes[0] += 1
        if nodes[0] > cap:
            raise RuntimeError('cap')
        moves = [k for k in range(len(H)) if k not in done and _conflicts(S, alpha, H[k]) is None]
        if not moves:
            res = [] if ok(alpha) else None
            if res is None:
                losing[0] += 1
        else:
            res = None
            for k in moves:
                r = replay_literal(PS, words[k]['E'], initial=alpha)
                sub = dfs(r['assembly'], done | frozenset([k]))
                if sub is not None:
                    res = [k] + sub; break
        memo[key] = res
        return res
    try:
        sched = dfs(dict(PS.seed), frozenset())
        return {'WIN': sched is not None, 'schedule': sched, 'states': nodes[0], 'losing_terminals_seen': losing[0]}
    except RuntimeError:
        return {'WIN': None, 'status': 'UNKNOWN_CAP', 'states': nodes[0]}


def rules_report(S, H, words, ranks, lo):
    orders, cs = scalar_orders(S, H, words, ranks)
    out = {'k': [cutoff_k(w) for w in words], 'c': cs, 'orders': {'LEAF-ORDER': lo, **orders}}
    if ranks:
        out['orders']['PRINTED'] = sorted(range(len(H)), key=lambda n: ranks[n])
    out['wins'] = {r: replay_order(S, H, words, o)[0] for r, o in out['orders'].items()}
    out['c_distinct'] = len(set(cs)) == len(cs)
    out['k_distinct'] = len(set(out['k'])) == len(out['k'])
    out['win_seed'] = win_search(S, H, words)
    return out


def seed_below_h(model):
    return max(q[1] for q in model['seed']) < model['h']


def _rules_tally(t, rr, ident, size, admissible, gb=None, model=None):
    part = t.setdefault('admissible' if admissible else 'seed_at_or_above_h',
                        {'systems': 0, 'wins': {}, 'win_seed': {}, 'k_or_c_loses_with_WIN': 0, 'minimal_k_loses_with_WIN': None,
                         'minimal_c_loses_with_WIN': None, 'WIN_false': []})
    part['systems'] += 1
    for r, w in rr['wins'].items():
        part['wins'].setdefault(r, {'win': 0, 'lose': 0})['win' if w else 'lose'] += 1
    W = rr['win_seed']['WIN']; part['win_seed'][str(W)] = part['win_seed'].get(str(W), 0) + 1
    for r, f in (('K-ORDER', 'minimal_k_loses_with_WIN'), ('C-ORDER', 'minimal_c_loses_with_WIN')):
        if W and not rr['wins'][r]:
            if part[f] is None or size < part[f]['size']:
                part[f] = {'id': ident, 'size': size, 'orders': rr['orders'], 'wins': rr['wins'], 'k': rr['k'], 'c': rr['c'],
                           'win_schedule': rr['win_seed']['schedule'], 'model': model}
    if W and not (rr['wins']['K-ORDER'] and rr['wins']['C-ORDER']):
        part['k_or_c_loses_with_WIN'] += 1
    for r, f in (('K-ORDER', 'k_distinct'), ('C-ORDER', 'c_distinct')):
        key = '%s_loses_with_distinct_values' % r
        part[key] = part.get(key, 0) + (not rr['wins'][r] and rr[f])
    if W is False and len(part['WIN_false']) < 5:
        part['WIN_false'].append({'id': ident, 'size': size, 'global_block': gb, 'states': rr['win_seed']['states'], 'model': model})


def base_leaves(S, H):
    return [w['leaf'] for w in member_words(S, H, own_calls(S, H)) if w is not None]
