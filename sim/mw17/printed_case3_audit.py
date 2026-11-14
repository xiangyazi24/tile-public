"""Independent literal Case-3 geometry from pinned I3 data; no catalog/call search.

Physical replay uses the shared core. Contacts, first difference, printed strict
suffix order, quarter-offset curve and planar tests are implemented here without
importing c3_ledger/observe verdict predicates. Global simulation premises are
not asserted by this finite local replay.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2])); __package__ = 'sim.mw17'


def fingerprints():
    root = Path(__file__).resolve().parents[1]
    return {str(p.relative_to(root.parent)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob('*.py'))}


BOOT = fingerprints()
from . import engine
from ..core import replay_literal

FIXTURE_SHA = 'cd5d3ffd6066a8ea2cae1d73fa3226af608abf19ac748430ebdb1f8ba015e016'
INPUT_SHA = 'e2a64fa752127be33e0a085f7a13f9d0cc72ab8f299332ba4d73ee1a60f43bfe'
SOURCE = '7f529dea566f76b92561d2bf775d4be38ef74294'


def word(raw):
    return [(tuple(a[:2]), a[2]) if len(a) == 3 else (tuple(a[0]), a[1]) for a in raw]


def full(S, node):
    p, t = node
    return p, tuple(S.types[t][d] for d in 'NESW')


def same(S, A, B):
    return list(map(lambda t: full(S, t), A)) == list(map(lambda t: full(S, t), B))


def contacts(S, A, B):
    return [{'P_index': i, 'F_index': j, 'position': p, 'P_type': t, 'F_type': u,
             'fulltype_equal': full(S, (p, t)) == full(S, (q, u))}
            for i, (p, t) in enumerate(A) for j, (q, u) in enumerate(B) if p == q]


def conflicts(S, A, assembly):
    return [{'index': i, 'position': p, 'requested': t, 'installed': assembly[p],
             'requested_NESW': S.types[t], 'installed_NESW': S.types[assembly[p]]}
            for i, (p, t) in enumerate(A) if p in assembly and full(S, (p, t)) != full(S, (p, assembly[p]))]


def selected(A, ell2):
    edges = [(p[1], i, 1 if q[0] > p[0] else -1)
             for i, ((p, _), (q, _)) in enumerate(zip(A, A[1:]))
             if p[1] == q[1] and p[0] + q[0] == ell2]
    if not edges:
        return None
    y, index, sign = min(edges)
    return {'index': index, 'y': y, 'sign': sign, 'col2': ell2}


def direction(a, b):
    v = b[0]-a[0], b[1]-a[1]
    if v not in ((0, 1), (1, 0), (0, -1), (-1, 0)):
        raise ValueError('non-unit edge')
    return ((0, 1), (1, 0), (0, -1), (-1, 0)).index(v)


def divergence(S, P, F, p, f):
    n = 0
    while p+n < len(P) and f+n < len(F) and full(S, P[p+n]) == full(S, F[f+n]):
        n += 1
    if p+n == len(P) or f+n == len(F):
        return {'status': 'UNSUPPLIED_SHARED_RUN_EXHAUSTION', 'common_tiles': n}
    q, g = p+n, f+n
    out = {'status': 'MEASURED', 'q': q, 'g': g, 'common_tiles': n,
           'P_first_different': P[q], 'F_first_different': F[g]}
    if P[q][0] != F[g][0] and n >= 2:
        incoming = direction(P[q-2][0], P[q-1][0])
        # Ordinary right-priority: right turn > straight > left turn.
        turn = {3: 0, 0: 1, 1: 2}
        rp = turn.get((direction(P[q-1][0], P[q][0])-incoming) % 4)
        rf = turn.get((direction(F[g-1][0], F[g][0])-incoming) % 4)
        out.update(incoming=incoming, P_turn_rank=rp, F_turn_rank=rf,
                   P_more_right_priority=None if rp is None or rf is None else rp > rf)
    elif P[q][0] == F[g][0]:
        out.update(P_more_right_priority=S.rank[P[q][1]] < S.rank[F[g][1]], kind='TYPE_PRIORITY')
    return out


def printed_before(S, A, B):
    ga, gb = selected(A, S.ell2), selected(B, S.ell2)
    if ga is None or gb is None:
        return {'status': 'UNSUPPLIED_NO_SELECTED_EDGE', 'before': None}
    if ga['y'] != gb['y']:
        return {'status': 'MEASURED', 'before': ga['y'] > gb['y'], 'bullet': 'HEIGHT'}
    if ga['sign'] != gb['sign']:
        return {'status': 'MEASURED', 'before': ga['sign'] > gb['sign'], 'bullet': 'SIGN'}
    d = divergence(S, A, B, ga['index'], gb['index'])
    rp = d.get('P_more_right_priority')
    if rp is None:
        return {'status': 'UNSUPPLIED_EQUAL_SUFFIX_FALLBACK', 'before': None, 'divergence': d}
    # Printed clause B: right-priority is later for positive sign; left for negative.
    return {'status': 'MEASURED', 'before': not rp if ga['sign'] > 0 else rp,
            'bullet': 'STRICT_SUFFIX_B', 'sign': ga['sign'], 'divergence': d}


def path_checks(S, A):
    raw = replay_literal(S.physical_system, A)
    return {'simple': len({p for p, t in A}) == len(A),
            'positive_path': all(S.bonds(a, b) for a, b in zip(A, A[1:])),
            'full_seed_replay_stop': raw['stop'],
            'full_seed_replay_complete': raw['stop'] is None and len(raw['retained_word']) == len(A),
            'first_h': bool(A) and A[-1][0][1] == S.h and all(p[1] < S.h for p, t in A[:-1])}


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def on_segment(a, b, p):
    return cross(a, b, p) == 0 and all(min(a[i], b[i]) <= p[i] <= max(a[i], b[i]) for i in (0, 1))


def segments_intersect(a, b, c, d):
    x, y, u, v = cross(a, b, c), cross(a, b, d), cross(c, d, a), cross(c, d, b)
    return ((x*y < 0 and u*v < 0) or any((z == 0 and on_segment(e, f, p))
            for z, e, f, p in ((x, a, b, c), (y, a, b, d), (u, c, d, a), (v, c, d, b))))


def polygon_checks(vertices):
    edges = list(zip(vertices, vertices[1:]))
    bad = [(i, j) for i, (a, b) in enumerate(edges) for j, (c, d) in enumerate(edges)
           if j > i+1 and (i, j) != (0, len(edges)-1) and segments_intersect(a, b, c, d)]
    return {'closed': vertices[0] == vertices[-1], 'nonadjacent_intersections': bad,
            'simple': vertices[0] == vertices[-1] and not bad and all(a != b for a, b in edges)}


def location(vertices, p):
    if any(on_segment(a, b, p) for a, b in zip(vertices, vertices[1:])):
        return 'BOUNDARY'
    parity = False
    for a, b in zip(vertices, vertices[1:]):
        if (a[1] > p[1]) != (b[1] > p[1]):
            # Compare rational horizontal intersection without floating arithmetic.
            val = (b[0]-a[0])*(p[1]-a[1])-(p[0]-a[0])*(b[1]-a[1])
            if (val > 0) == (b[1] > a[1]):
                parity = not parity
    return 'INSIDE' if parity else 'OUTSIDE'


def quarter_curve(Fcurrent, Fold, p, f, d, sign):
    """Coordinates scaled by four: right/left quarter-offset, square miter joins.

    This literal realization of the printed four-piece curve is a diagnostic;
    its branch assumptions are recorded separately, never inferred from a polygon.
    """
    pts = [node[0] for node in Fcurrent[p:]]
    vectors = [(b[0]-a[0], b[1]-a[1]) for a, b in zip(pts, pts[1:])]
    if not vectors:
        return {'status': 'UNSUPPLIED_SHORT_CURRENT_PREFIX'}
    normals = [(sign*v[1], -sign*v[0]) for v in vectors]
    nano = []
    for i, a in enumerate(pts):
        ns = [normals[0]] if i == 0 else [normals[-1]] if i == len(pts)-1 else list(dict.fromkeys(normals[i-1:i+1]))
        nano.append((4*a[0]+sum(v[0] for v in ns), 4*a[1]+sum(v[1] for v in ns)))
    V = nano + [(4*x, 4*y) for (x, y), t in Fold[f:d+1][::-1]] + [nano[0]]
    return {'status': 'MEASURED_QUARTER_OFFSET_REALIZATION', 'epsilon': [1, 4], 'coordinate_scale': 4,
            'nano_vertices': nano, 'vertices': V, **polygon_checks(V),
            'end_connector_squared_length_scaled16': sum((nano[-1][i]-V[len(nano)][i])**2 for i in (0, 1))}


def analyze(S, model, saved):
    P, O = word(model['paths']['P']), word(model['paths']['O'])
    rows = saved['chronologies']['ledger_SKIP']['steps']
    old = next(r for r in rows if 'O' in r['named_words'])
    cur = next(r for r in rows if 'P' in r['named_words'])
    calls = {r['catalog_index']: r['certificate'] for r in saved['catalog']['fixed_calls']}
    EO, EC = word(calls[old['catalog_index']]['E']), word(calls[cur['catalog_index']]['E'])
    FO, FC = word(old['retained_word']), word(cur['retained_word'])
    # Independently replay saved fixed outputs, without recomputing any call.
    ro = replay_literal(S.physical_system, EO)
    rc = replay_literal(S.physical_system, EC, initial=ro['assembly'])
    replay_match = same(S, FO, ro['retained_word']) and same(S, FC, rc['retained_word'])
    native_P, native_O = path_checks(S, P), path_checks(S, O)
    input_validation = bool(replay_match and native_P['full_seed_replay_complete']
                            and native_O['full_seed_replay_complete'])
    if not input_validation:
        return {'input_validation': False, 'validation_details': {
            'saved_retained_match': replay_match, 'native_P': native_P, 'native_O': native_O}}
    alpha = ro['assembly']; sp, sf = selected(P, S.ell2), selected(FO, S.ell2)
    diff = divergence(S, P, FO, sp['index'], sf['index'])
    q = diff.get('q'); allc = contacts(S, P, FO)
    typed = [r for r in allc if r['fulltype_equal']]
    last = max(typed, key=lambda r: (r['P_index'], r['F_index']))
    qp, gp = last['P_index'], last['F_index']; Q = FO[:gp+1]+P[qp+1:]
    firstmeet = next((r for r in allc if q is not None and r['P_index'] >= q), None)
    stop = rc['stop']; u = len(FC)
    owners = [i for i, (pos, t) in enumerate(FO) if stop and pos == tuple(stop['position'])]
    d = owners[0] if owners else None
    printed_hits = [(i,j) for i,(pos,t) in enumerate(EC) if q is not None and i>q
                    for j,(owner,ot) in enumerate(FO) if pos==owner]
    printed_b, printed_d = min(printed_hits) if printed_hits else (None,None)
    printed_prefix_available = printed_b is not None and len(FC)>=printed_b
    curve = quarter_curve(FC, FO, sp['index'], sf['index'], d, sp['sign']) if d is not None else {'status': 'UNSUPPLIED_NO_STOP_OWNER'}
    curve['scope'] = 'SUBSTITUTED_ACTUAL_STOP_u_CURVE; NOT printed b>q curve'
    if curve.get('simple'):
        V = curve['vertices']; loc = [{'P_index': i, 'location': location(V, (4*pos[0], 4*pos[1]))}
            for i, (pos, t) in enumerate(P) if q is not None and i >= q]
        curve.update(P_suffix_locations=loc, all_curve_below_h=max(y for x, y in V) < 4*S.h,
                     first_suffix_point_location=loc[0]['location'] if loc else None,
                     last_P_point_location=location(V, tuple(4*c for c in P[-1][0])))
    return {'scope': 'PINNED_LOCAL_LITERAL_REPLAY_NOT_GLOBAL_SIMULATION_PREMISES', 'input_validation': input_validation,
        'physical': {'native_P': native_P, 'native_O': native_O,
                     'saved_fixed_outputs_replay_match': replay_match, 'old_stop': ro['stop'], 'current_stop': rc['stop']},
        'actual_records': {'O_rank': old['rank'], 'P_rank': cur['rank'], 'O_original_blocked_after_O': bool(conflicts(S, O, alpha)),
            'P_native_conflicts_retained_FO': conflicts(S, P, alpha),
            'P_native_conflicts_native_O': conflicts(S, P, dict(O)),
            'P_native_compatible_after_current': not conflicts(S, P, rc['assembly']),
            'old_complete': same(S, EO, FO), 'P_selected': sp, 'FO_selected': sf,
            'same_selected_position_and_sign': (sp['col2'], sp['y'], sp['sign']) == (sf['col2'], sf['y'], sf['sign']),
            'O_before_P_printed': printed_before(S, O, P), 'q_g_first_difference': diff,
            'actual_stop_u': u, 'actual_stop_old_owner_d': d,
            'printed_first_stored_E_contact_strictly_after_q': {'b': printed_b, 'd': printed_d},
            'printed_required_retained_prefix_available': printed_prefix_available},
        'contacts': {'all': allc, 'first_at_or_after_q': firstmeet, 'last_fulltype': last},
        'printed_Q': {'orientation': 'RETAINED_OLD_PREFIX_PLUS_NATIVE_P_TAIL', 'qprime': qp, 'gprime': gp,
                     'word': Q, 'checks': path_checks(S, Q), 'compatible_alpha_n': not conflicts(S, Q, alpha),
                     'Q_before_P_printed': printed_before(S, Q, P)},
        'printed_curve_c': {'status': 'NOT_APPLICABLE_NO_CONTACT_BRANCH_FALSE' if any(r['P_index']>=q for r in allc)
                            else 'UNSUPPLIED_REQUIRED_RETAINED_PREFIX' if not printed_prefix_available else 'AVAILABLE_NOT_ANALYZED',
                            'required_retained_prefix_available': printed_prefix_available,
                            'b': printed_b, 'd': printed_d, 'retained_current_length': len(FC),
                            'required_prefix_end': None if printed_b is None else printed_b-1},
        'actual_stop_curve_diagnostic': curve,
        'source_steps': {'L2147_retained_compatibility': not conflicts(S, P, alpha),
                         'L2149_native_older_compatibility': not conflicts(S, P, dict(O)),
                         'L2183_b_exists_gt_q': printed_b is not None,
                         'L2185_retained_current_prefix_exists': printed_prefix_available,
                         'L2172_no_post_q_contact_assumption': not any(r['P_index'] >= q for r in allc) if q is not None else None,
                         'L2212_first_post_q_contact_agreement': None if firstmeet is None else firstmeet['fulltype_equal'],
                         'L2287_or_2290_Q_before_P': printed_before(S, Q, P),
                         'global_S1_S2_S3': 'UNSUPPLIED_BY_FINITE_LOCAL_REPLAY'}}


def audit(fixture, receipt, out):
    target = Path(out)
    if target.exists():
        raise ValueError('refusing overwrite')
    raw = Path(fixture).read_bytes(); packed = Path(receipt).read_bytes(); decoded = gzip.decompress(packed)
    if hashlib.sha256(raw).hexdigest() != FIXTURE_SHA or hashlib.sha256(decoded).hexdigest() != INPUT_SHA:
        raise ValueError('pinned input mismatch')
    model = json.loads(raw); data = json.loads(decoded)['result']['audit']
    if model != data['model']:
        raise ValueError('fixture and saved model differ')
    S = engine.System(model['id'], model['table_NESW'], word(model['seed']), model['h'], model['ell2'],
                      box=tuple(model['zone']['box']), rank=model['rank'], m=model['m'])
    rec = {'status': 'UNKNOWN_IN_PROGRESS', 'fixture_sha256': FIXTURE_SHA, 'accepted_input_decoded_sha256': INPUT_SHA,
           'accepted_input_source': SOURCE, 'source_before_import': BOOT, 'source_before': fingerprints(),
           'source_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()}
    target.parent.mkdir(parents=True, exist_ok=True)
    def save(): target.write_text(json.dumps(rec, indent=2, sort_keys=True)+'\n')
    save()
    def expire(*args): raise TimeoutError('bounded mini audit')
    resource.setrlimit(resource.RLIMIT_CPU, (9, 10)); signal.signal(signal.SIGXCPU, expire)
    signal.signal(signal.SIGALRM, expire); signal.alarm(45)
    try:
        rec['result'] = analyze(S, model, data)
        rec['input_validation'] = rec['result']['input_validation']
        if not rec['input_validation']:
            raise ValueError('physical saved-retained/native input validation mismatch')
        rec['status'] = 'MEASURED_LOCAL_LITERAL'
    except (ValueError, KeyError, IndexError, TimeoutError, MemoryError, AssertionError) as e:
        rec.update(status='UNKNOWN', error=type(e).__name__+': '+str(e))
    finally:
        signal.alarm(0); rec['source_after'] = fingerprints()
        rec['source_stable'] = BOOT == rec['source_before'] == rec['source_after']
        if not rec['source_stable']: rec['status'] = 'INVALIDATED_SOURCE_CHANGE'
        save()
    return rec


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__); p.add_argument('--fixture', required=True)
    p.add_argument('--receipt', required=True); p.add_argument('--out', required=True)
    a = p.parse_args(); result = audit(a.fixture, a.receipt, a.out)
    sys.exit(0 if result['status'] == 'MEASURED_LOCAL_LITERAL' and result['source_stable'] and result.get('input_validation') is True else 1)
