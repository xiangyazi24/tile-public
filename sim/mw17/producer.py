"""Bounded original-seed producer proposals and scoped evidence (310/312).

These helpers return computation data, not public RunOutcome certificates.
The observer publishes them with its required-component coverage.  Neither a
complete proposal list nor a physical blocker supplies the open 312 admission
theorem.  All physical validation delegates to sim.core.
"""
import hashlib
import json
from pathlib import Path

from . import engine as X, ord2
from ..core import semantic_hash, policy_hash, validate_trace, validate_word
from ..core.adapters import full_table_to_mw17

VERSION = '1.0'
FAMILY = 'original-seed-all-rep-E-and-deletion-v1'
_HISTORICAL_REGISTRY = {
    'model.json': 'd5519774d54346ea8003457097b0c425b6b4a741785269717358090c6a5ca513',
    'deletion-result-202.json': '679fed26e7401d71adc23ae6b82f54e7c05f8f698fdb34213ddbd65da6fbbeac',
}
# Current sanitized fixture bytes; original fixture identities stay separate.
_REGISTRY = {
    'model.json': '51ef45a64da7408e41ea65bb22a59c8695e955b102267996ab8559516df7c4a7',
    'deletion-result-202.json': '1d6b2f6325e334c475efe8bbb511c967d04fc811138f011db7671e320d5e75c9',
}


def _hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def _word(word):
    return [(tuple(p), t) for p, t in word]


def _rows(S, word):
    return [(p, tuple(S.types[t][d] for d in 'NESW')) for p, t in _word(word)]


def _same(S, t, u):
    return t in S.types and u in S.types and all(S.types[t][d] == S.types[u][d] for d in 'NESW')


def _conflict(S, alpha, P):
    return any(p in alpha and not _same(S, alpha[p], t) for p, t in _word(P))


def _validate_original(S, P):
    positions = [p for p, _ in P]
    if len(set(positions)) != len(positions):
        raise ValueError('original word repeats a position')
    if any(p in S.seed for p in positions):
        raise ValueError('original word intersects the full seed')
    if not P or P[-1][0][1] != S.h or any(p[1] == S.h for p, _ in P[:-1]):
        raise ValueError('source must be a first-height original word')
    parents = [(p, t) for p, t in S.seed.items() if S.bonds((p, t), P[0])]
    if not parents:
        raise ValueError('source has no full-seed parent')
    validate_word(S.physical_system, parents[0], P)
    return parents[0]


def build_producer_family(ctx, current_pos, older_pos, *, max_pairs=50,
                          max_candidates=200, max_word_tiles=20000):
    """Recompute pair catalogs and calls, never use a caller's certificate cache.

    Family: each selected original's actual returned E replay from alpha, and
    its one-period deletion from the full seed.  All prefixes are inspected by
    the consumer's first-conflict scan.  Unsupported SCFPE, PREFIX-BLOCK and SS
    constructors are explicitly outside this finite family.  H is the supplied
    census domain; its global completeness is a separate evidence obligation.
    """
    caps = dict(max_pairs=max_pairs, max_candidates=max_candidates, max_word_tiles=max_word_tiles)
    if any(type(v) is not int or v < 0 for v in caps.values()) or max_word_tiles < 1:
        raise ValueError('nonnegative integer caps and positive max_word_tiles required')
    S, items = ctx['S'], ctx['items']
    positions = list(dict.fromkeys((current_pos, older_pos)))
    if any(type(p) is not int or not 0 <= p < len(items) for p in positions):
        raise ValueError('original position outside supplied H order')
    H = [_word(w) for w in ctx.get('Hpaths', [P for _, P, _ in items])]
    system_id = semantic_hash(S.physical_system)
    source_binding = {'system_id': system_id,
                      'seed_sha256': _hash(list(S.seed.items())),
                      'H_words_sha256': _hash(H),
                      'current_path_id': _hash(_word(items[current_pos][1])),
                      'older_path_id': _hash(_word(items[older_pos][1])),
                      'policy_id': policy_hash(S.physical_system, caps),
                      'frame': {'m': S.m, 'h': S.h, 'ell2': S.ell2,
                                'box': S.box, 'zone_definition': ctx.get('zone_definition', 'UNSUPPLIED')}}
    candidates, pair_rows, catalogs, omitted = [], [], [], []

    def add(word, source, kind, base, expression):
        candidate_id = source['call_id'] + ':' + kind
        if len(word) > max_word_tiles:
            omitted.append({'id': candidate_id, 'reason': 'max_word_tiles', 'word_tiles': len(word)})
        elif len(candidates) >= max_candidates:
            omitted.append({'id': candidate_id, 'reason': 'max_candidates'})
        else:
            candidates.append({'id': candidate_id, 'word': word, 'replay_kind': 'other_aux',
                               'base': base, 'proposal_kind': kind, 'source_binding': source,
                               'source_expression': expression, 'word_sha256': _hash(word)})

    for pos in positions:
        _, original, _ = items[pos]
        P = _word(original)
        roles = [r for r, n in (('current', current_pos), ('older', older_pos)) if n == pos]
        if len(P) > max_word_tiles:
            catalogs.append({'item_pos': pos, 'roles': roles, 'status': 'CAPPED',
                             'reason': 'source max_word_tiles', 'expected_pairs': None})
            continue
        try:
            parent = _validate_original(S, P)
            pairs, g = X.rep_pairs(S, P, ctx.get('m', S.m))
        except (AssertionError, IndexError, KeyError, TypeError, ValueError) as err:
            catalogs.append({'item_pos': pos, 'roles': roles, 'status': 'ERROR', 'error': str(err)})
            continue
        supplied = ctx.get('pairs', [])
        supplied_matches = _hash(supplied[pos]) == _hash(pairs) if pos < len(supplied) else None
        catalogs.append({'item_pos': pos, 'roles': roles, 'status': 'COMPLETE',
                         'expected_pairs': len(pairs), 'pairs': pairs,
                         'supplied_catalog_matches': supplied_matches,
                         'seed_parent': parent, 'path_id': _hash(P)})
        for pi, pair in enumerate(pairs):
            binding = dict(source_binding, item_pos=pos, roles=roles, path_id=_hash(P),
                           pair_index=pi, pair=pair, original_seed=True)
            call_id = _hash(binding)
            row = {'call_id': call_id, 'item_pos': pos, 'pair_index': pi, 'pair': pair}
            pair_rows.append(row)
            if pi >= max_pairs:
                row.update(status='CAPPED', reason='max_pairs'); continue
            if any(len(w) > max_word_tiles for w in H):
                row.update(status='CAPPED', reason='H source max_word_tiles'); continue
            # The old oracle's numerical guard is a cap, never an escape witness.
            L = pair['j'] - pair['i']
            periods = max(0, (max_word_tiles - pair['j'] - 6) // L)
            row['box_periods'] = periods
            try:
                cert = X.lemma_510(S, H, P, pair, g, box_periods=periods)
            except (AssertionError, IndexError, KeyError, TypeError, RuntimeError, ValueError) as err:
                row.update(status='ERROR', error=type(err).__name__ + ': ' + str(err)); continue
            row.update(leaf=cert.get('leaf'), call_sha256=_hash(cert),
                       validity={f: cert.get(f) for f in ord2.GOOD_FIELDS})
            source = dict(binding, call_id=call_id, call_sha256=row['call_sha256'],
                          leaf=cert.get('leaf'), cutoff=cert.get('k'), box_periods=periods)
            if cert.get('leaf') == 'ESCAPE':
                row.update(status='ESCAPE_UNVERIFIED', reason=cert.get('reason'),
                           literal_escape_validation='UNSUPPLIED')
                if 'declared period bound' in cert.get('reason', ''):
                    row.update(status='CAPPED', reason='numerical period guard')
            elif not ord2.good(cert):
                row.update(status='INVALID_RECORD')
            else:
                row.update(status='VALID_RECORD')
                add(_word(cert['E']), source, 'returned_reference', 'alpha',
                    {'kind': 'recorded_E', 'call_id': call_id})
            # A source expression is a proposal, not a general SCFPE theorem.
            i, j = pair['i'], pair['j']; dx, dy = pair['delta']
            deletion = P[:i+1] + [((x-dx, y-dy), t) for (x, y), t in P[j+1:]]
            add(deletion, source, 'one_period_deletion', 'seed',
                {'kind': 'indexed_source_concat', 'source_id': _hash(P),
                 'parts': [{'start': 0, 'stop': i+1, 'period_coefficient': 0},
                           {'start': j+1, 'stop': len(P), 'period_coefficient': -1}]})
    bad = [r for r in pair_rows if r['status'] not in ('VALID_RECORD',)]
    enumeration_complete = all(c['status'] == 'COMPLETE' for c in catalogs) and not bad and not omitted
    catalog_binding = all(c.get('supplied_catalog_matches') is not False for c in catalogs)
    complete = enumeration_complete and catalog_binding
    coverage = {'family': FAMILY, 'complete': complete,
                'enumeration_complete': enumeration_complete, 'context_catalog_consistent': catalog_binding,
                'expected_pairs': sum(c.get('expected_pairs') or 0 for c in catalogs),
                'attempted_calls': sum(r['status'] != 'CAPPED' or 'leaf' in r for r in pair_rows),
                'returned_candidates': len(candidates), 'catalogs': catalogs, 'pair_outcomes': pair_rows,
                'omitted_candidates': omitted, 'caps': caps,
                'H_complete': ctx.get('coverage', {}).get('H_complete'),
                'scope': 'configured E/deletion family relative to supplied H; not universal producer absence',
                'unsupported_families': ['general PREFIX-BLOCK', 'SCFPE1', 'SCFPE2', 'SS proposals'],
                'universal_producer_absence': 'UNSUPPLIED'}
    return {'candidates': candidates, 'coverage': coverage, 'source_binding': source_binding,
            'provenance': dict(source_binding, adapter=FAMILY, version=VERSION)}


def assess_stage_admission(S, alpha, P, candidate, scan, *, mandatory_F=None,
                           previous_paths=None, records=()):
    """Mechanical first-blocking-prefix evidence; the 312 theorem stays open."""
    alpha, P = dict(alpha), _word(P)
    events = scan.get('trace', [])
    pm = dict(P)
    hit = next((e for e in events if e['action'] == 'GROW' and tuple(e['position']) in pm
                and not _same(S, e['type'], pm[tuple(e['position'])])), None)
    checks = {'base_is_alpha': candidate.get('base', 'alpha') == 'alpha',
              'current_compatible_alpha': not _conflict(S, alpha, P),
              'alpha_nowhere_h': all(p[1] != S.h for p in alpha),
              'first_new_P_conflict': hit is not None}
    result = {'adapter': 'mechanical-312-prefix-v1', 'version': VERSION,
              'candidate_id': candidate['id'], 'status': 'UNSUPPLIED', 'checks': checks,
              'reason': 'P-BLOCKER STAGE/RECORD ADMISSION theorem not supplied',
              'scope': 'mechanical prefix evidence, not an admitted induction update'}
    if hit is None:
        result['status'] = 'REJECTED'; return result
    end = hit['index']
    prefix = _word(candidate['word'])[:end+1]
    checks['trace_matches_candidate_prefix'] = [(tuple(e['position']), e['type']) for e in events
                                                if e['index'] <= end] == prefix
    try:
        physical = validate_trace(S.physical_system, prefix, initial=alpha, allow_agree=True)
        beta = physical['assembly']
        checks['produced_extension_from_given_alpha'] = True
        result['initial_producibility'] = physical['initial_producibility']
    except (ValueError, KeyError, TypeError) as err:
        checks['produced_extension_from_given_alpha'] = False
        result.update(status='REJECTED', error=str(err)); return result
    checks.update(seed_preserved=all(p in beta and _same(S, beta[p], t) for p, t in S.seed.items()),
                  prefix_nowhere_h=all(p[1] != S.h for p in beta), current_P_blocked=_conflict(S, beta, P),
                  mandatory_F_preserved=None if mandatory_F is None else
                      all(p in beta and _same(S, beta[p], t) for p, t in _word(mandatory_F)),
                  predecessor_conflicts_preserved=None if previous_paths is None else
                      all(_conflict(S, alpha, old) and _conflict(S, beta, old) for old in previous_paths))
    newly = [(p, t) for p, t in beta.items() if p not in alpha]
    obligations = []
    for rec in records:
        fields = ('record_id', 'original_id', 'call_id', 'leaf', 'cutoff', 'retained_word',
                  'source_word_ids', 'rep_pair', 'future_owner_extraction')
        obligations.append({'record_id': rec.get('record_id'),
                            'missing_fields': [f for f in fields if f not in rec],
                            'theorem_validation': 'UNSUPPLIED'})
    covered = {p for rec in records for p, t in _word(rec.get('retained_word', []))
               if p in beta and _same(S, beta[p], t)}
    result.update(prefix_word=prefix, prefix_word_sha256=_hash(prefix), first_P_conflict=hit,
                  beta=[[list(p), t] for p, t in sorted(beta.items())],
                  new_tiles=[[list(p), t] for p, t in newly],
                  record_obligations=obligations,
                  uncovered_new_positions=[list(p) for p, _ in newly if p not in covered],
                  record_cover_validation='UNSUPPLIED', generalized_future_stage_theorem='UNSUPPLIED')
    if any(v is False for v in checks.values()):
        result['status'] = 'REJECTED'
    return result


def _registered_202():
    root = Path(__file__).resolve().parents[1] / 'fixtures' / 'mw17' / 'w2-201'
    data = {}
    for name, digest in _REGISTRY.items():
        raw = (root / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError('registered 202 input bytes changed: ' + name)
        data[name] = json.loads(raw)
    return data['model.json'], data['deletion-result-202.json']['literal_SCFPE3']


def registered_202_candidate():
    """One accepted local source expression; no full-residual/frame claim."""
    model, evidence = _registered_202()
    word = [((x, y), t) for x, y, t in evidence['word']]
    return {'id': '202694', 'word': word, 'word_sha256': _hash(word), 'base': 'seed',
            'replay_kind': 'other_aux', 'expression_adapter': 'registered-202694-v1',
            'source_expression': evidence['expression'],
            'source_binding': {'fixture_sha256': dict(_REGISTRY),
                               'historical_fixture_sha256': dict(_HISTORICAL_REGISTRY), 'source_id': _hash(model['A']),
                               'rep_pair': model['REP'], 'source_pin': model['source_pin']}}


def assess_scfpe_expression(S, candidate, scan):
    """Recognize only the accepted 202694 local SCFPE3 expression.

    Generic registered-word concatenation and physical escape are not silently
    promoted to a grammar theorem.  SCFPE1/2 remain unsupported.
    """
    result = {'adapter': 'registered-source-expression-v1', 'version': VERSION,
              'candidate_id': candidate['id'], 'status': 'UNSUPPLIED',
              'scope': 'literal source expression only; no live-stage or full-residual admission'}
    if candidate.get('expression_adapter') != 'registered-202694-v1':
        result['reason'] = 'no accepted grammar adapter for this expression'; return result
    model, registered = _registered_202()
    expected = registered_202_candidate()
    expected_types = full_table_to_mw17(model)['types']
    checks = {'base_is_original_seed': candidate.get('base') == 'seed',
              'registered_expression': candidate.get('source_expression') == expected['source_expression'],
              'registered_binding': candidate.get('source_binding') == expected['source_binding'],
              'registered_word': _word(candidate['word']) == expected['word'],
              'full_ports': {t: [S.types[t][d] for d in 'NESW'] for t in S.types} == expected_types,
              'full_seed': dict(S.seed) == {(x, y): t for x, y, t in model['seed']},
              'h_ell_m': (S.h, S.ell2, S.m) == (model['h'], model['ell_twice'], model['m'])}
    result['checks'] = checks
    if not all(checks.values()):
        result.update(status='REJECTED', reason='registered input/expression mismatch'); return result
    A = [((x, y), t) for x, y, t in model['A']]
    i, j = model['REP']['i'], model['REP']['j']; dx, dy = model['REP']['delta']
    constructed = A[:i+1] + [((x-dx, y-dy), t) for (x, y), t in A[j+1:849]]
    checks['indexed_expression_expands_to_word'] = constructed == expected['word']
    try:
        parent = next((p, t) for p, t in S.seed.items() if S.bonds((p, t), constructed[0]))
        physical = validate_word(S.physical_system, parent, constructed)
        checks['positive_simple_full_seed_word'] = physical['status'] == 'MATCH'
    except (StopIteration, ValueError, KeyError, TypeError) as err:
        result.update(status='REJECTED', reason=str(err)); return result
    first = next((n for n, (p, _) in enumerate(constructed) if not S.inbox(p)), None)
    def registered_zone(p):
        x, y = p[0] // model['m'], p[1] // model['m']; N = model['N']
        return (0 <= x <= N+1 and -1 <= y <= 1) or (x, y) == (-1, 0) or (N <= x <= N+2 and y >= 0)
    checks['registered_zone_exit'] = all(registered_zone(p) for p, _ in constructed[:-1]) and not registered_zone(constructed[-1][0])
    checks['first_outside_registered_true_zone'] = first == 693 and constructed[first] == ((690, 4), 'UpV')
    checks['scan_matches_word'] = _word(scan.get('retained_word', [])) == constructed
    checks['scan_legal_prefix'] = scan.get('legal_prefix') is True
    checks['scan_first_outside'] = bool(scan.get('first_outside') and scan['first_outside']['index'] == 693
                                        and tuple(scan['first_outside']['position']) == (690, 4))
    if not all(checks.values()):
        result.update(status='REJECTED', reason='literal production or trace binding failed'); return result
    result.update(status='VERIFIED', output=3, word_sha256=_hash(constructed), placements=694,
                  first_outside={'index': 693, 'position': [690, 4], 'type': 'UpV'},
                  alpha_compatible=registered['alpha_compatible'],
                  fixture_sha256=dict(_REGISTRY), stage_admission='UNSUPPLIED',
                  registered_zone={'kind': 'flippedL', 'm': model['m'], 'N': model['N']})
    return result
