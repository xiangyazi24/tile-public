"""Literal Section-6 Case-3 guards and indices (MW17 L2147, L2183–2184).

This observer consumes a chronological every-E history. It does not establish
zone, complete H, valid enclosing records or target simulation; those are
separate premise gates in ``case3_literal``. Diagnostic candidate indices are
kept even when a guard fails, but only a guarded row is a Case-3 event.
"""
from . import engine
from ..core import replay_literal


def word(value):
    return [(tuple(p), t) for p, t in value]


def same_type(S, a, b):
    """Physical identity is the complete ordered NESW profile, not an alias."""
    physical = S.physical_system
    aa, bb = physical.aliases.get(a, a), physical.aliases.get(b, b)
    if aa in physical.types and bb in physical.types:
        return physical.types[aa].faces == physical.types[bb].faces
    return False


def compatible(S, alpha, P):
    return all(tuple(p) not in alpha or same_type(S, alpha[tuple(p)], t)
               for p, t in P)


def first_position_contact(E, F, q):
    """b is strictly after q and tests POSITIONS, including agreements."""
    positions = {tuple(p) for p, _ in F}
    return next((i for i, (p, _) in enumerate(E)
                 if i > q and tuple(p) in positions), None)


def first_wrong_type_conflict(S, E, other):
    other = dict(word(other)) if not isinstance(other, dict) else other
    return next((i for i, (p, t) in enumerate(E)
                 if tuple(p) in other and not same_type(S, t, other[tuple(p)])), None)


def first_aligned_divergence(S, H, F, p, f):
    """First different positioned physical tile of the selected suffixes.

    Exhausting one suffix without a differing tile is not a geometric fork.
    The caller must not invent an endpoint successor or a divergence index.
    """
    for offset in range(min(len(H) - p, len(F) - f)):
        a, b = H[p + offset], F[f + offset]
        if a[0] != b[0] or not same_type(S, a[1], b[1]):
            return {'q': p + offset, 'g': f + offset}
    return None


def inspect_event(S, H, E, alpha_before, records, *, stage=None):
    """Measure one current replay and guard a literal Case-3 candidate.

    ``records`` is chronological, with ``F`` (retained word), ``native`` and
    ``stage`` per earlier every-E stage. The first prior F containing the
    stopping tile is its birth owner: preceding agreements cannot create it.
    A seed-owned stopping tile is never reassigned to a path owner. Missing
    ownership data returns UNKNOWN, not a fabricated event.
    """
    H, E = word(H), word(E)
    alpha = {tuple(p): t for p, t in alpha_before.items()}
    out = {'status': 'NOT_CASE3', 'stage': stage, 'actual_owner': None,
           'p': None, 'f': None, 'q': None, 'g': None, 'b': None,
           'first_wrong_type_conflict': first_wrong_type_conflict(S, E, alpha),
           'mu_H': first_wrong_type_conflict(S, E, H),
           'mu_definition': 'first E index with a physical type conflict at a position of H',
           'b_definition': 'first E position in actual owner F, strictly after q (MW17 L2183–2184)',
           'scope': 'local literal Case-3 antecedent only; whole theorem premises checked separately'}
    prior_native_checks = [None if r.get('native') is None else
                           not compatible(S, alpha, word(r['native'])) for r in records]
    induction = (False if False in prior_native_checks else
                 None if None in prior_native_checks else True)
    checks = {'H_compatible_with_alpha_before': compatible(S, alpha, H),
              'alpha_conflicts_with_every_prior_native': induction}
    out['prior_native_blocked_checks'] = prior_native_checks
    out['checks'] = checks
    replay = replay_literal(S.physical_system, E, initial=alpha)
    out['replay_stop'] = replay['stop']
    stop = replay['stop']
    checks['valid_replay_to_wrong_owner'] = bool(stop and stop['action'] == 'WRONG_OWNER')
    if stop and stop['action'] == 'NO_LEGAL_ATTACHMENT':
        return dict(out, status='UNKNOWN', reason='replay unavailable or not physically legal')
    if not checks['valid_replay_to_wrong_owner']:
        return dict(out, reason='no wrong-owner stop')
    position = tuple(stop['position'])
    checks['stop_not_seed_owned'] = position not in S.seed
    if not checks['stop_not_seed_owned']:
        return dict(out, reason='stopping tile belongs to the seed')
    # MW17 L1943-1946: if P^{n+1} conflicts
    # with F^{n+1} the induction step is already finished before the case split.
    F_next = E[:stop['index']]
    checks['P_next_not_conflicting_with_F_next'] = compatible(S, dict(F_next), H)
    if not checks['P_next_not_conflicting_with_F_next']:
        return dict(out, reason='P^{n+1} conflicts with F^{n+1}: induction step done before the case split')
    # The paper reasons about ANY k with F^k conflicting with E^{n+1} (L1959-1960): the
    # birth owner of the stopping tile is tried first, then every other conflicting F^k.
    candidates = []
    for ordinal, record in enumerate(records):
        F = word(record.get('F', record.get('retained_word', [])))
        at = next((i for i, (p, t) in enumerate(F)
                   if p == position and same_type(S, t, alpha[position])), None)
        if at is not None:
            candidates.append((record, ordinal, F, at, position))
            break
    first_owner = bool(candidates)
    for ordinal, record in enumerate(records):
        if first_owner and ordinal == candidates[0][1]:
            continue
        F = word(record.get('F', record.get('retained_word', [])))
        c = first_wrong_type_conflict(S, E, F)
        if c is None:
            continue
        cpos = tuple(E[c][0])
        if cpos in S.seed:
            continue
        at = next((i for i, (p, t) in enumerate(F) if p == cpos), None)
        candidates.append((record, ordinal, F, at, cpos))
    checks['actual_owner_available'] = bool(candidates)
    if not candidates:
        return dict(out, status='UNKNOWN', reason='stopping tile has no earlier retained owner record')
    import copy
    results = []
    for cand in candidates:
        r = _evaluate_owner(S, H, E, alpha, stage, copy.deepcopy(out), cand)
        results.append(r)
        if r['status'] == 'LITERAL_CASE3_ANTECEDENT':
            return r
    # "E^{n+1} conflicts with F^k for some k" (L1959-1960): NOT_CASE3 only if every candidate
    # owner is decided NOT_CASE3; an undecided candidate leaves the event UNKNOWN.
    return next((r for r in results if r.get('status') == 'UNKNOWN'), results[0])


def _evaluate_owner(S, H, E, alpha, stage, out, cand):
    checks = out['checks']
    record, ordinal, F, at, position = cand
    checks['owner_F_embedded_in_alpha_before'] = all(
        p in alpha and same_type(S, t, alpha[p]) for p, t in F)
    out['actual_owner'] = {'stage': record.get('stage', ordinal),
                           'ordinal': ordinal, 'F_index': at,
                           'position': position, 'type': alpha.get(position)}
    checks['owner_stage_strictly_earlier'] = (
        type(stage) is int and type(record.get('stage')) is int
        and record['stage'] < stage)
    native = record.get('native')
    if native is None or stage is None or record.get('stage') is None:
        return dict(out, status='UNKNOWN' if checks['H_compatible_with_alpha_before'] else 'NOT_CASE3',
                    reason='owner native or explicit chronological stage missing')
    native = word(native)
    gh, gf = engine.ell_glue(H, S.ell2), engine.ell_glue(F, S.ell2)
    gn = engine.ell_glue(native, S.ell2)
    out['owner_native_visible_crossing'] = gn
    checks['owner_native_and_F_same_crossing_and_sign'] = bool(gn and gf and all(
        gn[key] == gf[key] for key in ('col2', 'y', 'sign')))
    try:
        if engine.CLAUSE_B['reversed']:
            raise ValueError('reversed clause B is a nonprinted order')
        ordered = engine.order_H(S, [{'path': native}, {'path': H}])
        # Never infer strict order from the implementation's code tie-break.
        suffix_native = native[gn['index']:] if gn else []
        suffix_H = H[gh['index']:] if gh else []
        equal = (len(suffix_native) == len(suffix_H) and all(
            a[0] == b[0] and same_type(S, a[1], b[1])
            for a, b in zip(suffix_native, suffix_H)))
        if gn and gh and (gn['y'] != gh['y'] or gn['sign'] != gh['sign']):
            # Clause A (different crossing height or sign) decides the order by itself;
            # the Clause-B suffix comparator applies only to a shared crossing (L1960-1972).
            strict = True
        elif equal:
            strict = engine.equal_suffix_priority(S, native, H)['priority']
        else:
            strict = engine.right_priority(S, suffix_native, suffix_H, gh['sign'])
        if not strict:
            raise ValueError('formal priority unavailable; code tie-break is not evidence')
        checks['owner_native_strictly_before_H_in_printed_order'] = ordered[0][0] == 0
    except (ValueError, AssertionError, KeyError, IndexError, TypeError) as exc:
        return dict(out, status='UNKNOWN', reason='formal owner/native order unavailable: ' + str(exc))
    out['H_visible_crossing'], out['owner_visible_crossing'] = gh, gf
    checks['same_visible_crossing_and_sign'] = bool(gh and gf and all(
        gh[key] == gf[key] for key in ('col2', 'y', 'sign')))
    if not checks['same_visible_crossing_and_sign']:
        return dict(out, reason='visible crossing position or orientation differs')
    out['p'], out['f'] = gh['index'], gf['index']
    fork = first_aligned_divergence(S, H, F, out['p'], out['f'])
    checks['strict_suffix_divergence_available'] = fork is not None
    if fork is None:
        # The case split (L1960-1972) depends only on shared visible glue and sign, so this is
        # still Case 3; but q, g (L2147) are undefined when one aligned suffix is a prefix of
        # the other, so no antecedent with indices can be asserted.
        return dict(out, status='UNKNOWN', case3_shared_glue=True,
                    reason='Case 3 by shared visible glue, but q,g undefined: one aligned suffix is a prefix of the other')
    out.update(fork)
    out['b'] = first_position_contact(E, F, fork['q'])
    checks['position_intersection_after_q_available'] = out['b'] is not None
    if not checks['position_intersection_after_q_available']:
        return dict(out, status='UNKNOWN' if all(checks[k] for k in checks if k != 'position_intersection_after_q_available') else 'NOT_CASE3',
                    reason='no after-q positional intersection; paper index is undefined')
    out['b_owner_index'] = next(i for i, (p, _) in enumerate(F) if p == E[out['b']][0])
    out['b_le_mu_H'] = None if out['mu_H'] is None else out['b'] <= out['mu_H']
    out['status'] = ('NOT_CASE3' if any(v is False for v in checks.values()) else
                     'UNKNOWN' if any(v is None for v in checks.values()) else
                     'LITERAL_CASE3_ANTECEDENT')
    return out
