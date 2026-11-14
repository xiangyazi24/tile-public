#!/usr/bin/env python3
"""Copy of the engine2.run_instance history loop ([historical locator omitted], lines ~710-800) with the
certificate call (REP pair) chosen per H member by an assignment, so that every valid REP pair can be tried
(S-P1 section 2.2).  engine2 is imported and called for every geometric step (census, order_H, rep_pairs,
lemma_510, replay, analyse_residual, own_cut); only the loop and the report assembly are duplicated here.
policy 'first' (assignment = pair 0 everywhere) must give outcomes identical to engine2.run_instance;
validate.py checks that for every validation member.  Stdlib only."""
from .provenance import recorded
import os, sys, time, itertools
from . import harness as H0
X = H0.X


# ---- B5: lazy KERNEL pass --------------------------------------------------------------------------------------------
# engine2.analyse_residual calls exchange_search(...) for the superset (avail=None) and then, at the same index t,
# exchange_search(..., avail=avail) for the KERNEL mode.  Kernel is a subset of superset by engine2's own code:
# the two calls run the identical DFS `rec` (same support, same seed starts, same `earlier` test, same stop rules);
# the only difference is in `allowed` (engine2.py lines 538-541):
#     def allowed(q, u):
#         if q in alpha:
#             return alpha[q] == u
#         return avail is None or avail(q, u)
# so with avail given every branch is a branch of the superset search, pruned further.  Hence found_kernel is a subset
# of found_superset, and an empty superset result implies an empty kernel result.  The wrapper below skips the kernel
# call exactly when the superset call at the same t found nothing.  (A capped superset search is UNKNOWN anyway.)
REAL_EXCHANGE = X.exchange_search
LAZY = [True]
_last = {'empty': False}


def _lazy_exchange(sys_, alpha, P, t, g, eps, avail=None, cap=None):
    kw = {} if cap is None else {'cap': cap}
    if avail is None:
        r = REAL_EXCHANGE(sys_, alpha, P, t, g, eps, **kw)
        _last['empty'] = not r[0]
        return r
    if LAZY[0] and _last['empty']:
        return [], 0, False
    return REAL_EXCHANGE(sys_, alpha, P, t, g, eps, avail=avail, **kw)


X.exchange_search = _lazy_exchange


def krb_of(S, cert, alpha, P, Fs):
    """21-pro-S5 section 2.1-2.2 for one own record: k, r, b (E indices, types compared at positions), blocking
    verdict and class, and the owner record of the stopping tile.  alpha is the state BEFORE this replay, P is
    alpha-compatible.  Fs = retained prefixes of the earlier stages."""
    E, k = cert['E'], cert['k']
    Pm = dict(P)
    r = next((a for a, (p, t) in enumerate(E) if p in Pm and not _type_equal(S, Pm[p], t)), None)
    b = next((a for a, (p, t) in enumerate(E) if p in alpha and not _type_equal(S, alpha[p], t)), len(E))
    out = {'leaf': cert.get('leaf'), 'k': k, 'r': r, 'b': b, 'E_len': len(E),
           'scope': 'legacy wrong-type blocking diagnostic, NOT literal Case-3 positional b',
           'b_definition': 'first E wrong-type conflict with alpha (or len(E))'}
    if r is None:
        out.update(blocks=None, klass='E_has_no_type_conflict_with_P(violates 5.10 output)')
    elif r < b:
        out.update(blocks=True, klass='blocks(r<b)')
    else:
        out['blocks'] = False
        out['klass'] = 'b=r=k+1(immediate)' if b == r == k + 1 else ('b=r>k+1(later stop on P)' if b == r and r > k + 1 else
                       ('k+2<=b<r(stop off P)' if k + 2 <= b < r else 'b<=r(other)'))
    if b < len(E):
        q = E[b][0]
        owner = 'seed' if q in S.seed else next((s_ for s_, F_ in enumerate(Fs) if any(p == q for p, t in F_)), None)
        out.update(stop_tile=E[b], alpha_tile=alpha.get(q), owner_stage=owner, stop_on_P=q in Pm)
    return out


def prepare(S, m=1, census_cap=2000000):
    t0 = time.time()
    rep = {'instance': S.name, 'note': S.note, 'types': len(S.types), 'h': S.h, 'ell_x': S.ell2 / 2, 'm': m,
           'seed': list(S.seed.items())}
    Hs, escapes, dead, prefixes, positions = S.census(cap=census_cap)
    rep['census'] = {'prefixes': prefixes, 'H_count': len(Hs), 'escape_paths': len(escapes), 'dead_ends': len(dead),
                     'producible_positions': len(positions), 'first_h_no_exit_observed': not escapes}
    from .zone_admission import check_simple_path_zone_admission
    admission = check_simple_path_zone_admission(S.physical_system, S.inbox,
        path_states_cap=census_cap, seconds=1.0)
    rep['zone_admission'] = admission
    rep['census']['globally_confined'] = (True if admission['status'] == 'YES' else
                                        False if admission['status'] == 'NO' else None)
    rep['census']['global_confinement_source'] = 'whole-assembly simple seed-path certificate; no h pruning'
    if escapes:
        rep['zone_escape_witnesses'] = [[(p, t) for p, t in r['path'][-3:]] for r in escapes][:5]
    rep['H'] = [[t for p, t in r['path']] for r in Hs]
    ctx = {'S': S, 'm': m, 'rep0': rep, 'H': Hs, 'escapes': escapes, 'escape_last': [r['path'][-1][0] for r in escapes],
           't0': t0, 'cache': {}, 'computation_caps': {'census_cap': census_cap}}
    if Hs:
        items = X.order_H(S, Hs)
        ctx['items'] = items
        ctx['parents'] = [Hs[n]['seed_parent'] for n, P, g in items]
        ctx['Hpaths'] = [r['path'] for r in Hs]
        ctx['pairs'] = [X.rep_pairs(S, P, m)[0] for n, P, g in items]
    return ctx


def _cert(ctx, n, pi):
    key = (n, pi)
    if key not in ctx['cache']:
        _, P, g = ctx['items'][n]
        ctx['cache'][key] = X.lemma_510(ctx['S'], ctx['Hpaths'], P, ctx['pairs'][n][pi], g)
    return ctx['cache'][key]


@recorded
def run_assignment(ctx, assign, skip=False):
    """assign[n] = index into pairs[n] (None when the path has no REP pair).  Returns a run_instance-shaped report;
    the live objects (certs, items) are in rep['_ctx'] and are not JSON material."""
    S, m = ctx['S'], ctx['m']
    rep = dict(ctx['rep0'])
    rep['schedule'] = 'NONPRINTED_SKIP' if skip else 'SOURCE_EVERY_E'
    rep['status'] = 'IN_PROGRESS'
    Hs = ctx['H']
    if not Hs:
        rep['outcome'] = 'H empty'
        rep['status'] = 'COMPLETE'
        rep['seconds'] = round(time.time() - ctx['t0'], 3)
        return rep
    items, parents = ctx['items'], ctx['parents']
    rep['order'] = [[t for p, t in P][:4] + ['..'] + [t for p, t in P][-2:] for n, P, g in items]
    certs, per_path = [], []
    for n, (idx, P, g) in enumerate(items):
        pairs = ctx['pairs'][n]
        entry = {'path_len': len(P), 'ell_glue': g, 'REP_pairs_count': len(pairs), 'REP_pairs_first': pairs[:3]}
        cert = None
        if pairs:
            entry['pair_index'] = assign[n]
            cert = _cert(ctx, n, assign[n])
            entry['lemma_5_10'] = X.summarise(cert)
        else:
            entry['lemma_5_10'] = 'no REP call (no REP pair on this path)'
        certs.append(cert)
        per_path.append(entry)
    rep['paths'] = per_path
    esc = [n for n, c in enumerate(certs) if c is not None and c.get('leaf') == 'ESCAPE']
    norec = [n for n, c in enumerate(certs) if c is None]
    reasons = []
    if esc:
        reasons.append('Lemma 5.10 Conclusion 1 (escape) on path(s) %s' % esc)
    if ctx['escapes']:
        reasons.append('%d producible path(s) leave the zone (Z3 fails: not globally confined)' % len(ctx['escapes']))
    if rep['census']['globally_confined'] is not True:
        reasons.append('global confinement ' + rep['zone_admission']['status'] + ' (whole-path certificate)')
    if any(c and c.get('leaf') == 'UNKNOWN' for c in certs):
        reasons.append('some enclosing calls are UNKNOWN')
    if norec:
        reasons.append('incomplete: path(s) %s have no REP pair (Lemma 5.8 fails for them)' % norec)
    rep['completeness'] = ' | '.join(reasons) if reasons else 'complete: confined, every H member has a REP call and a leaf'
    alpha = dict(S.seed)
    Fs, hist = [], []
    residual = None
    rstate = None
    unavailable = None
    for n, (idx, P, g) in enumerate(items):
        alpha_prev = alpha
        if certs[n] is None or certs[n].get('leaf') in ('ESCAPE', 'UNKNOWN') or 'E' not in certs[n]:
            unavailable = {'stage': n, 'reason': 'missing enclosing record',
                           'leaf': None if certs[n] is None else certs[n].get('leaf')}
            hist.append(dict(unavailable, no_record=True, action='UNAVAILABLE'))
            rep['status'] = 'UNAVAILABLE'
            break
        if skip and X.conflicts(alpha, P, S):
            hist.append({'stage': n, 'skipped': True})
            Fs.append([])
            continue
        krb = krb_of(S, certs[n], alpha_prev, P, Fs)
        F, alpha = X.replay(S, alpha, certs[n]['E'])
        Fs.append(F)
        inv = all(X.conflicts(alpha, items[k][1], S) for k in range(n))
        compat = not X.conflicts(alpha, P, S)
        hist.append({'stage': n, 'f_s': len(F) - 1, 'E_len': len(certs[n]['E']), 'complete': len(F) == len(certs[n]['E']),
                     'INV_predecessors_conflict': inv, 'P_n_compatible': compat, 'alpha_size': len(alpha),
                     'alpha_nowhere_h': all(p[1] != S.h for p in alpha), 'krb': dict(krb, consistent_with_replay=(krb['blocks'] == (not compat))), 'own_cut': X.own_cut(S, certs[n], alpha_prev, P)})
        if compat and residual is None:
            rstate = {'n': n, 'beta': alpha, 'alpha_before': alpha_prev, 'F': F, 'E': certs[n]['E'], 'P': P, 'g': g, 'cert': certs[n]}
            residual = X.analyse_residual(S, items, n, certs, Fs, alpha, parents, 'C-RES residual (own record replayed)',
                                          base_words=X.base_words_of(certs, items), periods=[c['delta'] for c in certs if c])
            # Every-E is an assembly definition, not a stop-at-first-residual search.
            if skip:
                break
    rep['history'] = hist
    rep['final_alpha'] = sorted(alpha.items())
    rep['retained_records'] = Fs
    rep['unavailable'] = unavailable
    if unavailable is None:
        rep['status'] = 'COMPLETE'
    rep['residual'] = residual
    locals_ = []
    lstates = []
    if residual is None and unavailable is None:
        first = next((n for n, c in enumerate(certs) if c is not None and c.get('leaf') in ('P4', 'P8a', 'P9')), None)
        if first is not None:
            F0, a0 = X.replay(S, dict(S.seed), certs[first]['E'])
            Fs0 = [[] for _ in items]
            Fs0[first] = F0
            for n, (idx, P, g) in enumerate(items):
                if n != first and not X.conflicts(a0, P):
                    lstates.append({'n': n, 'beta': a0, 'P': P, 'g': g, 'first': first})
                    locals_.append(X.analyse_residual(S, items, n, certs, Fs0, a0, parents,
                                                      'LOCAL residual: alpha = asm(E_%d) only, P = path %d (no own record replayed)' % (first, n),
                                                      base_words=X.base_words_of(certs, items), periods=[c['delta'] for c in certs if c]))
    rep['local_residuals'] = locals_
    if unavailable is not None:
        rep['outcome'] = 'UNAVAILABLE: missing enclosing record at stage %d; no later record replayed' % unavailable['stage']
    elif residual:
        rep['outcome'] = 'C-RES residual at stage %d; SCFPE(1)=%d SCFPE(2) superset=%d kernel=%s SCFPE(3)=%s' % (
            residual['stage'], len(residual['SCFPE_1_protected_departures']), len(residual['SCFPE_2_exchanges_superset']),
            len(residual.get('SCFPE_2_exchanges_kernel', [])), residual['SCFPE_3_escape_in_alpha'])
    elif locals_:
        rep['outcome'] = 'no C-RES residual in the history; %d local residual(s): ' % len(locals_) + '; '.join(
            'P=%d SCFPE(1)=%d (2)sup=%d (2)ker=%d (3)=%s' % (l['stage'], len(l['SCFPE_1_protected_departures']),
            len(l['SCFPE_2_exchanges_superset']), len(l.get('SCFPE_2_exchanges_kernel', [])), l['SCFPE_3_escape_in_alpha']) for l in locals_)
    else:
        rep['outcome'] = 'all paths with records blocked; no path compatible with alpha'
    rep['seconds'] = round(time.time() - ctx['t0'], 3)
    rep['_ctx'] = {'items': items, 'certs': certs, 'S': S, 'rstate': rstate, 'lstates': lstates}
    return rep


def run_policy(S, m=1, all_rep=False, max_pairs=8, max_assign=32, skip=False, census_cap=2000000):
    """-> (reps, info).  Without all_rep: one report, pair 0 everywhere (engine2 policy).  With all_rep: the product
    of all valid REP pairs of the members (each member limited to max_pairs, the whole product to max_assign
    assignments, pair-0 assignment first); info records every truncation (=> UNKNOWN for exhaustiveness)."""
    ctx = prepare(S, m, census_cap)
    if not ctx['H']:
        return [run_assignment(ctx, [], skip, internal_computation=True)], {'assignments': 1, 'total_assignments': 1, 'truncated': False}, ctx
    sizes = []
    trunc = False
    for pairs in ctx['pairs']:
        k = len(pairs)
        if all_rep and k > max_pairs:
            trunc = True
        sizes.append(max(1, min(k, max_pairs)) if all_rep else 1)
    total = 1
    for pairs in ctx['pairs']:
        total *= max(1, len(pairs))
    reps = []
    for a in itertools.product(*[range(s) for s in sizes]):
        assign = [None if not ctx['pairs'][n] else a[n] for n in range(len(a))]
        reps.append(run_assignment(ctx, assign, skip, internal_computation=True))
        if len(reps) >= max_assign:
            break
    n_enum = 1
    for s in sizes:
        n_enum *= s
    if n_enum > len(reps):
        trunc = True
    return reps, {'assignments': len(reps), 'total_assignments': total, 'truncated': trunc and all_rep}, ctx


# ---- Lemma 5.10 calls over the complete local first-h family (engine.py keeps engine2 parity) ----
PERIOD_BOUNDS = (60, 600, 6000, 60000)


class SearchCap(Exception):
    """A bounded family or order search reached its node/CPU cap (result UNKNOWN)."""


def lemma_510_bounded(sys_, H, A, pair, bounds=PERIOD_BOUNDS):
    """lemma_510 with the numeric pump-period bound retried at each larger bound.

    Only a P1 stop caused by the declared period bound is retried; every other
    leaf is final at the first bound. Returns (certificate, bound used).
    """
    g = X.ell_glue(A, sys_.ell2)
    used = bounds[0]
    c = X.lemma_510(sys_, H, A, pair, g, box_periods=used)
    for bound in bounds[1:]:
        if not ((c.get('leaf') == 'UNKNOWN' and c.get('cap') == 'box_periods') or
                (c.get('leaf') in ('UNKNOWN', 'ESCAPE') and 'period bound' in c.get('reason', ''))):
            break
        used = bound
        c = X.lemma_510(sys_, H, A, pair, g, box_periods=used)
    return c, used


def family_member_search(sys_, E, z, k, g, eps, *, extremal='right_priority', node_cap=300000, seconds=30):
    """Search the complete local first-h family for a member of C(E,z,k,g,eps).

    The family is the one tested by candidate_family: words of local H with the
    typed prefix E[0..r], r>=k+1, a strictly eps-later departure at r (reference
    successor E[r+1]; the excluded endpoint z is not a successor), no edge on the open south ray of the
    cutoff edge E[k]E[k+1], and lowest ell crossing equal to g. Local H means
    positive simple seed-avoiding paths inside the zone, first height h, built
    from the shared positive_successors relation.

    extremal='right_priority' returns the right-priority maximum (smallest r,
    then depth-first in decreasing eps turn rank); extremal='min_code' returns
    the member of least sys_.code over all r. Status is FOUND, EXHAUSTED (the
    family is empty over local H) or UNKNOWN_CAP; a capped right-priority search
    that already found a word reports FOUND_EXTREMALITY_UNKNOWN. Every returned
    word is re-checked by candidate_family.
    """
    t0 = time.process_time()
    ck = (E[k][0][0] + E[k + 1][0][0], E[k][0][1])
    stats = {'nodes': 0, 'per_r': {}}
    best, capped = None, False

    def edge_ok(a, b):
        (x, y), (xx, yy) = a, b
        if y == yy:
            c = x + xx
            if c == ck[0] and y < ck[1]:
                return False
            if c == sys_.ell2 and y < g['y']:
                return False
        return True

    def order(cands, prev):
        if extremal == 'right_priority':
            hin = X.heading(prev[-2][0], prev[-1][0])
            return sorted(cands, key=lambda n: (-(X.turn_rank(hin, X.heading(prev[-1][0], n[0]), eps) or -9), sys_.rank[n[1]]))
        return sorted(cands, key=lambda n: (n[0][0], n[0][1], sys_.rank[n[1]]))

    def dfs(path, used):
        stats['nodes'] += 1
        if stats['nodes'] > node_cap or (stats['nodes'] % 20000 == 0 and time.process_time() - t0 > seconds):
            raise SearchCap()
        p = path[-1][0]
        if p[1] == sys_.h:
            return list(path)
        cands = [(q, u) for q, u in sys_.successors(path[-1]) if q not in sys_.seed and q not in used
                 and sys_.inbox(q) and edge_ok(p, q)]
        for n in order(cands, path):
            path.append(n); used.add(n[0])
            r = dfs(path, used)
            path.pop(); used.discard(n[0])
            if r is not None:
                return r
        return None

    for r in range(k + 1, len(E) - 1):
        prefix = [tuple(x) for x in E[:r + 1]]
        ref = E[r + 1]
        hin, dref = X.heading(E[r - 1][0], E[r][0]), X.heading(E[r][0], ref[0])
        used = {tuple(p) for p, t in prefix}
        firsts = [(q, u) for q, u in sys_.successors(prefix[-1]) if q not in sys_.seed and q not in used and sys_.inbox(q)
                  and edge_ok(prefix[-1][0], q) and X.later(hin, X.heading(E[r][0], q), dref, eps)]
        if not firsts:
            stats['per_r'][r] = 'no first step'
            continue
        found = None
        try:
            for n in order(firsts, prefix):
                used.add(n[0])
                found = dfs(prefix + [n], used)
                used.discard(n[0])
                if found is not None:
                    break
        except SearchCap:
            stats['per_r'][r] = 'CAP'
            capped = True
            if extremal == 'right_priority':
                break
            continue
        stats['per_r'][r] = 'FOUND' if found else 'EXHAUSTED'
        if found is not None:
            if extremal == 'right_priority':
                best = found
                break
            if best is None or sys_.code(found) < sys_.code(best):
                best = found
    stats['cpu'] = time.process_time() - t0
    if best is not None:
        fam, recs = X.candidate_family(sys_, [best], E, z, k, g, eps)
        stats['recheck'] = recs[0].get('verdict')
        if not fam:
            raise AssertionError(('family search word fails candidate_family', recs))
        return ('FOUND_EXTREMALITY_UNKNOWN' if capped else 'FOUND'), best, stats
    return ('UNKNOWN_CAP' if capped else 'EXHAUSTED'), None, stats


def call_at_complete_local_H(sys_, A, pair, domain, *, node_cap=300000, seconds=30, iterations=12):
    """The Lemma 5.10 call of (A, pair) with every candidate family taken over local H.

    lemma_510 consults its finite domain only through candidate_family (R+, S+
    and the P9 enclosing check). Starting from the listed domain, each consulted
    family is searched over local H by family_member_search; an extremal member
    missing from the domain is added and the call is recomputed, until no family
    adds a word. The certificate then carries call_scope='COMPLETE_LOCAL_H';
    a capped search gives 'UNKNOWN_CAP'. Returns (certificate, log, added words).
    This is local-H completeness only, not actual complete H.
    """
    D = [list(w) for w in domain]
    added, log = [], []
    extremality_unknown = False
    g = X.ell_glue(A, sys_.ell2)
    eps = g['sign']
    for it in range(iterations):
        c, bound = lemma_510_bounded(sys_, D, A, pair)
        c['period_bound'] = bound
        queries = []
        if 'Q' in c:
            queries.append(('Rplus', c['Q'], c['z_Q'], pair['j'], 'right_priority'))
        if 'W' in c and 'w' in c:
            queries.append(('Splus', c['W'], c['w'], pair['i'], 'min_code'))
        if c.get('leaf') == 'P9':
            queries.append(('P9_enclosing_check', c['E'], c['z'], pair['j'], 'right_priority'))
        new = False
        for name, E, z, k, mode in queries:
            status, w, stats = family_member_search(sys_, E, z, k, g, eps, extremal=mode, node_cap=node_cap, seconds=seconds)
            log.append({'iteration': it, 'family': name, 'status': status, 'nodes': stats['nodes'],
                        'word_tiles': None if w is None else len(w)})
            if status == 'UNKNOWN_CAP':
                c['call_scope'] = 'UNKNOWN_CAP'
                return c, log, added
            if status == 'FOUND_EXTREMALITY_UNKNOWN':
                extremality_unknown = True
            if w is not None and not any(list(map(tuple, w)) == list(map(tuple, x)) for x in D):
                D.append(w); added.append(w); new = True
                break
        if not new:
            c['call_scope'] = 'UNKNOWN_EXTREMALITY' if extremality_unknown else 'COMPLETE_LOCAL_H'
            return c, log, added
    c['call_scope'] = 'UNKNOWN_ITERATION_CAP'
    return c, log, added


def _type_equal(S, t, u):
    try:
        port = getattr(S, 'port', None)
        if port is None:
            port = lambda tile, side: S.types[tile][side]
        return tuple(port(t, d) for d in 'NESW') == tuple(port(u, d) for d in 'NESW')
    except (KeyError, TypeError, AttributeError):
        return False



def earlier_compatible_word(S, P, alpha, *, exclude=(), node_cap=300000, seconds=30, t_range=None):
    """Search local H for a word W with W prec P and Compat(W, alpha) (terminal T1).

    Local H: positive simple seed-avoiding words inside the zone, first height h,
    built from the shared positive_successors relation. Every candidate keeps
    P's prefix P[0..t-1] and first differs at index t, where it is strictly
    earlier in the printed order: a same-position tile of larger rank, or (t>=2)
    a strictly smaller eps turn rank. No candidate crosses ell below P's selected
    edge, so it keeps P's lowest ell glue. Positions owned by alpha must carry the
    alpha full type. Indices t are searched in increasing order; the first word
    found is re-ordered against P with engine.order_H.

    Returns (status, word, stats): FOUND, EXHAUSTED (no such word in local H for
    the searched t) or UNKNOWN_CAP. exclude lists words not to report.
    """
    t0 = time.process_time()
    g = X.ell_glue(P, S.ell2)
    stats = {'nodes': 0, 'first_difference': None}
    excluded = [tuple((tuple(p), u) for p, u in w) for w in exclude]

    def allowed(q, u):
        if q in S.seed or not S.inbox(q):
            return False
        a = alpha.get(q)
        return a is None or _type_equal(S, u, a)

    def edge_ok(a, b):
        (x, y), (xx, yy) = a, b
        return not (y == yy and x + xx == S.ell2 and y < g['y'])

    def dfs(path, used):
        stats['nodes'] += 1
        if stats['nodes'] > node_cap or (stats['nodes'] % 20000 == 0 and time.process_time() - t0 > seconds):
            raise SearchCap()
        p = path[-1][0]
        if p[1] == S.h:
            return list(path) if tuple(path) not in excluded else None
        for q, u in S.successors(path[-1]):
            if q in used or not allowed(q, u) or not edge_ok(p, q):
                continue
            path.append((q, u)); used.add(q)
            r = dfs(path, used)
            path.pop(); used.discard(q)
            if r is not None:
                return r
        return None

    for t in (t_range if t_range is not None else range(1, len(P))):
        prefix = [tuple(x) for x in P[:t]]
        if not all(allowed(tuple(p), u) for p, u in prefix):
            stats['prefix_incompatible_at'] = t
            break
        used = {tuple(p) for p, u in prefix}
        firsts = []
        for q, u in S.successors(prefix[-1]):
            if q in used or not allowed(q, u) or not edge_ok(prefix[-1][0], q):
                continue
            # clause (B) reversed (engine.clause_b_reversed, 471.3): post-ell differences flip direction
            flip = X.CLAUSE_B['reversed'] and t > g['index']
            if q == tuple(P[t][0]):
                if (S.rank[u] < S.rank[P[t][1]]) if flip else (S.rank[u] > S.rank[P[t][1]]):
                    firsts.append((q, u))
            elif t >= 2:
                hin = X.heading(prefix[-2][0], prefix[-1][0])
                a, b = X.turn_rank(hin, X.heading(prefix[-1][0], q), g['sign']), X.turn_rank(hin, X.heading(prefix[-1][0], P[t][0]), g['sign'])
                if (a > b) if flip else (a < b):
                    firsts.append((q, u))
        try:
            for n in firsts:
                used.add(n[0]); w = dfs(prefix + [n], used); used.discard(n[0])
                if w is not None:
                    stats.update(first_difference=t, cpu=time.process_time() - t0,
                                 order_H_W_first=[n_ for n_, A, gg in X.order_H(S, [{'path': w}, {'path': P}])][0] == 0)
                    return 'FOUND', w, stats
        except SearchCap:
            stats['capped_at_t'] = t; stats['cpu'] = time.process_time() - t0
            return 'UNKNOWN_CAP', None, stats
    stats['cpu'] = time.process_time() - t0
    return 'EXHAUSTED', None, stats


def least_compatible_check(S, census, order_indices, alpha, word, *, report_cap=8):
    """Is `word` least among the alpha-compatible members of a complete local catalog?

    census is a local first-height catalog ({'status', 'words': [{'path': ...}],
    'caps'}), order_indices its printed order (engine.order_H). Members are
    identified by positions and FULL NESW rows. Returns a dict with status LEAST,
    NOT_LEAST (with the earlier compatible members), NOT_IN_CATALOG, or
    UNKNOWN_CAP when the catalog is not complete; an UNKNOWN is never a clear.
    """
    key = lambda w: tuple((tuple(p), tuple(S.port(t,d) for d in 'NESW')) for p, t in w)
    out = {'catalog_status': census.get('status'), 'catalog_caps': census.get('caps'),
           'catalog_words': census.get('word_count', len(census.get('words', [])))}
    if census.get('status') != 'COMPLETE_LOCAL_H' or order_indices is None:
        return dict(out, status='UNKNOWN_CAP', cap_reason=census.get('cap_reason'))
    words = [[(tuple(p), t) for p, t in r['path']] for r in census['words']]
    target = key(word)
    rank = next((n for n, i in enumerate(order_indices) if key(words[i]) == target), None)
    if rank is None:
        return dict(out, status='NOT_IN_CATALOG')
    earlier = [{'rank': n, 'catalog_index': i, 'tiles': len(words[i]),
                'first_difference': next((t for t in range(min(len(words[i]), len(word)))
                                          if key(words[i][t:t + 1]) != key(word[t:t + 1])), None)}
               for n, i in enumerate(order_indices[:rank]) if _compatible_alpha(S, alpha, words[i])]
    return dict(out, status='NOT_LEAST' if earlier else 'LEAST', rank=rank,
                earlier_compatible=earlier[:report_cap], earlier_compatible_count=len(earlier))


def _compatible_alpha(S, alpha, word):
    return all(alpha.get(tuple(p)) is None or _type_equal(S, t, alpha[tuple(p)]) for p, t in word)
