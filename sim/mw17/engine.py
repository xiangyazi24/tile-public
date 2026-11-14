#!/usr/bin/env python3
"""X1 engine, round-9 edition (party F).  Derived from [historical locator omitted] (same conventions, see its
header) with these additions, all declared in [historical locator omitted]:
  (Z) a true-zone predicate (System(zone=...)) replacing the box; escapes = producible paths leaving the zone;
  (I) a (label, side) port index so successors() is O(matching types), not O(all types);
  (3) D r08 B4 requirement (3): per-candidate record in candidate_family (typed prefix length, departure index and
      directions, excluded/reference successor, ray incidence incl. the join edge, lowest l-edge, tie code);
  (K) KERNEL mode of the output-(2) search (D r08x section 9.4): availability filter over the recorded words with the
      integer span of the recorded period vectors; reported beside the superset search;
  (S) ONE-SEAM diagnostic (D r08x section 4) at every strict copied-interior contact of the residual, leaf by leaf;
  (Q) SKIP schedule (PLAN v8, adopted) as an option beside the unmodified schedule;
  (L) local-residual mode: when the history is incomplete (a path without a REP call), analyse alpha = asm(E_0) of
      the first record against every path compatible with it (brief Q59), and say so.
Standard library only.  Evidence for a declared family only; never a proof (PLAN v8 K31)."""
import json, sys, time, itertools, functools
from ..core.adapters import from_mw17
from ..core import positive_successors, replay_literal, ReplayValidationError, validate_trace

DIRS = {'N': (0, 1), 'E': (1, 0), 'S': (0, -1), 'W': (-1, 0)}
OPP = {'N': 'S', 'S': 'N', 'E': 'W', 'W': 'E'}
HEAD = {'N': 0, 'E': 1, 'S': 2, 'W': 3}


def add(p, v):
    return (p[0] + v[0], p[1] + v[1])


def sub(p, v):
    return (p[0] - v[0], p[1] - v[1])


def heading(a, b):
    d = (b[0] - a[0], b[1] - a[1])
    for k, v in DIRS.items():
        if v == d:
            return k
    raise ValueError(('not adjacent', a, b))


def turn_rank(hin, hout, eps):
    rel = (HEAD[hout] - HEAD[hin]) % 4
    if rel == 2:
        return None
    r = {3: 0, 0: 1, 1: 2}[rel]
    return r if eps > 0 else 2 - r


class System:
    def __init__(self, name, types, seed, h, ell2, box=None, rank=None, note='', zone=None, m=1):
        self.name = name
        self.types = {t: dict(zip('NESW', ports)) for t, ports in types.items()}
        self.seed = dict(seed)
        self.h = h
        self.ell2 = ell2
        self.box = box
        self.zone = zone                    # callable pos -> bool, or None (then the box)
        self.m = m
        self.rank = rank or {t: n for n, t in enumerate(types)}
        self.note = note
        self.physical_system = from_mw17(self.types, self.seed, rank=self.rank)
        # Full oriented glue profiles, not names, are physical tile identities.
        self.aliases = dict(self.physical_system.aliases)
        self.source_types = dict(self.types)
        old_rank = self.rank
        self.types = {t: self.types[t] for t in self.physical_system.types}
        self.seed = dict(self.physical_system.seed)
        self.rank = {t: min(old_rank[a] for a, owner in self.aliases.items() if owner == t)
                     for t in self.types}
        self.index = {}                     # (side, label) -> [types having that label on that side]
        for t, pd in self.types.items():
            for s, lab in pd.items():
                if lab is not None:
                    self.index.setdefault((s, lab), []).append(t)

    def port(self, t, side):
        return self.types[self.aliases.get(t, t)][side]

    def bonds(self, a, b):
        try:
            direction = 'NESW'.index(heading(a[0], b[0]))
        except ValueError:
            return False
        return self.physical_system.bond_strength(self.aliases.get(a[1], a[1]), self.aliases.get(b[1], b[1]), direction) > 0

    def inbox(self, p):
        if self.zone is not None:
            return self.zone(p)
        x0, x1, y0, y1 = self.box
        return x0 <= p[0] <= x1 and y0 <= p[1] <= y1

    def successors(self, node):
        p,t = node
        yield from positive_successors(self.physical_system, (tuple(p),self.aliases.get(t,t)))

    def seed_starts(self):
        for sp, st in self.seed.items():
            for q, receiver in positive_successors(self.physical_system, (sp, st)):
                if q not in self.seed:
                    yield sp, (q, receiver)

    def code(self, path):
        return tuple((p[0], p[1], self.rank[self.aliases.get(t, t)]) for p, t in path)

    def census(self, cap=2000000, *, stop_on_zone_exit=True):
        """Positive simple seed-rooted paths, stopped at first h or a dead end.

        Default legacy policy additionally stops at the first zone exit. With
        stop_on_zone_exit=False the original zone remains unchanged: each
        branch's first outside prefix is recorded, and exploration continues
        to h/death. This is physical first-h coverage only if the DFS completes;
        a cap still raises, never certifying an empty H or global confinement.
        The return tuple and default traversal order are unchanged.
        """
        H, escapes, dead = [], [], []
        count = [0]
        positions = set()
        sys.setrecursionlimit(100000)

        def rec(parent, path, used, outside_seen=False):
            count[0] += 1
            if count[0] > cap:
                raise RuntimeError('census cap exceeded')
            p, t = path[-1]
            positions.add(p)
            outside = not self.inbox(p)
            if outside and not outside_seen:
                escapes.append({'seed_parent': parent, 'path': path})
                if stop_on_zone_exit:
                    return
            if p[1] == self.h:
                H.append({'seed_parent': parent, 'path': path})
                return
            ext = False
            for q, u in self.successors(path[-1]):
                if q in self.seed or q in used:
                    continue
                ext = True
                rec(parent, path + [(q, u)], used | {q}, outside_seen or outside)
            if not ext:
                dead.append(path)
        for sp, start in self.seed_starts():
            rec(sp, [start], {start[0]})
        # A physical positioned word is one native, even with several seed parents.
        unique = {}
        for rec in H:
            unique.setdefault(tuple(rec['path']), rec)
        return list(unique.values()), escapes, dead, count[0], positions

    def canonical_word(self, word):
        return [(tuple(p), self.aliases.get(t, t)) for p, t in word]

    def global_zone_admission(self, *, states_cap=10000, seconds=1.0):
        from .zone_admission import check_relaxed_zone_admission
        return check_relaxed_zone_admission(self.physical_system, self.inbox,
                                            states_cap=states_cap, path_states_cap=states_cap,
                                            seconds=seconds)


# ---------- path geometry ----------
def hedges(path):
    out = []
    for t in range(len(path) - 1):
        (x, y), (xx, yy) = path[t][0], path[t + 1][0]
        if y == yy:
            out.append((t, x + xx, y, 'E' if xx > x else 'W'))
    return out


def visible(path, t):
    (x, y), (xx, yy) = path[t][0], path[t + 1][0]
    assert y == yy
    col = x + xx
    return not any(c == col and yy2 < y for (t2, c, yy2, d) in hedges(path) if t2 != t)


def ray_hit(edge_mid_col, edge_y, path):
    return [t for (t, c, yy, d) in hedges(path) if c == edge_mid_col and yy < edge_y]


def ell_glue(path, ell2):
    cr = [(y, t, d) for (t, c, y, d) in hedges(path) if c == ell2]
    if not cr:
        return None
    y, t, d = min(cr)
    return {'index': t, 'y': y, 'sign': +1 if d == 'E' else -1, 'col2': ell2}


def _literal_pair_context(system, path, ell2):
    """Immutable-by-convention per-word geometry, shared by the single kernel.

    South visibility is equivalent to minimal y in the horizontal midpoint
    column. Precompute once instead of rescanning the path for every pair.
    """
    physical = getattr(system, 'physical_system', system)
    path = [(tuple(p), physical.aliases[t]) for p, t in path]
    edges = hedges(path)
    lowest = {}
    for _, col, y, _ in edges:
        lowest[col] = min(y, lowest.get(col, y))
    visible_edges = {i for i, col, y, _ in edges if y == lowest[col]}
    crossings = [(y, i, d) for i, col, y, d in edges if col == ell2]
    g = None
    if crossings:
        y, i, d = min(crossings)
        g = {'index': i, 'y': y, 'sign': 1 if d == 'E' else -1, 'col2': ell2}
    return {'physical': physical, 'path': path, 'edges': edges,
            'visible': visible_edges, 'crossing': g, 'ell2': ell2}


def literal_pair_checks(system, path, i, j, *, m, ell2, sign=None):
    """Single six-condition predicate; h/global hypotheses checked separately.

    No after-ell or equal-receiver restriction. Explicit sign cannot override
    an actual crossing; without a crossing only geometry_holds is meaningful.
    """
    return _literal_pair_checks_context(_literal_pair_context(system,path,ell2),i,j,m=m,sign=sign)


def _literal_pair_checks_context(context, i, j, *, m, sign=None):
    """Only six-check kernel, used by public checks and bulk pair generation."""
    physical, path, ell2 = context['physical'], context['path'], context['ell2']
    if not (type(i) is int and type(j) is int and 0 <= i < j < len(path)-1):
        raise ValueError('pair requires ordered edge indices i < j')
    g = context['crossing']
    eps = g['sign'] if sign is None and g is not None else sign
    if type(eps) is not int or eps not in (-1, 1):
        raise ValueError('pair requires a visible ell crossing or explicit reflected sign')
    if g is not None and sign is not None and sign != g['sign']:
        raise ValueError('explicit sign contradicts the actual visible ell crossing')
    dx = path[j][0][0] - path[i][0][0]
    dy = path[j][0][1] - path[i][0][1]
    face, direction = (1, 'E') if eps > 0 else (3, 'W')
    a = physical.types[path[i][1]].faces[face]
    b = physical.types[path[j][1]].faces[face]
    horizontal = all(heading(path[k][0], path[k+1][0]) == direction for k in (i, j))
    checks = {
        '1_side_of_actual_ell': eps*(2*path[i][0][0]-ell2) > 0,
        '2_horizontal_distance': abs(dx) >= 3*m,
        '3_direction': eps*dx > 0,
        '4_visible_same_orientation': horizontal and all(k in context['visible'] for k in (i,j)),
        '5_same_positive_glue_type': a is not None and a.strength > 0 and a == b,
        '6_vertical_distance': abs(dy) <= 3*m,
    }
    return {'holds': g is not None and all(checks.values()),
            'geometry_holds': all(checks.values()),
            'literal_pair_status': ('HOLDS' if all(checks.values()) else 'FAILS') if g is not None else 'UNAVAILABLE',
            'scope': 'literal six-condition pair' if g is not None else 'geometry only: no actual visible ell crossing; explicit sign is not a literal premise',
            'checks': checks, 'i': i, 'j': j,
            'delta': (dx,dy), 'sign': eps, 'ell_crossing': g,
            'extra_restrictions': []}


def rep_pairs(sys_, path, m=1, *, require_receiver_equality=False, require_after_ell=False):
    context = _literal_pair_context(sys_,path,sys_.ell2)
    path, g = context['path'], context['crossing']
    if g is None:
        return [], g
    eps = g['sign']
    hs = [(t,c,y,d) for t,c,y,d in context['edges']
          if (d == 'E') == (eps > 0) and t in context['visible']
          and eps*(2*path[t][0][0]-sys_.ell2)>0]
    pairs = []
    restrictions = (["receiver_full_profile_equality"] if require_receiver_equality else []) + (
                    ["indices_after_selected_ell_crossing"] if require_after_ell else [])
    for (i,ci,yi,di), (j,cj,yj,dj) in itertools.combinations(hs,2):
        r = _literal_pair_checks_context(context,i,j,m=m)
        if not r['holds']:
            continue
        if require_receiver_equality and path[i+1][1] != path[j+1][1]:
            continue
        if require_after_ell and not (i > g['index'] and j > g['index']):
            continue
        pairs.append({'i':i,'j':j,'delta':r['delta'],
                      'label':sys_.port(path[i][1], 'E' if eps>0 else 'W'),
                      'extra_restrictions':list(restrictions)})
    return pairs, g


def _priority_canonical_words(system, *words):
    """Canonical full-profile identity for System and explicit geometry stubs.

    Stub compatibility requires all four oriented faces, never symbolic-name
    equality as a substitute for physical identity.
    """
    if hasattr(system, 'canonical_word'):
        return tuple(system.canonical_word(word) for word in words)
    aliases, owners = {}, {}
    rank = getattr(system, 'rank', {})
    names = sorted(system.types, key=lambda name: (rank.get(name, 0), name))
    for name in names:
        row = system.types[name]
        profile = tuple(row[face] for face in 'NESW')
        aliases[name] = owners.setdefault(profile, name)
    return tuple([(tuple(p), aliases[t]) for p, t in word] for word in words)


def right_priority(sys_, P, Q, eps):
    P, Q = _priority_canonical_words(sys_, P, Q)
    n = min(len(P), len(Q))
    t = next((u for u in range(n) if P[u] != Q[u]), None)
    if t is None:
        return 0
    if P[t][0] == Q[t][0]:
        return +1 if sys_.rank[P[t][1]] < sys_.rank[Q[t][1]] else -1
    assert t >= 2, ('first two positions must agree', P[:2], Q[:2])
    hin = heading(P[t - 2][0], P[t - 1][0])
    rp, rq = turn_rank(hin, heading(P[t - 1][0], P[t][0]), eps), turn_rank(hin, heading(Q[t - 1][0], Q[t][0]), eps)
    return +1 if rp > rq else -1


def later(hin, hout, href, eps):
    a, b = turn_rank(hin, hout, eps), turn_rank(hin, href, eps)
    return a is not None and b is not None and a > b


def candidate_family(sys_, H, E, z, k, g, eps):
    """C(E, z, k, g): list of (Y, r); also the per-candidate records of every tested H member (D r08 B4 (3))."""
    H = [sys_.canonical_word(Y) for Y in H]
    E = sys_.canonical_word(E)
    z = sys_.canonical_word([z])[0]
    out, records = [], []
    ck = (E[k][0][0] + E[k + 1][0][0], E[k][0][1])
    assert E[k][0][1] == E[k + 1][0][1], 'cutoff edge must be horizontal'
    for Y in H:
        n = min(len(Y), len(E))
        r = next((u for u in range(n) if Y[u] != E[u]), n) - 1
        rec = {'typed_agreement_through': r, 'k': k}
        if r < k + 1 or r > len(E) - 1 or len(Y) <= r + 1:
            rec['verdict'] = 'no post-cutoff typed agreement / departure index'
            records.append(rec)
            continue
        # Paper P4: j < r <= |Q|-1 (L1502-1503); at r = |Q|-1 the reference successor is q_{|Q|} = z.
        ref = E[r + 1] if r + 1 < len(E) else z
        hin = heading(E[r - 1][0], E[r][0])
        dY, dref = heading(Y[r][0], Y[r + 1][0]), heading(E[r][0], ref[0])
        rec.update(departure_index=r, incoming=hin, candidate_step=dY, reference_successor=ref,
                   reference_step=dref, at_end_of_E=(r + 1 == len(E)),
                   turn_ranks=(turn_rank(hin, dY, eps), turn_rank(hin, dref, eps)))
        if not later(hin, dY, dref, eps):
            rec['verdict'] = 'departure not strictly eps-later'
            records.append(rec)
            continue
        hits = ray_hit(ck[0], ck[1], Y)
        rec['ray_incidence_edges'] = hits
        if hits:
            rec['verdict'] = 'hides the cutoff edge (join included)'
            records.append(rec)
            continue
        gy = ell_glue(Y, sys_.ell2)
        rec['lowest_ell_edge'] = gy
        if gy is None or gy['y'] != g['y'] or gy['sign'] != g['sign']:
            rec['verdict'] = 'lowest ell-edge differs'
            records.append(rec)
            continue
        rec['verdict'] = 'MEMBER'
        rec['tie_code'] = sys_.code(Y)[:6]
        records.append(rec)
        out.append((Y, r))
    return out, records


def maximum(sys_, members, eps):
    best = members[0]
    for Y in members[1:]:
        if right_priority(sys_, Y[0], best[0], eps) > 0:
            best = Y
    for Y in members:
        assert Y is best or right_priority(sys_, best[0], Y[0], eps) > 0
    return best


def grow(sys_, prefix, tail, g):
    word = list(prefix)
    used = {p for p, t in word}
    for n, node in enumerate(tail):
        p, t = node
        prev = word[-1]
        assert sys_.bonds(prev, node), ('translated bond missing', prev, node)
        if p in sys_.seed:
            return word, {'kind': 'collision', 'with': 'seed', 'tile': node, 'offset': n}
        if p in used:
            return word, {'kind': 'collision', 'with': 'word', 'tile': node, 'offset': n}
        if not sys_.inbox(p):
            return word, {'kind': 'escape', 'tile': node, 'offset': n}
        if prev[0][1] == p[1] and prev[0][0] + p[0] == sys_.ell2 and p[1] < g['y']:
            return word, {'kind': 'lower_ell', 'tile': node, 'offset': n}
        if p[1] == sys_.h:
            return word + [node], {'kind': 'reaches_h', 'tile': node, 'offset': n}
        word.append(node)
        used.add(p)
    return word, {'kind': 'complete'}


def pump_word(A, i, j, n):
    L = j - i
    if n <= i:
        return A[n]
    a, b = divmod(n - i - 1, L)
    p, t = A[i + 1 + b]
    dx, dy = A[j][0][0] - A[i][0][0], A[j][0][1] - A[i][0][1]
    return ((p[0] + a * dx, p[1] + a * dy), t)


def _outside_result(sys_, cert, word, reason):
    """A paper contradiction is not automatically a produced outside tile."""
    word = sys_.canonical_word(word)
    checked = validate_trace(sys_.physical_system, word)
    outside = next((i for i,(p,t) in enumerate(word) if not sys_.inbox(p)), None)
    if checked.get('status') == 'MATCH' and outside is not None:
        witness = word[:outside+1]
        cert.update(leaf='ESCAPE', reason=reason, at=witness[-1],
                    outside_word=witness, outside_trace_validation=validate_trace(sys_.physical_system,witness))
    else:
        cert.update(leaf='UNKNOWN', reason=reason + '; no replayed outside tile established',
                    unresolved='paper-derived alternative requires its missing hypotheses',
                    attempted_trace_status=checked.get('status'))
    return cert


def lemma_510(sys_, H, A, pair, g, box_periods=60):
    H = [sys_.canonical_word(Y) for Y in H]
    A = sys_.canonical_word(A)
    i, j = pair['i'], pair['j']
    delta = pair['delta']
    eps = g['sign']
    L = j - i
    cert = {'i': i, 'j': j, 'delta': delta, 'L': L, 'eps': eps, 'A': A}
    Q = list(A[:j + 1])
    used = {p for p, t in Q}
    n = j + 1
    while True:
        node = pump_word(A, i, j, n)
        p, t = node
        assert sys_.bonds(Q[-1], node), 'PUMP3 failed'
        if p in sys_.seed or p in used:
            zq = node
            break
        if not sys_.inbox(p):
            return _outside_result(sys_,cert,Q+[node],'P1: pump leaves the zone')
        if p[1] == sys_.h:
            return _outside_result(sys_,cert,Q+[node],'P2: pump reaches height h')
        Q.append(node)
        used.add(p)
        n += 1
        if n - j > box_periods * L + 5:
            cert.update(leaf='UNKNOWN', reason='P1: numeric pump budget exhausted', at=node, cap='box_periods', box_periods=box_periods)
            return cert
    cert['Q'] = Q
    cert['Q_len'] = len(Q)
    cert['z_Q'] = zq
    cert['P3_hits_seed_or_prefix'] = (zq[0] in sys_.seed) or any(zq[0] == p for p, t in A[:j + 1])
    Rp, recs = candidate_family(sys_, H, Q, zq, j, g, eps)
    cert['Rplus_size'] = len(Rp)
    cert['Rplus_records'] = recs
    if not Rp:
        cert.update(leaf='P4', k=j, E=Q, z=zq, D=Q[j + 1:] + [zq])
        return finish(sys_, H, A, cert, g, eps)
    AR, r = maximum(sys_, Rp, eps)
    cert['A_R'] = AR
    cert['r'] = r
    tail = [(sub(p, delta), t) for p, t in AR[j + 1:]]
    W, stop = grow(sys_, A[:i + 1], tail, g)
    cert['W_stop'] = stop
    if stop['kind'] in ('complete', 'escape', 'reaches_h'):
        return _outside_result(sys_,cert,W+([stop['tile']] if stop['kind']=='escape' else []),
                               'P6: backward word '+stop['kind'])
    w = stop['tile']
    cert['W'] = W
    cert['w'] = w
    Sp, recs = candidate_family(sys_, H, W, w, i, g, eps)
    cert['Splus_size'] = len(Sp)
    cert['Splus_records'] = recs
    if not Sp:
        cert.update(leaf='P8a', k=i, E=W, z=w, D=W[i + 1:] + [w])
        return finish(sys_, H, A, cert, g, eps)
    AS, b = min(Sp, key=lambda Yr: sys_.code(Yr[0]))
    cert['A_S'] = AS
    cert['b'] = b
    ftail = [(add(p, delta), t) for p, t in AS[i + 1:]]
    E, stop = grow(sys_, A[:j + 1], ftail, g)
    cert['E_stop'] = stop
    if stop['kind'] in ('complete', 'escape', 'reaches_h'):
        return _outside_result(sys_,cert,E+([stop['tile']] if stop['kind']=='escape' else []),
                               'P9: forward word '+stop['kind'])
    zE = stop['tile']
    cert.update(leaf='P9', k=j, E=E, z=zE, D=E[j + 1:] + [zE])
    viol, _ = candidate_family(sys_, H, E, zE, j, g, eps)
    cert['P9_EC_violators'] = [Y for Y, r in viol]
    return finish(sys_, H, A, cert, g, eps)


def finish(sys_, H, A, cert, g, eps):
    E, k, z = cert['E'], cert['k'], cert['z']
    ck = (E[k][0][0] + E[k + 1][0][0], E[k][0][1])
    cert['cutoff_mid'] = ck
    cert['cutoff_visible_in_E'] = not ray_hit(ck[0], ck[1], E)
    cert['E_nowhere_h'] = all(p[1] != sys_.h for p, t in E)
    gE = ell_glue(E, sys_.ell2)
    cert['E_same_ell_glue'] = gE is not None and gE['y'] == g['y'] and gE['sign'] == g['sign']
    Apos = {p: t for p, t in A}
    cert['E_conflicts_A'] = bool(conflicts(Apos, E, sys_))
    cert['EC'] = len(candidate_family(sys_, H, E, z, k, g, eps)[0]) == 0
    cert['REP_VIS'] = not ray_hit(ck[0], ck[1], A)
    cert['NRTC'] = all(p != A[k][0] for p, t in cert['D'])
    return cert


# ---------- section 6 ----------
def legacy_order_H(sys_, H):
    items = []
    for n, rec in enumerate(H):
        P = rec['path']
        g = ell_glue(P, sys_.ell2)
        assert g is not None, 'path without l-crossing'
        items.append((n, P, g))

    def cmp(a, b):
        (na, Pa, ga), (nb, Pb, gb) = a, b
        if ga['y'] != gb['y']:
            return -1 if ga['y'] > gb['y'] else 1
        if ga['sign'] != gb['sign']:
            return -1 if ga['sign'] > gb['sign'] else 1
        SA, SB = Pa[ga['index']:], Pb[gb['index']:]
        if SA == SB:
            return -1 if sys_.code(Pa) < sys_.code(Pb) else 1
        rp = right_priority(sys_, SA, SB, ga['sign'])
        if rp == 0:
            return -1 if sys_.code(Pa) < sys_.code(Pb) else 1
        return 1 if rp > 0 else -1
    items.sort(key=functools.cmp_to_key(cmp))
    return items


def equal_suffix_priority(sys_, P, Q):
    """Printed MW17v2 pp.34--35 fallback, ordinary RIGHT priority.

    Rebase Def.2.7 at a shared consecutive full-tile pair. Only coordinatewise
    minimal deciding common-run starts are eligible: a later rejoined run must
    not replace an earlier divergence. For incomparable starts we require
    consistent decisions; conflicting votes are outside this conservative
    adapter's coverage, not a claim that the paper's order is undefined.
    Matching-run interior starts give the same divergence and are omitted.
    """
    P, Q = _priority_canonical_words(sys_, P, Q)
    def key(node):return node[0],tuple(sys_.types[getattr(sys_, 'aliases', {}).get(node[1],node[1])][d] for d in 'NESW')
    A,B=list(map(key,P)),list(map(key,Q))
    if A==B:return {'priority':0,'source':'IDENTICAL_FULL_TYPED_WORD','anchors':[]}
    edges={}
    for b in range(len(B)-1):edges.setdefault((B[b],B[b+1]),[]).append(b)
    candidates=[]
    for a in range(len(A)-1):
        for b in edges.get((A[a],A[a+1]),[]):
            if a and b and A[a-1]==B[b-1]:continue
            offset=2
            while a+offset<len(A) and b+offset<len(B) and A[a+offset]==B[b+offset]:offset+=1
            if a+offset==len(A) and b+offset==len(B):continue
            if a+offset==len(A) or b+offset==len(B):
                raise ValueError('printed equal-suffix priority unsupported: shared-run exhaustion before disagreement')
            pa,qa=P[a+offset],Q[b+offset]
            if pa[0]==qa[0]:
                rp,rq=sys_.rank[pa[1]],sys_.rank[qa[1]]
                if rp==rq:raise ValueError('printed type priority requires distinct ranks for distinct full types')
                vote=1 if rp<rq else -1;kind='TYPE_PRIORITY'
            else:
                incoming=heading(P[a+offset-2][0],P[a+offset-1][0])
                pr=turn_rank(incoming,heading(P[a+offset-1][0],pa[0]),1)
                qr=turn_rank(incoming,heading(Q[b+offset-1][0],qa[0]),1)
                if pr is None or qr is None or pr==qr:
                    raise ValueError('printed right-priority divergence is not a supported simple unit turn')
                vote=1 if pr>qr else -1;kind='GEOMETRIC_TURN'
            candidates.append({'P_anchor':a,'Q_anchor':b,'P_divergence':a+offset,'Q_divergence':b+offset,
                               'priority':vote,'kind':kind})
    minimal=[r for r in candidates if not any(s['P_anchor']<=r['P_anchor'] and s['Q_anchor']<=r['Q_anchor'] and
                (s['P_anchor']<r['P_anchor'] or s['Q_anchor']<r['Q_anchor']) for s in candidates)]
    votes={r['priority'] for r in minimal}
    if len(votes)>1:raise ValueError('printed equal-suffix priority unsupported: incomparable shared anchors disagree')
    return {'priority':next(iter(votes)) if votes else None,
            'source':'RIGHT_PRIORITY_MINIMAL_SHARED_PAIR' if votes else 'LEXICAL_NO_DECIDING_SHARED_PAIR',
            'anchors':minimal,'discarded_later_runs':len(candidates)-len(minimal)}


# Clause (B) direction knob (471.3). Printed: for distinct post-ell suffixes of sign +,
# the right-priority suffix is LATER (L1823-1828); reversed (prec^r): it is EARLIER.
# Clause (A), the sign bullet and the equal-suffix bullet are unchanged. Only the
# path-order sites of the maintained pipeline read it (order_H here, history.earlier_compatible_word);
# the frozen engine2 exchange_search (legacy residual analysis only) stays printed. Geometric
# priority (Lemma 5.10 P5 maximum, Theorem 5.11 turns, Conclusion 2(ii), SIDE_FP) is never reversed.
CLAUSE_B = {'reversed': False}


class clause_b_reversed:
    """Context manager: evaluate the path order with clause (B) reversed (471.3 prec^r)."""
    def __init__(self, on=True):
        self.on = bool(on)

    def __enter__(self):
        self.saved = CLAUSE_B['reversed']; CLAUSE_B['reversed'] = self.on
        return self

    def __exit__(self, *exc):
        CLAUSE_B['reversed'] = self.saved
        return False


def order_H(sys_, H):
    """Printed formal path order; legacy_order_H retains engine2's code tie.

    Only the identical-post-ell-suffix fallback differs from engine2: ordinary
    whole/pre-ell right priority comes first, independent of the ell sign.
    The strict-suffix formal bullets keep their existing sign convention.
    """
    items=[]
    for n,rec in enumerate(H):
        P=rec['path'];g=ell_glue(P,sys_.ell2)
        assert g is not None,'path without l-crossing'
        items.append((n,P,g))
    def cmp(a,b):
        na,Pa,ga=a;nb,Pb,gb=b
        if ga['y']!=gb['y']:return -1 if ga['y']>gb['y'] else 1
        if ga['sign']!=gb['sign']:return -1 if ga['sign']>gb['sign'] else 1
        key=lambda node:(node[0],tuple(sys_.types[getattr(sys_, 'aliases', {}).get(node[1],node[1])][d] for d in 'NESW'))
        SA,SB=Pa[ga['index']:],Pb[gb['index']:]
        if list(map(key,SA))==list(map(key,SB)):
            result=equal_suffix_priority(sys_,Pa,Pb);priority=result['priority']
            if priority is not None:return -priority
            ca,cb=sys_.code(Pa),sys_.code(Pb)
            return -1 if ca<cb else 1 if ca>cb else 0
        rp=right_priority(sys_,SA,SB,ga['sign'])
        if rp==0:return -1 if sys_.code(Pa)<sys_.code(Pb) else 1
        later=rp>0
        if CLAUSE_B['reversed']:later=not later
        return 1 if later else -1
    items.sort(key=functools.cmp_to_key(cmp))
    return items


def replay(sys_, alpha, E):
    """Legacy retained-prefix API; all physical births are core-validated.

    Wrong owners retain the preceding prefix. Invalid initial assemblies,
    malformed requests and unavailable births fail closed, rather than
    becoming an apparent successful record or owner stop.
    """
    E = sys_.canonical_word(E)
    alpha = {tuple(p):sys_.aliases.get(t,t) for p,t in alpha.items()}
    result = replay_literal(sys_.physical_system, E, initial=alpha)
    if result['stop'] is not None and result['stop']['action'] == 'NO_LEGAL_ATTACHMENT':
        raise ReplayValidationError(result)
    return result['retained_word'], result['assembly']


def conflicts(alpha, P, system=None):
    """Physical conflict; raw aliases require their system, canonical words do not.

    Every maintained System census/replay uses canonical profile owners. An
    external symbolic word must supply system so its aliases can be resolved.
    """
    physical = getattr(system, 'physical_system', system)
    aliases = physical.aliases if physical is not None else {}
    return any(p in alpha and aliases.get(alpha[p], alpha[p]) != aliases.get(t,t) for p,t in P)


def gamma_edges(sys_, Fs, parents):
    edges = set()
    seedpos = list(sys_.seed.items())
    for (p, t), (q, u) in itertools.combinations(seedpos, 2):
        if sys_.bonds((p, t), (q, u)):
            edges.add(frozenset((p, q)))
    for F, sp in zip(Fs, parents):
        if not F:
            continue
        edges.add(frozenset((sp, F[0][0])))
        for a, b in zip(F, F[1:]):
            edges.add(frozenset((a[0], b[0])))
    return edges


def reachable(edges, start_set, target, banned):
    seen = set(start_set)
    frontier = list(start_set)
    adj = {}
    for e in edges:
        if e == banned:
            continue
        a, b = tuple(e)
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    while frontier:
        nxt = []
        for u in frontier:
            for v in adj.get(u, ()):
                if v not in seen:
                    seen.add(v)
                    nxt.append(v)
        frontier = nxt
    return target in seen


# ---------- KERNEL availability (D r08x section 9.4) ----------
class Lattice:
    """integer span of a finite list of 2-vectors; membership by a reduced basis."""
    def __init__(self, vecs):
        basis = []
        for v in vecs:
            if v != (0, 0):
                basis.append(tuple(v))
        self.basis = self._reduce(basis)

    @staticmethod
    def _reduce(vs):
        # Hermite-style: produce (a, b), (0, c) with a, c >= 0
        vs = [list(v) for v in vs]
        if not vs:
            return []
        # column 1
        while sum(1 for v in vs if v[0] != 0) > 1:
            vs.sort(key=lambda v: (v[0] == 0, abs(v[0])))
            piv = vs[0]
            for v in vs[1:]:
                if v[0] != 0:
                    q = v[0] // piv[0]
                    v[0] -= q * piv[0]
                    v[1] -= q * piv[1]
        first = [v for v in vs if v[0] != 0]
        rest = [v for v in vs if v[0] == 0 and v[1] != 0]
        import math
        c = 0
        for v in rest:
            c = math.gcd(c, abs(v[1]))
        out = []
        if first:
            a, b = first[0]
            if a < 0:
                a, b = -a, -b
            if c:
                b %= c
            out.append((a, b))
        if c:
            out.append((0, c))
        return out

    def contains(self, d):
        x, y = d
        if not self.basis:
            return (x, y) == (0, 0)
        if self.basis[0][0] == 0:        # only (0, c)
            return x == 0 and y % self.basis[0][1] == 0
        a, b = self.basis[0]
        if x % a:
            return False
        k = x // a
        y2 = y - k * b
        if len(self.basis) == 1:
            return y2 == 0
        return y2 % self.basis[1][1] == 0


def availability(base_words, periods):
    """Avail(x, tau) iff some base occurrence (z, tau) with x - z in the integer span of the periods."""
    lat = Lattice(periods)
    occ = {}
    for w in base_words:
        for p, t in w:
            occ.setdefault(t, set()).add(p)

    def avail(x, tau):
        return any(lat.contains(sub(x, z)) for z in occ.get(tau, ()))
    return avail, lat.basis


def exchange_search(sys_, alpha, P, t, g, eps, avail=None, cap=3000000):
    """SCFPE output (2) at index t over the support dom alpha u pos P[0..t]; alpha types forced, any inventory type at
    P-only positions (superset search) or only available (x, tau) (KERNEL mode, avail given)."""
    P = sys_.canonical_word(P)
    alpha = {tuple(p):sys_.aliases.get(tile,tile) for p,tile in alpha.items()}
    support = set(alpha) | {p for p, u in P[:t + 1]}
    target = P[t]
    Psuf = P[g['index']:t + 1]
    found = []
    nodes = [0]
    capped = [False]

    def allowed(q, u):
        if q in alpha:
            return alpha[q] == u
        return avail is None or avail(q, u)

    def earlier(R):
        gR = ell_glue(R, sys_.ell2)
        if gR is None or gR['y'] != g['y'] or gR['sign'] != g['sign']:
            return False
        Rsuf = R[gR['index']:]
        n = min(len(Rsuf), len(Psuf))
        u = next((v for v in range(n) if Rsuf[v] != Psuf[v]), None)
        if u is None or u >= len(Rsuf) - 1 or u >= len(Psuf) - 1:
            return False
        return right_priority(sys_, Psuf, Rsuf, eps) > 0

    def rec(path, used):
        nodes[0] += 1
        if nodes[0] > cap:
            capped[0] = True
            return
        if path[-1] == target:
            if earlier(path):
                found.append(list(path))
            return
        for q, u in sys_.successors(path[-1]):
            if q in sys_.seed or q in used or q not in support or not allowed(q, u) or q[1] == sys_.h:
                continue
            prev = path[-1][0]
            if prev[1] == q[1] and prev[0] + q[0] == sys_.ell2 and q[1] < g['y']:
                continue
            rec(path + [(q, u)], used | {q})
    for sp, (q, u) in sys_.seed_starts():
        if q in support and allowed(q, u) and q[1] != sys_.h:
            rec([(q, u)], {q})
    return found, nodes[0], capped[0]


def one_seam_diagnostic(sys_, cert, m_idx, P, estar):
    """D r08x sections 2-4 at a strict copied-interior contact (contact index m_idx on E_s, m_idx > k_s), leaf-specific
    source word B, cut b, reference cut k, displacement w; returns the forced witness or the escape word."""
    leaf = cert.get('leaf')
    d = cert['delta']
    if leaf == 'P4':
        B, b, k, w = cert['Q'], cert['i'], cert['j'], d
    elif leaf == 'P8a':
        B, b, k, w = cert['A_R'], cert['j'], cert['i'], (-d[0], -d[1])
    elif leaf == 'P9':
        B, b, k, w = cert['A_S'], cert['i'], cert['j'], d
    else:
        return {'applicable': False, 'reason': 'leaf %s' % leaf}
    if m_idx <= k:
        return {'applicable': False, 'reason': 'contact not strictly copied-interior (m <= k)'}
    u = b + m_idx - k
    if u > len(B) - 1:
        return {'applicable': False, 'reason': 'source index beyond B'}
    E = cert['E']
    seam_ok = (sub(E[m_idx][0], w), E[m_idx][1]) == B[u]
    U = [(sub(p, w), t) for p, t in P[estar + 1:]]
    out = {'applicable': True, 'leaf': leaf, 'w': w, 'u': u, 'seam_identity_E_m_eq_B_u_plus_w': seam_ok,
           'translated_endpoint': U[-1], 'translated_endpoint_in_zone': sys_.inbox(U[-1][0])}
    seedhits = [r for r, (p, t) in enumerate(U) if p in sys_.seed]
    if seedhits:
        r = max(seedhits)
        s = (U[r][0], sys_.seed[U[r][0]])
        out.update(case='seed', r=r, seed_tile=s, successor=U[r + 1] if r + 1 < len(U) else None,
                   bond_positive=(r + 1 < len(U)) and sys_.bonds(s, U[r + 1]))
        return out
    spos = {p: a for a, (p, t) in enumerate(B[:u + 1])}
    hits = sorted((spos[p], r) for r, (p, t) in enumerate(U) if p in spos)
    out['source_hits'] = hits[:20]
    out['copied_region_hits'] = [a for a, r in hits if a >= b]
    if not hits:
        out.update(case='none', escape_word_simple=True)
        return out
    a, r = hits[0]
    old, suc = B[a], (U[r + 1] if r + 1 < len(U) else None)
    out.update(case='prefix', a=a, r=r, old=old, tail_candidate=U[r], successor=suc, a_less_than_b=(a < b),
               bond_positive=(suc is not None) and sys_.bonds(old, suc))
    if suc is not None:
        dd = heading(old[0], suc[0])
        out.update(direction=dd, old_port=sys_.port(old[1], dd), successor_port=sys_.port(suc[1], OPP[dd]))
    return out


def analyse_residual(sys_, items, n, certs, Fs, alpha, parents, label='residual', base_words=None, periods=None):
    P = items[n][1]
    g = items[n][2]
    eps = g['sign']
    estar = max(e for e, (p, t) in enumerate(P) if p in alpha)
    tau = P[estar]
    out = {'kind': label, 'stage': n, 'e_star': estar, 'tau': tau, 'g_star': g, 'P_len': len(P)}
    edges = gamma_edges(sys_, Fs, parents)
    gedge = frozenset((P[g['index']][0], P[g['index'] + 1][0]))
    out['gamma_route_avoiding_g_star'] = reachable(edges, set(sys_.seed), tau[0], gedge)
    contacts = []
    for s in range(len(Fs)):
        F, cert = Fs[s], certs[s]
        if cert is None or not F:
            continue
        E, k, z = cert['E'], cert['k'], cert['z']
        for m, node in enumerate(F):
            if node != tau:
                continue
            ref = E[m + 1] if m + 1 < len(E) else z
            hin = heading(E[m - 1][0], E[m][0]) if m >= 1 else None
            if estar + 1 < len(P) and hin is not None:
                d_out = turn_rank(hin, heading(P[estar][0], P[estar + 1][0]), eps)
                d_ref = turn_rank(hin, heading(E[m][0], ref[0]), eps)
                direction = ('later' if d_out > d_ref else 'earlier' if d_out < d_ref else 'same') if d_out is not None and d_ref is not None else 'back/undefined'
            else:
                direction = 'undefined'
            ck = cert['cutoff_mid']
            tail_hides = ray_hit(ck[0], ck[1], P[estar:])
            cls = ('short-precutoff' if m <= k and len(F) - 1 < k else
                   'pre-cutoff' if m < k else 'at-cutoff' if m == k else 'post-cutoff')
            gE = ell_glue(E, sys_.ell2)
            c = {'s': s, 'm': m, 'k_s': k, 'f_s': len(F) - 1, 'E_len': len(E), 'complete': len(F) == len(E),
                 'class': cls, 'direction': direction,
                 'case3_relation': gE is not None and gE['y'] == g['y'] and gE['sign'] == g['sign'],
                 'tail_hides_cutoff_edges': tail_hides,
                 'protected_departure': cls == 'post-cutoff' and direction == 'later' and not tail_hides,
                 'leaf': cert.get('leaf')}
            if cls == 'post-cutoff' and cert.get('leaf') in ('P4', 'P8a', 'P9'):
                c['one_seam'] = one_seam_diagnostic(sys_, cert, m, P, estar)
            contacts.append(c)
    out['contacts'] = contacts
    out['SCFPE_1_protected_departures'] = [c for c in contacts if c['protected_departure']]
    avail = None
    if base_words is not None:
        avail, basis = availability(base_words, periods or [])
        out['kernel_lattice_basis'] = basis
    ex, exk = [], []
    tot, totk = 0, 0
    capped = False
    for t in range(estar, len(P) - 1):
        found, nodes, cp = exchange_search(sys_, alpha, P, t, g, eps)
        tot += nodes
        capped |= cp
        if found:
            ex.append({'t': t, 'R': found[:3], 'count': len(found)})
        if avail is not None:
            foundk, nodesk, cpk = exchange_search(sys_, alpha, P, t, g, eps, avail=avail)
            totk += nodesk
            capped |= cpk
            if foundk:
                exk.append({'t': t, 'R': foundk[:3], 'count': len(foundk)})
    out['SCFPE_2_exchanges_superset'] = ex
    out['SCFPE_2_search_nodes_superset'] = tot
    if avail is not None:
        out['SCFPE_2_exchanges_kernel'] = exk
        out['SCFPE_2_search_nodes_kernel'] = totk
    out['SCFPE_2_capped'] = capped
    out['SCFPE_3_escape_in_alpha'] = any(not sys_.inbox(p) for p in alpha)
    return out


def own_cut(sys_, cert, alpha_prev, P):
    if cert is None or 'E' not in cert:
        return None
    F, _ = replay(sys_, alpha_prev, cert['E'])
    b = len(F)
    rec = {'b': b, 'E_len': len(cert['E']), 'k': cert['k'], 'immediate_stop': b == cert['k'] + 1, 'complete': b == len(cert['E'])}
    if b < len(cert['E']):
        p, t = cert['E'][b]
        rec['stop_tile'] = (p, t)
        rec['alpha_tile'] = alpha_prev.get(p)
        Ppos = {q: u for q, u in P}
        rec['type_only_vs_P'] = p in Ppos and Ppos[p] == alpha_prev.get(p) and Ppos[p] != t
    return rec


def run_instance(sys_, m=1, label=None, skip=False, census_cap=2000000):
    t0 = time.time()
    rep = {'instance': label or sys_.name, 'note': sys_.note, 'types': len(sys_.types), 'h': sys_.h,
           'ell_x': sys_.ell2 / 2, 'm': m, 'schedule': 'NONPRINTED_SKIP' if skip else 'SOURCE_EVERY_E', 'seed': list(sys_.seed.items())}
    H, escapes, dead, prefixes, positions = sys_.census(cap=census_cap)
    admission = sys_.global_zone_admission(states_cap=min(census_cap,10000))
    rep['zone_admission'] = admission
    rep['census'] = {'prefixes': prefixes, 'H_count': len(H), 'escape_paths': len(escapes), 'dead_ends': len(dead),
                     'producible_positions': len(positions), 'globally_confined': {'YES':True,'NO':False,'UNKNOWN':None}[admission['status']],
                     'global_status': admission['status'], 'first_h_only': True}
    if escapes:
        rep['zone_escape_witnesses'] = [[(p, t) for p, t in r['path'][-3:]] for r in escapes][:5]
    rep['H'] = [[t for p, t in r['path']] for r in H]
    if not H:
        rep['outcome'] = 'H empty'
        rep['seconds'] = round(time.time() - t0, 3)
        return rep
    try:
        items = order_H(sys_, H)
    except (ValueError, AssertionError, KeyError, IndexError) as exc:
        rep.update(history=[], history_status='UNAVAILABLE', outcome='UNAVAILABLE: native order cannot be established', error=str(exc))
        return rep
    rep['order'] = [[t for p, t in P][:4] + ['..'] + [t for p, t in P][-2:] for n, P, g in items]
    parents = [H[n]['seed_parent'] for n, P, g in items]
    Hpaths = [r['path'] for r in H]
    certs, per_path = [], []
    for n, P, g in items:
        pairs, _ = rep_pairs(sys_, P, m)
        entry = {'path_len': len(P), 'ell_glue': g, 'REP_pairs_count': len(pairs), 'REP_pairs_first': pairs[:3]}
        cert = None
        if pairs:
            try:
                cert = lemma_510(sys_, Hpaths, P, pairs[0], g)
            except (ValueError, AssertionError, KeyError, IndexError) as exc:
                cert = {'leaf':'UNKNOWN','reason':'construction unavailable','error':str(exc)}
            entry['lemma_5_10'] = summarise(cert)
        else:
            entry['lemma_5_10'] = 'no REP call (no REP pair on this path)'
        certs.append(cert)
        per_path.append(entry)
    rep['paths'] = per_path
    esc = [n for n, c in enumerate(certs) if c is not None and c.get('leaf') == 'ESCAPE']
    norec = [n for n, c in enumerate(certs) if c is None or 'E' not in c]
    reasons = []
    if esc:
        reasons.append('Lemma 5.10 Conclusion 1 (escape) on path(s) %s' % esc)
    if admission['status'] != 'YES':
        reasons.append('global zone status '+admission['status']+'; first-h census is not a containment certificate')
    if norec:
        reasons.append('incomplete: path(s) %s have no REP pair (Lemma 5.8 fails for them)' % norec)
    rep['completeness'] = ' | '.join(reasons) if reasons else 'complete: confined, every H member has a REP call and a leaf'
    # history (over records that exist); local-residual mode when incomplete
    alpha = dict(sys_.seed)
    rep['history_status'] = 'COMPLETE'
    Fs, hist = [], []
    residual = None
    for n, (idx, P, g) in enumerate(items):
        alpha_prev = alpha
        if certs[n] is None or 'E' not in certs[n]:
            hist.append({'stage': n, 'no_record': True, 'status': 'UNAVAILABLE'})
            rep['history_status'] = 'UNAVAILABLE'
            Fs.append([])
            break
        if skip and conflicts(alpha, P):
            hist.append({'stage': n, 'skipped': True})
            Fs.append([])
            continue
        F, alpha = replay(sys_, alpha, certs[n]['E'])
        Fs.append(F)
        inv = all(conflicts(alpha, items[k][1]) for k in range(n))
        compat = not conflicts(alpha, P)
        hist.append({'stage': n, 'f_s': len(F) - 1, 'E_len': len(certs[n]['E']), 'complete': len(F) == len(certs[n]['E']),
                     'INV_predecessors_conflict': inv, 'P_n_compatible': compat, 'alpha_size': len(alpha),
                     'alpha_nowhere_h': all(p[1] != sys_.h for p in alpha), 'own_cut': own_cut(sys_, certs[n], alpha_prev, P)})
        if compat and residual is None:
            residual = analyse_residual(sys_, items, n, certs, Fs, alpha, parents, 'C-RES residual (own record replayed)',
                                        base_words=base_words_of(certs, items), periods=[c['delta'] for c in certs if c and 'delta' in c])
    rep['history'] = hist
    rep['residual'] = residual
    # local residual (brief Q59): first record's alpha against every other path compatible with it
    locals_ = []
    if residual is None and rep.get('history_status') != 'UNAVAILABLE':
        first = next((n for n, c in enumerate(certs) if c is not None and c.get('leaf') in ('P4', 'P8a', 'P9')), None)
        if first is not None:
            F0, a0 = replay(sys_, dict(sys_.seed), certs[first]['E'])
            Fs0 = [[] for _ in items]
            Fs0[first] = F0
            for n, (idx, P, g) in enumerate(items):
                if n != first and not conflicts(a0, P):
                    locals_.append(analyse_residual(sys_, items, n, certs, Fs0, a0, parents,
                                                    'LOCAL residual: alpha = asm(E_%d) only, P = path %d (no own record replayed)' % (first, n),
                                                    base_words=base_words_of(certs, items), periods=[c['delta'] for c in certs if c and 'delta' in c]))
    rep['local_residuals'] = locals_
    if rep.get('history_status') == 'UNAVAILABLE':
        rep['outcome'] = 'UNAVAILABLE: first native without a verified enclosing record halts the printed recurrence'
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
    rep['seconds'] = round(time.time() - t0, 3)
    return rep


def base_words_of(certs, items):
    words = [P for n, P, g in items]
    for c in certs:
        if not c:
            continue
        for key in ('Q', 'A_R', 'A_S', 'W', 'E'):
            if key in c:
                words.append(c[key])
    return words


def summarise(cert):
    if cert is None:
        return None
    keep = {}
    for k, v in cert.items():
        if k in ('E', 'D', 'W', 'A_R', 'A_S', 'Q', 'A'):
            keep[k + '_len'] = len(v)
            keep[k + '_tail'] = v[-3:]
        elif k in ('Rplus_records', 'Splus_records'):
            keep[k] = v
        elif k == 'P9_EC_violators':
            keep[k] = len(v)
        else:
            keep[k] = v
    return keep


class Enc(json.JSONEncoder):
    def default(self, o):
        if isinstance(o, (set, frozenset)):
            return sorted(o)
        return str(o)


def dump(obj, path):
    with open(path, 'w') as f:
        json.dump(obj, f, indent=1, cls=Enc, default=str)
