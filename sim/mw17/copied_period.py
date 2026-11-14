"""Copied-period current pair at an endpoint collar (449 S-P299 section 3; LOCAL-ONLY).

449 section 3 proposes a canonical current Lemma-5.8 pair formed by an edge r
inside the old pump period (i_O < r < j_O) and its first stored copy r+L,
L = j_O - i_O, with the retained old word A = F_O ending at that copy, so that
j_P = e-1 and k_P < e at every no-escape leaf; the old pair is to be hidden in
P by a current suffix crossing the old cutoff ray below J.

This module
  * compiles explicit words into a full NESW host table (compile_host: face
    union-find along every word and seed chain, the generalisation of
    no_return_zx.compile_model used by the 433 endpoint-collar fixtures);
  * builds the smallest 449-section-3 host (copied_period_host);
  * classifies every Lemma-5.8 pair of P against the endpoint objects
    (pair_location_census): shared run, straddling, copied period, aligned
    after J, beyond the endpoint; with the old pair's P-legality and the
    canonical first-(j,i) pair;
  * tests, by a lattice flood fill, whether any continuation of P from its
    endpoint can reach the old rays without crossing the selected-ell ray or
    the two copied-pair rays below their edges (ray_reachability).

The flood fill is a planar reachability bound inside a finite box: a walk is
allowed to revisit cells, so an empty answer bounds every simple path too.
Everything is a finite measurement on explicit words; complete H, the fixed
calls of every member, the frozen frame and confinement are not claimed.
"""
from . import engine as X
from . import endpoint_branch, observe

DIRS = 'NESW'
SCOPE = ('LOCAL-ONLY copied-period endpoint host (454, after 449 section 3); complete H, fixed calls, '
         'frozen frame and confinement are not claimed')


# ---------------------------------------------------------------- host compiler
def word(cells, names):
    """cells: positions; names: one type per cell, or a prefix string (prefix + two-digit index)."""
    if isinstance(names, str):
        names = ['%s%02d' % (names, n) for n in range(len(cells))]
    return [(tuple(p), t) for p, t in zip(cells, names)]


def expand(waypoints):
    """Axis-aligned polyline through the waypoints, every lattice cell listed once."""
    out = [tuple(waypoints[0])]
    for raw in waypoints[1:]:
        end = tuple(raw); start = out[-1]
        if start[0] != end[0] and start[1] != end[1]:
            raise ValueError('non-axis-aligned segment %s -> %s' % (start, end))
        dx = (end[0] > start[0]) - (end[0] < start[0]); dy = (end[1] > start[1]) - (end[1] < start[1])
        while out[-1] != end:
            x, y = out[-1]; out.append((x + dx, y + dy))
    return out


def seed_from(chains):
    """chains: [(cells, attach)], attach = position of an earlier seed tile (None for the root).
    Every seed tile gets its own type; chain and attach bonds get private glues."""
    seed, bonds = [], []
    for k, (cells, attach) in enumerate(chains):
        start = len(seed)
        seed += [(tuple(p), 'Sd%d_%02d' % (k, n)) for n, p in enumerate(cells)]
        bonds += [(start + n, start + n + 1) for n in range(len(cells) - 1)]
        if attach is not None:
            bonds.append((next(n for n, (p, t) in enumerate(seed) if p == tuple(attach)), start))
    if len({p for p, t in seed}) != len(seed):
        raise ValueError('seed repeats a position')
    return seed, bonds


def compile_host(ident, words, starts, seed, seed_bonds, frame, senders, *, rank_hi=(), rank_lo=(), design=None,
                 designate=True, scope=SCOPE, provenance=None):
    """Full NESW table of explicit words.

    words: {label: [(pos, type)]}; starts: {label: seed index the word attaches to};
    seed: [(pos, type)]; seed_bonds: [(a, b)] seed indices; frame: {'m','h','ell2','zone'};
    senders: {role: (label, pos_i, pos_j)} declares a Lemma-5.8 glue coincidence (the
    east faces of the two sender types are unified). Faces glued along any word or seed
    bond share one label class; every other used face is private. Ranks: first
    appearance; rank_hi types are moved to the top (earliest in a same-position tie),
    rank_lo to the bottom. designate=False leaves designated_pairs empty (canonical calls).
    """
    names = list(dict.fromkeys([t for p, t in seed] + [t for w in words.values() for p, t in w]))
    parent = {(t, d): (t, d) for t in names for d in range(4)}
    used = set()

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra
        used.update((a, b))

    def bond(a, b):
        d = DIRS.index(X.heading(a[0], b[0]))
        union((a[1], d), (b[1], (d + 2) % 4))
    for a, b in seed_bonds:
        bond(seed[a], seed[b])
    for label, w in words.items():
        if len({p for p, t in w}) != len(w):
            raise ValueError('word %s repeats a position' % label)
        path = [seed[starts[label]]] + w
        for a, b in zip(path, path[1:]):
            bond(a, b)
    pairs, named = {}, {}
    for role, (label, pi, pj) in senders.items():
        w = words[label]
        i = next(n for n, (p, t) in enumerate(w) if p == tuple(pi)); j = next(n for n, (p, t) in enumerate(w) if p == tuple(pj))
        union((w[i][1], 1), (w[j][1], 1))
        pairs[role] = {'i': i, 'j': j, 'delta': list(X.sub(w[j][0], w[i][0]))}
        named[find((w[i][1], 1))] = 'pair-' + role
    labels = {find(root): name for root, name in named.items()}
    rows = {t: [None] * 4 for t in names}
    for t in names:
        for d in range(4):
            if (t, d) in used:
                r = find((t, d))
                labels.setdefault(r, 'g%03d' % len(labels))
                rows[t][d] = labels[r]
    order = list(rank_lo) + [t for t in names if t not in rank_hi and t not in rank_lo] + list(rank_hi)
    rank = {t: n for n, t in enumerate(order)}
    tri = lambda A: [[p[0], p[1], t] for p, t in A]
    return {'schema_version': 'case3-ledger-host/1', 'id': ident, 'scope': scope,
            'provenance': provenance or {}, 'design': design or {}, 'table_NESW': rows, 'rank': rank, 'seed': tri(seed),
            'paths': {k: tri(v) for k, v in words.items()}, 'designated_pairs': pairs if designate else {},
            'K': len({tuple(r) for r in rows.values()}), **frame}


# ---------------------------------------------------------------- the 449 section-3 host
FRAME = {'m': 1, 'h': 5, 'ell2': -5, 'zone': {'kind': 'box', 'box': [-4, 11, -2, 5]}}
PROVENANCE = {'plan': '[historical locator omitted]', 'generator': 'sim/mw17/copied_period.py (copied_period_host)',
              'source': '449-pro-S299.md section 3; [historical locator omitted] section 5; [historical locator omitted] section 10'}


def copied_period_words():
    """O, P and the seed of the smallest copied-period endpoint layout (sign +, m = 1).

    Old pair: i edge Oi(0,0)->Oa(1,0) and cutoff J(4,0)->D(5,0), Delta_O = (4,0), L = 8.
    Period O[i+1..j]: Oa(1,0) Ob(1,1) Oc(1,2) | internal edge Oc(1,2)->Od(2,2) | Od Oe(2,1) Of(2,0) Og(3,0) J(4,0).
    The pump E_O copies Oa Ob Oc Od to (5,0) (5,1) (5,2) (6,2): the first stored copy of
    the internal edge is (5,2)->(6,2). Its next request Oe@(6,1) lies on a seed tile, so
    E_O = F_O = A ends at that copy (a = 15). O leaves D(5,0) south and climbs x=10.
    P = A followed by a suffix that crosses both copied-pair rays (x=1.5 and x=5.5) only
    above y=2: north to y=3, west, down into the pocket over J to (4,1),(3,1), back up,
    west above the internal edge and up x=0 to h. All glues not listed are private.
    """
    run = word(expand([(-3, 0), (-1, 0)]), ['T0', 'T1', 'T2'])
    period = word([(0, 0), (1, 0), (1, 1), (1, 2), (2, 2), (2, 1), (2, 0), (3, 0), (4, 0)],
                  ['Oi', 'Oa', 'Ob', 'Oc', 'Od', 'Oe', 'Of', 'Og', 'J'])
    O = run + period + [((5, 0), 'D')] + word(expand([(5, -1), (10, -1), (10, 5)])[0:], 'OT')
    copy = [((5, 0), 'Oa'), ((5, 1), 'Ob'), ((5, 2), 'Oc'), ((6, 2), 'Od')]
    suffix = word(expand([(6, 3), (4, 3), (4, 1), (3, 1), (3, 3), (0, 3), (0, 5)]), 'PT')
    P = run + period + copy + suffix
    seed, bonds = seed_from([([(-4, 0)], None),
                             (expand([(-4, 1), (-4, 6), (8, 6), (8, 1), (6, 1)]), (-4, 0))])   # z_O = (6,1)
    return O, P, seed, bonds


def copied_period_host(variant='canonical'):
    """The 454 copied-period host.

    variant 'canonical': no designated pairs (every call is the first-(j,i) pair over
    complete local H). variant 'designated-copied': old call designated at the old pair
    and current call designated at the copied-period pair (index 6, 14); this is the
    449 Claim 3.2 hypothesis taken as a call choice, not the canonical rule.
    """
    O, P, seed, bonds = copied_period_words()
    senders = {'old': ('O', (0, 0), (4, 0))}
    design = {'variant': 'copied-period pair at the endpoint (449 section 3)', 'old_pair_edges': [[[0, 0], [1, 0]], [[4, 0], [5, 0]]],
              'Delta_O': [4, 0], 'internal_edge': [[1, 2], [2, 2]], 'first_stored_copy': [[5, 2], [6, 2]],
              'old_pump_stop': [6, 1], 'P_suffix': 'above both copied-pair rays; pocket over J; up x=0',
              'hider': 'not placed: no continuation of P from its endpoint reaches the old cutoff ray (ray_reachability)'}
    if variant == 'canonical':
        return compile_host('454-CP1', {'O': O, 'P': P}, {'O': 0, 'P': 0}, seed, bonds, FRAME, senders,
                            design=dict(design, calls='canonical first-(j,i)'), designate=False, provenance=PROVENANCE)
    if variant == 'designated-copied':
        model = compile_host('454-CP1d', {'O': O, 'P': P}, {'O': 0, 'P': 0}, seed, bonds, FRAME, senders,
                             design=dict(design, calls='designated: old pair (3,11); current copied pair (6,14), not first-(j,i)'),
                             provenance=PROVENANCE)
        model['designated_pairs']['current'] = {'i': 6, 'j': 14, 'delta': [4, 0]}
        return model
    raise ValueError('unknown variant ' + str(variant))


# ---------------------------------------------------------------- pair location census
def _ray(path, t):
    """(column*2, y) of the south ray of horizontal edge t of path."""
    return (path[t][0][0] + path[t + 1][0][0], path[t][0][1])


def pair_location_census(S, P, O, A, old_cert):
    """Every Lemma-5.8 pair of P located against the endpoint objects of (P, O, A=F_O).

    Indices in P: p (selected ell edge), iP = p+(i_O-f), JP = p+(j_O-f) (old cutoff
    edge J -> copied receiver), e = u (aligned endpoint, P[p..e] = A[f..a]). A pair
    (s, t) is RUN if t <= JP, STRADDLE if s < JP < t and t+1 <= e, COPIED_PERIOD when in
    addition t = s+L and iP < s (s is an edge of the old period, t its first copy),
    ALIGNED_AFTER_J if JP < s and t+1 <= e, BEYOND_ENDPOINT if t+1 > e. Reported per
    pair: k at P4/P9 (t) and P8a (s) against e; the old pair's P-legality; the
    canonical first-(j,i) pair.
    """
    P, O, A = observe._word(P), observe._word(O), observe._word(A)
    obj = endpoint_branch.endpoint_objects(S, P, O, A, old_cert)
    if obj['status'] != 'ENDPOINT':
        return {'status': obj['status'], 'objects': obj}
    p, f, e = obj['p'], obj['f'], obj['u']
    iO, jO = old_cert['i'], old_cert['j']
    L = jO - iO
    iP, JP = p + (iO - f), p + (jO - f)
    catalog, g = X.rep_pairs(S, P, S.m)
    rows = []
    for q in sorted(catalog, key=lambda q: (q['j'], q['i'])):
        s, t = q['i'], q['j']
        if t <= JP:
            cls = 'RUN'
        elif t + 1 > e:
            cls = 'BEYOND_ENDPOINT'
        elif s < JP:
            cls = 'COPIED_PERIOD' if (t == s + L and iP < s) else 'STRADDLE'
        else:
            cls = 'ALIGNED_AFTER_J'
        rows.append({'pair': [s, t], 'class': cls, 'delta': list(q['delta']), 'label': q['label'],
                     'k_P4_P9': t, 'k_P8a': s, 'k_P4_P9_lt_e': t < e, 'k_P8a_lt_e': s < e,
                     'is_old_pair': (s, t) == (iP, JP)})
    first = rows[0] if rows else None
    old_fields = observe.pair_fields(S, P, iP, JP)
    return {'status': 'MEASURED', 'p': p, 'f': f, 'e': e, 'a': obj['a'], 'iP': iP, 'JP': JP, 'L': L,
            'old_pair_P_legal': old_fields['first_failed'] is None, 'old_pair_first_failed_field_in_P': old_fields['first_failed'],
            'old_rays_in_P': {'i': X.visible(P, iP), 'J': X.visible(P, JP)},
            'pairs': rows, 'canonical': first,
            'copied_period_pairs': [r for r in rows if r['class'] == 'COPIED_PERIOD'],
            'copied_period_canonical': bool(first and first['class'] == 'COPIED_PERIOD')}


# ---------------------------------------------------------------- planar reachability
def _crosses(a, b, ray):
    """True if the lattice step a->b is a horizontal edge whose midpoint lies on the open south ray (col2, y)."""
    col2, y = ray
    return a[1] == b[1] and a[0] + b[0] == col2 and a[1] < y


def ray_reachability(S, P, start, forbidden, targets, box, *, avoid_seed=True):
    """Lattice flood fill from P[start] avoiding P[0..start-1] (and the seed when avoid_seed).

    A step may not cross a forbidden ray (col2, y) below y (the selected-ell ray and the
    two copied-pair rays). Returns, for each named target ray, whether some reachable
    step crosses it, with the number of reachable cells. box = (x0, x1, y0, y1).
    Walks may revisit cells, so a False answer bounds every simple continuation in the box.
    avoid_seed=False drops the seed obstacle: the path-scope question of 449 section 3.
    """
    P = observe._word(P)
    blocked = {tuple(q) for q, t in P[:start]} | (set(S.seed) if avoid_seed else set())
    x0, x1, y0, y1 = box
    src = tuple(P[start][0])
    seen, stack, hits = {src}, [src], {name: [] for name in targets}
    while stack:
        a = stack.pop()
        for dx, dy in ((0, 1), (1, 0), (0, -1), (-1, 0)):
            b = (a[0] + dx, a[1] + dy)
            if not (x0 <= b[0] <= x1 and y0 <= b[1] <= y1) or b in blocked:
                continue
            if any(_crosses(a, b, r) for r in forbidden.values()):
                continue
            for name, r in targets.items():
                if _crosses(a, b, r) and len(hits[name]) < 4:
                    hits[name].append([list(a), list(b)])
            if b not in seen:
                seen.add(b); stack.append(b)
    return {'start': list(src), 'box': list(box), 'avoid_seed': avoid_seed, 'reachable_cells': len(seen),
            'forbidden': {k: list(v) for k, v in forbidden.items()}, 'targets': {k: list(v) for k, v in targets.items()},
            'reaches': {name: bool(h) for name, h in hits.items()}, 'witness_steps': hits}


def copied_pair_hider_audit(S, P, census, box):
    """ray_reachability for the census's copied-period pairs: can any continuation of P from
    the endpoint e hide the old i or J ray while keeping the ell ray and both copied rays clear?"""
    P = observe._word(P)
    g = X.ell_glue(P, S.ell2)
    out = []
    for row in census.get('copied_period_pairs', []):
        s, t = row['pair']
        forbidden = {'ell': (S.ell2, g['y']), 'copied_i': _ray(P, s), 'copied_j': _ray(P, t)}
        targets = {'old_i': _ray(P, census['iP']), 'old_J': _ray(P, census['JP'])}
        out.append({'pair': [s, t], 'host_scope': ray_reachability(S, P, census['e'], forbidden, targets, box),
                    'path_scope': ray_reachability(S, P, census['e'], forbidden, targets, box, avoid_seed=False)})
    return out


def fixture_text(model):
    """Canonical fixture bytes (sorted keys, one line), as the 433 endpoint-collar fixtures."""
    import json
    return json.dumps(model, sort_keys=True) + '\n'


def write_fixtures(outdir):
    """Write 454-CP1.json and 454-CP1d.json into outdir; refuses to overwrite."""
    from pathlib import Path
    out = Path(outdir); out.mkdir(parents=True, exist_ok=True)
    written = []
    for variant in ('canonical', 'designated-copied'):
        model = copied_period_host(variant)
        target = out / (model['id'] + '.json')
        with open(target, 'x') as fh:
            fh.write(fixture_text(model))
        written.append(str(target))
    return written


def audit_host(model, *, box=None):
    """Pair-location census and copied-pair hider reachability of one host (flat model).

    The old call is the first-(j,i) call of O over the listed words (designated when the
    model names one); A = F_O is O's retained word at P's SKIP stage (c3_ledger.build_stage).
    The control drops the copied j ray from the forbidden set: J must then be reachable,
    which checks that the flood fill can see a hider at all.
    """
    from . import c3_ledger, history, hosts, shift4_zs
    S = shift4_zs.system(model)
    words = {k: hosts._word(v) for k, v in model["paths"].items()}
    O, P = words['O'], words['P']
    catalog = X.rep_pairs(S, O, S.m)[0]
    pair = c3_ledger._pair(catalog, (model.get('designated_pairs') or {}).get('old')) or \
        (sorted(catalog, key=lambda q: (q['j'], q['i']))[0] if catalog else None)
    if pair is None:
        return {'id': model['id'], 'status': 'O_HAS_NO_PAIR'}
    oc, _ = history.lemma_510_bounded(S, list(words.values()), O, pair)
    order = [list(words)[n] for n, A, g in X.order_H(S, [{'path': A} for A in words.values()])]
    alpha, installed, rows = c3_ledger.build_stage(S, order, words, {'O': oc} if oc.get('leaf') in c3_ledger.RECORD_LEAVES else {})
    A = installed.get('O')
    if A is None:
        return {'id': model['id'], 'status': 'NO_F_O', 'history': rows}
    census = pair_location_census(S, P, O, A, oc)
    if census['status'] != 'MEASURED':
        return {'id': model['id'], 'status': census['status']}
    xs = [q[0] for q, t in P] + [q[0] for q, t in O]; ys = [q[1] for q, t in P] + [q[1] for q, t in O]
    box = box or (min(xs) - 8, max(xs) + 8, min(ys) - 6, max(ys) + 6)
    hider = copied_pair_hider_audit(S, P, census, box)
    for row in hider:
        s, t = row['pair']
        g = X.ell_glue(P, S.ell2)
        row['control_without_copied_j_ray'] = ray_reachability(
            S, P, census['e'], {'ell': (S.ell2, g['y']), 'copied_i': _ray(P, s)},
            {'old_J': _ray(P, census['JP'])}, box, avoid_seed=False)['reaches']
    return {'id': model['id'], 'status': 'MEASURED', 'scope': 'LOCAL-ONLY', 'old_call': {k: oc.get(k) for k in ('leaf', 'i', 'j', 'k')},
            'old_record_complete': len(A) == len(oc['E']), 'census': census, 'hider_audit': hider}
