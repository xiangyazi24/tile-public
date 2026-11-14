"""Case 3 residual R / 457 row C: the current original leaves the old enclosure through the uninstalled gap.

Residual (458 section 3, 457 Claim 457.7). P and the old retained word A=F_O share
the selected ell edge and sign, O prec P; SIDE_FP is false (at the first geometric
A/P fork A takes P's sign-priority side, while P still follows O); F_O is a proper
prefix of the fixed E_O, truncated at B by an earlier installed history F_W
(W prec O); P's global-last meeting with the complete E_O is at an uninstalled
position E_O[t], t >= u_O, with a different full type (row C), and P reaches h.

This module builds explicit tile systems for that configuration (gap_exit_host and
its variants), measures the row-A/B/C classification of 457 on the actual stage
(row_fields), the 457.9 typed-contact field and the 457.10 backward translate,
and the frame facts the local hosts do not pay (frame_fields). Stage, calls and
chronology come from the integrated machinery (c3_ledger, actual_history).

Everything is LOCAL-ONLY: a finite box, a two- or three-word design and the
complete local catalog that actual_history computes; not the frozen frame.
"""
from . import engine as X
from . import observe
from .copied_period import compile_host, expand, seed_from, word

SCOPE = ('LOCAL-ONLY gap-exit host (459, residual R / 457 row C); complete local catalog only; '
         'frozen frame, actual scale and confinement are not claimed')
PROVENANCE = {'plan': '[historical locator omitted]', 'generator': 'sim/mw17/gap_exit.py (gap_exit_host)',
              'source': '[historical locator omitted] sections 2-3; [historical locator omitted] sections 3-5; '
                        'CASE3-PAPER-PROOF.md sections 2.4-2.6; [historical locator omitted] section 3'}


def base_layout():
    """Coordinates of host 459-G1 (sign +, m=1, h=8, ell2=-5: the column x=-2.5).

    O: run T0(-3,0)->T1(-2,0) (selected edge), a hook that re-crosses ell westward at y=3 and
    eastward at y=7 (so the ell column between y=3 and y=7 is on O's priority side), the
    column x=2 down to the collar Oi(2,1) Oa(3,1) Ob(4,1) J(5,1) (old pair Oi->Oa, J->D,
    Delta_O=(3,0)), the native receiver D(6,1), then a loop north to y=4, east to x=12, down
    x=12 through the pump row at g=(12,1), east on y=-2 and up x=16 to h.
    E_O: the P4 pump Oa Ob J ... along y=1 from (6,1) to (18,1); its request at (19,1) is a seed tile
    (a routed seed chain below h, east of W's climb).
    W: starts in the hook pocket at (-4,5), crosses ell east at y=5 (W prec O by height), descends the
    channel x=0, runs east on y=-2, its pair (5,-2)->(6,-2) and B(8,1)->(9,1), Delta_W=(3,3); its
    pump's next request (9,0) is a seed tile, so F_W = E_W holds B=(8,1) with a W tile.
    P: O's geometry with the copied receiver Oa at (6,1) (fork: A east to (7,1), P north) and its own
    suffix tiles; it crosses the pump row at the uninstalled g=(12,1) with its own tile (row C).
    """
    run = [((-3, 0), 'T0'), ((-2, 0), 'T1')]
    hook = word(expand([(-2, 1), (-2, 3), (-6, 3), (-6, 7), (2, 7), (2, 2)]), 'H')
    collar = [((2, 1), 'Oi'), ((3, 1), 'Oa'), ((4, 1), 'Ob'), ((5, 1), 'J')]
    loop = expand([(6, 2), (6, 4), (12, 4), (12, -2), (16, -2), (16, 8)])
    O = run + hook + collar + [((6, 1), 'D')] + word(loop, 'OT')
    P = run + hook + collar + [((6, 1), 'Oa')] + word(loop, 'PT')
    W = word(expand([(-4, 5), (-2, 5), (0, 5), (0, -2), (6, -2), (6, -3), (8, -3), (8, 1), (9, 1)]), 'W')
    W += word(expand([(10, 1), (10, -4), (18, -4), (18, 8)]), 'WS')
    base = POCKET + [(expand([(-4, -2), (-4, -6), (9, -6), (9, 0)]), (-4, -1))]  # ends at W's pump stop (9,0)
    starts, seed, bonds = routed_seed({'W': W, 'O': O, 'P': P}, base, [(19, 1)], FRAME, SENDERS1)  # O's pump stop
    return {'W': W, 'O': O, 'P': P}, starts, seed, bonds


SENDERS1 = {'old': ('O', (2, 1), (5, 1)), 'hist': ('W', (5, -2), (8, 1))}
SENDERS2 = {'old': ('O', (2, 1), (5, 1)), 'hist': ('W', (5, 0), (8, 1)), 'current': ('P', (8, -5), (11, -5))}
FRAME ={'m': 1, 'h': 8, 'ell2': -5, 'zone': {'kind': 'box', 'box': [-7, 19, -6, 8]}}
FRAME2 = {'m': 1, 'h': 8, 'ell2': -5, 'zone': {'kind': 'box', 'box': [-7, 20, -9, 8]}}


def hider_layout():
    """Coordinates of host 459-G2: G1 with an old-cutoff hider on P's suffix and a current pair after the fork.

    P leaves the gap g=(12,1) south to y=-4, runs west on y=-4 to x=5 (crossing the old cutoff ray
    x=5.5 below J, so O's pair is not P-legal), returns east on y=-5 and climbs x=16. P's own pair is
    (8,-5)->(9,-5), (11,-5)->(12,-5) (Delta_P=(3,0)); its pump requests (20,-5), a seed tile east of
    W's climb (the stored row meets W's installed column x=19 first). O's pump stops at the seed (20,1).
    W reaches B=(8,1) from below inside the pocket left by P's excursion: channel x=0 to (0,0), east on
    y=0, pair (5,0)->(6,0) and B(8,1)->(9,1) (Delta_W=(3,1)) through (6,-1),(7,-1),(8,-1),(8,0); its
    pump's second request (9,0) is a seed tile reached along y=-2. W's uninstalled suffix crosses
    P's excursion rows at x=10 and climbs x=19.
    """
    run = [((-3, 0), 'T0'), ((-2, 0), 'T1')]
    hook = word(expand([(-2, 1), (-2, 3), (-6, 3), (-6, 7), (2, 7), (2, 2)]), 'H')
    collar = [((2, 1), 'Oi'), ((3, 1), 'Oa'), ((4, 1), 'Ob'), ((5, 1), 'J')]
    O = run + hook + collar + [((6, 1), 'D')] + word(expand([(6, 2), (6, 4), (12, 4), (12, -2), (16, -2), (16, 8)]), 'OT')
    P = run + hook + collar + [((6, 1), 'Oa')] + word(expand([(6, 2), (6, 4), (12, 4), (12, -4), (5, -4), (5, -5),
                                                              (16, -5), (16, 8)]), 'PT')
    W = word(expand([(-4, 5), (-2, 5), (0, 5), (0, 0), (6, 0), (6, -1), (8, -1), (8, 1), (9, 1)]), 'W')
    W += word(expand([(10, 1), (10, -8), (19, -8), (19, 8)]), 'WS')
    base = POCKET + [(expand([(-1, -2), (9, -2), (9, 0)]), (-1, -1))]             # W's pump stop (9,0)
    starts, seed, bonds = routed_seed({'W': W, 'O': O, 'P': P}, base, [(20, 1), (20, -5)], FRAME2, SENDERS2)
    return {'W': W, 'O': O, 'P': P}, starts, seed, bonds                          # O's and P's pump stops


FRAME3 = {'m': 1, 'h': 14, 'ell2': -5, 'zone': {'kind': 'box', 'box': [-9, 30, -12, 14]}}
DO3 = expand([(3, 0), (3, -4), (14, -4), (14, 5), (3, 5)])      # D_O[1..]: the old enclosure, counterclockwise
STOPS3 = [(29, 1), (29, -7), (13, -9), (27, -10)]               # Q_O, E_W, W-shortcut blocker, E_P


def p8a_words():
    """Words of host 459-G3 (old leaf P8a, k_O = i_O; current leaf P4; residual R / 457 row C).

    Common prefix: G1's run and hook, Oi(2,1) Oa(3,1). O continues Ob(4,1) J(5,1) (old pair Oi->Oa,
    J->D, Delta_O=(3,0)) and D(6,1); its tail runs south to the installed (6,-4) (O conflicts F_O,
    so O is blocked after its stage), back north on x=7, west on y=6 to (5,6) (the -Delta_O
    shortcut through D at (3,1) then collides with the hook at (2,6)) and up x=5 to h.
    Q_O = O[0..j] + the pump along y=1 to the seed tile (29,1). The R member AR = Q_O[0..j+1] + R,
    R leaving (6,1) south (right of Q_O): R = DO3 + Delta_O, then (5,5) and up... the backward word
    O[0..i] + (R - Delta_O) is D_O = Oa(3,1) + DO3; its next request (2,5) is the hook. E_O = O[0..i]
    + D_O (P8a). z = (10,-4) carries W's tile, so F_O ends at (9,-4).
    W: G1's pocket word (selected edge y=5), down x=0, east on y=-6, up to z, then (11,-4), down x=11
    to y=-7, its pair (12,-7)->(13,-7), (15,-7)->(16,-7) and its pump along y=-7 to the seed (29,-7).
    P: common prefix, then F_O through (3,0..-4) to (4,-4) (fork: F_O east, P north = left); pair
    (4,-2)->(5,-2), (7,-3)->(8,-3), Delta_P=(3,-1); E_P is truncated at c=(9,-4) on F_O, its stored
    tail crosses P at (13,-5) and on y=-6 and stops at the seed (27,-10). P leaves the old enclosure
    at the uninstalled (13,-4) with its own tile (row C), runs east on y=-6 and climbs x=20.
    """
    run = [((-3, 0), 'T0'), ((-2, 0), 'T1')]
    hook = word(expand([(-2, 1), (-2, 3), (-6, 3), (-6, 7), (2, 7), (2, 2)]), 'H')
    pre = run + hook + [((2, 1), 'Oi'), ((3, 1), 'Oa')]
    O = pre + [((4, 1), 'Ob'), ((5, 1), 'J'), ((6, 1), 'D')] + word(
        expand([(6, 0), (6, -4), (7, -4), (7, 6), (5, 6), (5, 14)]), 'OT')
    R = word([(x + 3, y) for x, y in DO3], 'R')
    AR = pre + [((4, 1), 'Ob'), ((5, 1), 'J'), ((6, 1), 'Oa')] + R + word(expand([(5, 5), (4, 5), (4, 14)]), 'AE')
    DOw = [(p, t) for p, (q, t) in zip(DO3, R)]                     # D_O[1..] with R's tiles
    fork = DO3.index((4, -4))
    Ptail = expand([(4, -3), (4, -2), (6, -2), (6, -3), (8, -3), (8, -2), (13, -2), (13, -6), (20, -6), (20, 14)])
    names = ['P%02d' % n for n in range(len(Ptail))]
    names[Ptail.index((8, -3))] = names[Ptail.index((5, -2))]        # P[j+1] carries P[i+1]'s tile
    P = pre + DOw[:fork + 1] + word(Ptail, names)
    W = word(expand([(-4, 5), (-2, 5), (0, 5), (0, -6), (10, -6), (10, -4), (11, -4), (11, -7), (16, -7),
                     (16, -9), (28, -9), (28, 14)]), 'W')
    return {'W': W, 'O': O, 'AR': AR, 'P': P}


POCKET = [([(-4, 0)], None), (expand([(-4, -1), (-1, -1), (-1, 4), (-4, 4)]), (-4, 0))]


def routed_seed(words, base, stops, frame, senders):
    """A connected seed: the base chains (root and pocket chain; the pocket chain crosses the
    selected-ell ray below y=0) plus breadth-first chains from the existing seed to every stop tile,
    below h, avoiding every listed word and every listed stored track (stop tiles may be passed)."""
    def starts_of(seed):
        return {k: (next(n for n, (p, t) in enumerate(seed) if p == (-4, 4)) if k == 'W' else 0) for k in words}
    seed0, bonds0 = seed_from(base + [([s_], None) for s_ in stops])
    provisional = compile_host('provisional', words, starts_of(seed0), seed0, bonds0, frame, senders or {}, designate=False)
    chains = list(base)
    have = {q for cells, a in base for q in cells}
    for target in stops:
        if target in have:
            continue
        tree = None
        for r in [q for cells, a in base for q in cells]:
            t2 = seed_reach(provisional, r, allow=stops)
            if target in t2:
                tree = t2; break
        if tree is None:
            raise ValueError('stop %s is not reachable by a seed chain' % (target,))
        path = [target]
        while tree[path[-1]] is not None and path[-1] not in have:
            path.append(tree[path[-1]])
        cells = [q for q in reversed(path) if q not in have]
        chains.append((cells, path[-1] if path[-1] in have else None)); have.update(cells)
    seed, bonds = seed_from(chains)
    return starts_of(seed), seed, bonds


def p8a_layout(stops=STOPS3, words_fn=None, senders=None):
    """Words of a P8a host plus its routed connected seed."""
    words = (words_fn or p8a_words)()
    starts, seed, bonds = routed_seed(words, POCKET, stops, FRAME3, senders)
    return words, starts, seed, bonds


STOPS4 = [(26, 1), (27, 0), (27, -3)]                            # Q_O, E_P, E_W


def p8a_words_g4():
    """Words of host 459-G4: G3 with z moved to the old enclosure's east column, above the old pump row.

    D_O as in G3. z = (14,2): F_O now holds the whole south row and (14,-3..1), so the pumped old
    words O^(n) (O with n extra periods) all meet F_O: n=1 at (9,-4), n=2 at (12,-4), n>=3 on the
    pump row at (14,1). W: pocket word, down x=0, east on y=-6, up x=16 to (16,2), west to z, then
    (14,3) and east on y=3, down x=19, east on y=-3 (pair (20,-3)->(21,-3), (23,-3)->(24,-3); pump
    stop (27,-3)), up x=25. P: F_O through (4,-4), north on x=4, pair (4,0)->(5,0), (7,0)->(8,0)
    (Delta_P=(3,0)); E_P runs on y=0 and is truncated at c=(14,0) on F_O; its stored tail crosses P
    at (20,0),(21,0) and stops at the seed (27,0). P leaves the old enclosure at the uninstalled
    (14,4) with its own tile (row C), east on y=4, down x=20 to y=-1, up x=21.
    """
    words = p8a_words()
    pre = words['P'][:28]
    DOw = words['P'][28:34]
    Ptail = expand([(4, -3), (4, 0), (8, 0), (8, 4), (20, 4), (20, -1), (21, -1), (21, 14)])
    names = ['P%02d' % n for n in range(len(Ptail))]
    names[Ptail.index((8, 0))] = names[Ptail.index((5, 0))]          # P[j+1] carries P[i+1]'s tile
    words['P'] = pre + DOw + word(Ptail, names)
    W = expand([(-4, 5), (-2, 5), (0, 5), (0, -6), (16, -6), (16, 2), (14, 2), (14, 3), (19, 3), (19, -3),
                (25, -3), (25, 14)])
    wn = ['W%02d' % n for n in range(len(W))]
    wn[W.index((24, -3))] = 'WJ1'                                  # W[j+1]: lowest rank, so W's own shortcut is later
    words['W'] = word(W, wn)
    return words


def p8a_words_g5():
    """Words of host 459-G5: G4 plus a later typed contact of P with the truncating owner F_W.

    P's exit row y=4 dips through W's installed tiles (16,3),(17,3) with W's types (P enters W44
    from the north and leaves W45 to the north), then continues as in G4.
    """
    words = p8a_words_g4()
    W = dict(words['W'])
    P = words['P']
    n = next(k for k, (q, t) in enumerate(P) if q == (16, 4))
    tail = [((16, 3), W[(16, 3)]), ((17, 3), W[(17, 3)])]
    rest = expand([(17, 4), (20, 4), (20, -1), (21, -1), (21, 14)])
    names = ['P5%02d' % k for k in range(len(rest))]
    words['P'] = P[:n + 1] + tail + word(rest, names)
    return words


def gap_exit_host(variant='G1'):
    """The 459 hosts. All calls are canonical first-(j,i) (no designated pairs)."""
    words, starts, seed, bonds = base_layout()
    senders = {'old': ('O', (2, 1), (5, 1)), 'hist': ('W', (5, -2), (8, 1))}
    design = {'residual': 'R (458 section 3) / 457 row C', 'B': [8, 1], 'gap_exit': [12, 1], 'fork': [6, 1],
              'old_leaf_intended': 'P4', 'W_order': 'higher selected edge (y=5) inside the hook pocket',
              'seed_note': 'the seed crosses the selected-ell ray below y=0 to reach the pocket (frame field)'}
    if variant == 'G1':
        return compile_host('459-G1', words, starts, seed, bonds, FRAME, senders, rank_hi=['D'], design=design,
                            designate=False, scope=SCOPE, provenance=PROVENANCE)
    if variant == 'G2':
        words, starts, seed, bonds = hider_layout()
        P = words['P']
        idx = lambda pos: next(n for n, (q, t) in enumerate(P) if q == pos)
        senders = SENDERS2
        return compile_host('459-G2', words, starts, seed, bonds, FRAME2, senders, rank_hi=['D'],
                            design=dict(design, hider=[[6, -4], [5, -4]], current_pair=[idx((8, -5)), idx((11, -5))]),
                            designate=False, scope=SCOPE, provenance=PROVENANCE)
    if variant == 'G3':
        senders = {'old': ('O', (2, 1), (5, 1)), 'hist': ('W', (12, -7), (15, -7)), 'current': ('P', (4, -2), (7, -3))}
        words, starts, seed, bonds = p8a_layout(STOPS3, p8a_words, senders)
        return compile_host('459-G3', words, starts, seed, bonds, FRAME3, senders, rank_hi=['D'],
                            design=dict(design, old_leaf_intended='P8a', B=[10, -4], gap_exit=[13, -4], fork=[4, -4], c=[9, -4],
                                        seed_note='the pocket chain crosses the selected-ell ray below y=0; stop chains are breadth-first routes from the seed'),
                            designate=False, scope=SCOPE, provenance=PROVENANCE)
    if variant == 'G4':
        senders = {'old': ('O', (2, 1), (5, 1)), 'hist': ('W', (20, -3), (23, -3)), 'current': ('P', (4, 0), (7, 0))}
        words, starts, seed, bonds = p8a_layout(STOPS4, p8a_words_g4, senders)
        return compile_host('459-G4', words, starts, seed, bonds, FRAME3, senders, rank_hi=['D'], rank_lo=['WJ1'],
                            design=dict(design, old_leaf_intended='P8a', B=[14, 2], gap_exit=[14, 4], fork=[4, -4], c=[14, 0],
                                        seed_note='the pocket chain crosses the selected-ell ray below y=0; stop chains are breadth-first routes from the seed'),
                            designate=False, scope=SCOPE, provenance=PROVENANCE)
    if variant == 'G5':
        senders = {'old': ('O', (2, 1), (5, 1)), 'hist': ('W', (20, -3), (23, -3)), 'current': ('P', (4, 0), (7, 0))}
        words, starts, seed, bonds = p8a_layout(STOPS4, p8a_words_g5, senders)
        return compile_host('459-G5', words, starts, seed, bonds, FRAME3, senders, rank_hi=['D'], rank_lo=['WJ1'],
                            design=dict(design, old_leaf_intended='P8a', B=[14, 2], gap_exit=[14, 4], fork=[4, -4], c=[14, 0],
                                        later_typed_contact='P passes F_W at (16,3),(17,3) with W tiles',
                                        seed_note='as G4'),
                            designate=False, scope=SCOPE, provenance=PROVENANCE)
    raise ValueError('unknown variant ' + str(variant))


VARIANTS = ('G1', 'G2', 'G3', 'G4', 'G5')


def write_fixtures(outdir, variants=VARIANTS):
    """Write <id>.json for each variant into outdir (refuses to overwrite)."""
    from pathlib import Path
    from .copied_period import fixture_text
    out = Path(outdir); out.mkdir(parents=True, exist_ok=True); written = []
    for v in variants:
        model = gap_exit_host(v); target = out / (model['id'] + '.json')
        with open(target, 'x') as fh:
            fh.write(fixture_text(model))
        written.append(str(target))
    return written


def render(model, marks=None, box=None):
    """ASCII map of a host (rows top to bottom): seed '#', named words by their first letter
    (W/O/P/A for AR; '*' where several words share a cell), extra marks {char: [pos]} drawn last."""
    cells = {}
    for p in model['seed']:
        cells[(p[0], p[1])] = '#'
    letter = {'W': 'w', 'O': 'o', 'P': 'p', 'AR': 'a'}
    for k, w in model['paths'].items():
        for x, y, t in w:
            c = letter.get(k, k[0].lower())
            cells[(x, y)] = c if cells.get((x, y)) in (None, c) else '*'
    for ch, ps in (marks or {}).items():
        for p in ps:
            cells[tuple(p)] = ch
    xs = [p[0] for p in cells]; ys = [p[1] for p in cells]
    x0, x1, y0, y1 = box or (min(xs), max(xs), min(ys), max(ys))
    lines = []
    for y in range(y1, y0 - 1, -1):
        lines.append('%4d ' % y + ''.join(cells.get((x, y), '|' if 2 * x + 1 == model['ell2'] + 1 and False else '.') for x in range(x0, x1 + 1)))
    lines.append('     ' + ''.join(str(abs(x) % 10) for x in range(x0, x1 + 1)))
    return '\n'.join(lines)


def probe(model):
    """Listed-word calls (first (j,i) pair, H = listed words), history replay in order_H, and the
    current call's replay: a fast design check before the extended ledger."""
    from .shift4_zs import system
    from .c3_ledger import _replay
    S = system(model)
    W = {k: [((x, y), t) for x, y, t in v] for k, v in model['paths'].items()}
    H = list(W.values())
    out = {'order': [list(W)[n] for n, A, g in X.order_H(S, [{'path': A} for A in H])], 'calls': {}}
    for k, A in W.items():
        ps, g = X.rep_pairs(S, A, model['m'])
        ps = sorted(ps, key=lambda q: (q['j'], q['i']))
        if not ps:
            out['calls'][k] = {'pairs': 0}
            continue
        c = X.lemma_510(S, H, A, ps[0], g)
        out['calls'][k] = {'pair': (ps[0]['i'], ps[0]['j'], A[ps[0]['i']][0], A[ps[0]['j']][0]), 'leaf': c.get('leaf'),
                           'reason': c.get('reason'), 'k': c.get('k'), 'z': c.get('z'), 'E_len': len(c.get('E', [])),
                           'good': {f: c.get(f) for f in ('cutoff_visible_in_E', 'E_nowhere_h', 'E_same_ell_glue',
                                                          'E_conflicts_A', 'EC', 'REP_VIS', 'NRTC')},
                           'Rplus': c.get('Rplus_size'), 'Splus': c.get('Splus_size'), 'cert': c}
    alpha = None; hist = []
    for k in out['order']:
        c = out['calls'][k].get('cert')
        if not c or 'E' not in c:
            hist.append((k, 'NO_CALL')); continue
        compat = all(alpha is None or alpha.get(p, t) == t for p, t in W[k])
        F, alpha, stop = _replay(S, c['E'], alpha)
        hist.append((k, 'compatible' if compat else 'BLOCKED', len(F), len(c['E']), stop))
    out['history'] = hist
    for k in out['calls']:
        out['calls'][k].pop('cert', None)
    return out


def stored_tracks(model):
    """Positions of every listed word's first-(j,i) stored word E (H = listed words)."""
    from .shift4_zs import system
    S = system(model)
    W = {k: [((x, y), t) for x, y, t in v] for k, v in model['paths'].items()}
    out = {}
    for k, A in W.items():
        ps, g = X.rep_pairs(S, A, model['m'])
        if ps:
            c = X.lemma_510(S, list(W.values()), A, min(ps, key=lambda q: (q['j'], q['i'])), g)
            out[k] = [p for p, t in c.get('E', [])] + ([c['z'][0]] if c.get('z') else [])
    return out


def seed_reach(model, root, *, forbid=(), allow=(), ceiling=None):
    """Cells reachable from the root seed tile through cells that carry no listed word, no stored
    track position and no extra forbidden cell, inside the zone box and below h (crossing the
    selected-ell ray is allowed; it is recorded as a frame field)."""
    from collections import deque
    x0, x1, y0, y1 = model['zone']['box']
    top = (model['h'] - 1) if ceiling is None else ceiling
    blocked = {(x, y) for w in model['paths'].values() for x, y, t in w}
    for track in stored_tracks(model).values():
        blocked.update(track)
    blocked.update(tuple(p) for p in forbid)
    blocked.difference_update(tuple(p) for p in allow)
    root = tuple(root); seen = {root: None}; q = deque([root])
    while q:
        p = q.popleft()
        for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            r = (p[0] + d[0], p[1] + d[1])
            if r in seen or r in blocked or not (x0 <= r[0] <= x1 and y0 <= r[1] <= top):
                continue
            seen[r] = p; q.append(r)
    return seen


# ---------------------------------------------------------------- measurements (457 rows, 457.9, translates, frame)
def _first_h_cut(S, W):
    """W up to its first tile at height h (None if it never reaches h)."""
    n = next((k for k, (p, t) in enumerate(W) if p[1] == S.h), None)
    return None if n is None else W[:n + 1]


def _membership(S, W):
    """Positive simple seed-avoiding in-zone first-h word (the local-H membership test)."""
    W = _first_h_cut(S, W)
    if W is None:
        return None, 'never reaches h'
    if len({p for p, t in W}) != len(W):
        return None, 'not simple'
    if any(p in S.seed for p, t in W):
        return None, 'meets the seed at %s' % (next(p for p, t in W if p in S.seed),)
    if not all(S.inbox(p) for p, t in W):
        return None, 'leaves the zone at %s' % (next(p for p, t in W if not S.inbox(p)),)
    if not all(S.bonds(a, b) for a, b in zip(W, W[1:])):
        return None, 'missing bond'
    return W, 'member'


def _conflict(S, alpha, W):
    return next(((p, t, alpha[p]) for p, t in W if p in alpha and alpha[p] != t), None)


def measure(model):
    """Row classification of 457 at the listed-word stage, the 457.9 contact field, the old-leaf
    translate (457.10 for P4, its +Delta_O mirror for P8a), the pumped old words O^(n), and the
    frame facts. Listed words only (the complete-catalog fields are in the c3_ledger receipt)."""
    from . import c3_ledger, observe
    from .shift4_zs import system
    S = system(model)
    words = {k: [((x, y), t) for x, y, t in v] for k, v in model['paths'].items()}
    H = list(words.values()); labels = list(words)
    order = [labels[n] for n, A, g in X.order_H(S, [{'path': A} for A in H])]
    records = {}
    for k, A in words.items():
        ps, g = X.rep_pairs(S, A, model['m'])
        if ps:
            records[k] = X.lemma_510(S, H, A, min(ps, key=lambda q: (q['j'], q['i'])), g)
    alpha, installed, rows = c3_ledger.build_stage(S, order, words, records, 'P')
    P, O, cO, cP = words['P'], words['O'], records['O'], records.get('P')
    E_O, F_O = cO['E'], installed.get('O', [])
    u_O = len(F_O)
    owners = {}
    for lab, F in installed.items():
        for p, t in F:
            owners.setdefault(p, (lab, t))
    z = E_O[u_O][0] if u_O < len(E_O) else None
    fork = observe.aligned_geometric_fork(S, P, F_O)
    delta = fork.get('delta')
    gP = X.ell_glue(P, S.ell2)
    out = {'id': model['id'], 'scope': 'LOCAL-ONLY listed-word stage', 'order': order, 'history': rows,
           'old_leaf': cO['leaf'], 'old_pair': [cO['i'], cO['j']], 'k_O': cO['k'], 'u_O': u_O, 'stored_O': len(E_O),
           'z': list(z) if z else None, 'z_owner': owners.get(z, (None,))[0] if z else None,
           'fork': {k: fork.get(k) for k in ('fork', 'delta', 'delta_old', 'SIDE_FP')}}
    if cP is not None:
        F_P, _, stopP = c3_ledger._replay(S, cP['E'], alpha)
        cpos = stopP and stopP['position']
        out['current'] = {'leaf': cP['leaf'], 'pair': [cP['i'], cP['j']], 'k_P': cP['k'], 'retained': len(F_P or []),
                          'stored': len(cP['E']), 'c': list(cpos) if cpos else None,
                          'c_owner': owners.get(tuple(cpos), (None,))[0] if cpos else None,
                          'k_P_ge_delta_minus_1': delta is not None and cP['k'] >= delta - 1}
    # 457 rows: P's global-last positional meeting with the complete E_O after the fork
    where = {p: (t, typ) for t, (p, typ) in enumerate(E_O)}
    meets = [(a, where[p][0], typ == where[p][1]) for a, (p, typ) in enumerate(P) if delta is not None and a >= delta and p in where]
    if meets:
        a, t, typed = max(meets)
        row = 'A' if t < u_O else ('B' if typed else 'C')
        out['global_last_E_O_meeting'] = {'P_index': a, 'E_O_index': t, 'position': list(P[a][0]), 'installed': t < u_O,
                                          'typed': typed, 'row': row, 'at_z': z is not None and P[a][0] == z,
                                          'P_tile_is_owner_tile': owners.get(P[a][0], (None, None))[1] == P[a][1]}
    else:
        out['global_last_E_O_meeting'] = None
    # 457.9: typed contact of the truncating owner with P after the selected edge
    zo = out['z_owner']
    if zo and zo in installed:
        out['f457_9_typed_contacts_F_W_P'] = [list(x) for x in observe.typed_contacts(S, P, installed[zo], gP['index'] + 1)]
    # old-leaf translate
    if delta is not None:
        q = fork['delta_old'] - 1
        if cO['leaf'] == 'P4':
            L = cO['j'] - cO['i']; D = cO['delta']
            T = E_O[:q - L + 1] + [(X.sub(p, D), t) for p, t in P[delta:]]
            form = 'E_O[0..delta\'-1-L] ++ (P[delta..] - Delta_O)  (457.10)'
        elif cO['leaf'] == 'P8a':
            AR = cO['A_R']; D = cO['delta']
            T = AR[:cO['j'] + (q - cO['i']) + 1] + [(X.add(p, D), t) for p, t in P[delta:]]
            form = 'A_R[0..j_O+delta\'-1-i_O] ++ (P[delta..] + Delta_O)  (P8a mirror of 457.10)'
        else:
            T, form = None, None
        if T is not None:
            Tm, why = _membership(S, T)
            out['old_translate'] = {'form': form, 'membership': why,
                                    'conflict_with_alpha': None if Tm is None else _conflict(S, alpha, Tm),
                                    'precedes_P': None if Tm is None else X.order_H(S, [{'path': Tm}, {'path': P}])[0][0] == 0}
    # pumped old words O^(n) = O[0..j] + n stored periods + (O[j+1..] + n Delta_O)
    Q = cO.get('Q') or cO['E']
    pumped = []
    L = cO['j'] - cO['i']
    for n in range(1, (len(Q) - cO['j'] - 1) // L + 1):
        Wn = Q[:cO['j'] + 1 + n * L] + [(X.add(p, (n * cO['delta'][0], n * cO['delta'][1])), t) for p, t in O[cO['j'] + 1:]]
        Wm, why = _membership(S, Wn)
        row_ = {'n': n, 'membership': why}
        if Wm is not None:
            cf = _conflict(S, alpha, Wm)
            row_['conflict_with_alpha'] = cf and [list(cf[0]), cf[1], cf[2]]
            row_['precedes_P'] = X.order_H(S, [{'path': Wm}, {'path': P}])[0][0] == 0
        pumped.append(row_)
    out['pumped_old_words'] = pumped
    # frame facts
    seed = {(x, y): t for x, y, t in model['seed']}
    ysel = gP['y']
    cross = [[x, y] for (x, y) in seed if (x + 1, y) in seed and 2 * x + 1 == S.ell2 and y < ysel]
    F0, _, st0 = c3_ledger._replay(S, [], None)
    out['frame'] = {'seed_crosses_selected_ell_ray_at': cross, 'seed_max_y': max(y for x, y in seed), 'h': S.h,
                    'seed_below_h': max(y for x, y in seed) < S.h, 'seed_stable': st0 is None,
                    'zone': model['zone'], 'm': model['m'],
                    'reading': 'sigma meets Gamma_P (457.9 step 1 premise fails)' if cross else 'sigma misses rho_ell'}
    return out


def write_measurements(outdir, variants=VARIANTS, fixtures='sim/fixtures/hosts/gap-exit'):
    """Write fields/<id>.json (measure() of each fixture) into outdir; refuses to overwrite."""
    import json
    from pathlib import Path
    out = Path(outdir); out.mkdir(parents=True, exist_ok=True); written = []
    for v in variants:
        model = json.loads((Path(fixtures) / ('459-%s.json' % v)).read_text())
        target = out / ('459-%s.json' % v)
        with open(target, 'x') as fh:
            fh.write(json.dumps(measure(model), sort_keys=True, indent=1, default=list) + '\n')
        written.append(str(target))
    return written
