"""N2 ROOT-MEET truth tests: O's P5 continuation R_O meets H's pre-class root.

Systems are compiled from explicit routes (polylines of positioned tile types)
so that every native is intended.  A bond label is unique per bond unless two
ports are deliberately shared (the pumping pair).  Everything else (complete H,
order, pair selection, replay) is measured by the maintained engine through
``o7_stem.run_design``; nothing here decides admission.
"""
import copy
import itertools

from . import engine, o7_stem, zone_pair_audit as zpa
from .n2_population import _word

DIRS = {'N': (0, 1), 'E': (1, 0), 'S': (0, -1), 'W': (-1, 0)}
SIDE = 'NESW'


def expand(moves):
    """'N2 E3' -> ['N','N','E','E','E']."""
    out = []
    for tok in moves.split():
        out += [tok[0]] * int(tok[1:] or 1)
    return out


class Layout:
    """Mutable recipe: typed tiles on a lattice plus the route graph."""

    def __init__(self, name, m=3, N=8, ell2=7, h=None):
        self.name, self.m, self.N, self.ell2 = name, m, N, ell2
        self.h = 10 * m if h is None else h
        self.types, self.rank, self.seed, self.at = {}, {}, {}, {}
        self.routes = {}
        self._labels = 0

    # -- tiles and bonds -------------------------------------------------
    def tile(self, name, pos=None):
        if name not in self.types:
            self.types[name] = [None] * 4
            self.rank[name] = len(self.rank) + 1
        if pos is not None:
            prev = self.at.setdefault((name, pos), True)
        return name

    def bond(self, a, pa, b, pb, label=None):
        d = engine.heading(pa, pb)
        if (pb[0] - pa[0], pb[1] - pa[1]) != DIRS[d]:
            raise ValueError(('non-adjacent', pa, pb))
        ia, ib = SIDE.index(d), (SIDE.index(d) + 2) % 4
        la, lb = self.types[a][ia], self.types[b][ib]
        if label is None:
            if la is not None and lb is not None and la != lb:
                raise ValueError(('port conflict', a, d, la, b, lb))
            label = la or lb
            if label is None:
                self._labels += 1
                label = 'b%d' % self._labels
        for t, i, old in ((a, ia, la), (b, ib, lb)):
            if old is not None and old != label:
                raise ValueError(('port conflict', t, SIDE[i], old, label))
            self.types[t][i] = label
        return label

    def route(self, tag, start, start_name, moves, names=None, tail_name=None):
        """Place a route; returns the list of (pos, type).  ``names`` overrides
        the default per-position type name 'tag@x,y'."""
        names = names or {}
        pos, name = tuple(start), self.tile(start_name)
        word = [(pos, name)]
        for d in expand(moves):
            q = (pos[0] + DIRS[d][0], pos[1] + DIRS[d][1])
            nm = self.tile(names.get(q) or '%s@%d,%d' % (tag, q[0], q[1]))
            self.bond(name, pos, nm, q)
            pos, name = q, nm
            word.append((pos, name))
        self.routes[tag] = word
        return word

    def add_seed(self, pos, name):
        self.seed[pos] = self.tile(name)

    # -- description -----------------------------------------------------
    def description(self, note=''):
        return {'name': self.name, 'h': self.h, 'ell2': self.ell2, 'm': self.m,
                'note': note, 'types': copy.deepcopy(self.types),
                'seed': {'%d,%d' % p: t for p, t in self.seed.items()},
                'rank': dict(self.rank),
                'zone': {'kind': 'flippedL', 'm': self.m, 'N': self.N},
                'generator': {'recipe': 'n2_root_meet', 'routes': {
                    k: [[list(p), t] for p, t in w] for k, w in self.routes.items()}}}


def positions(word):
    return [p for p, _ in word]


# ---------------------------------------------------------------- layouts
def stair_names(x0, y0, dx, dy, row0_len=5, row1_len=5, second=5):
    """Periodic type names U0..U11 for one period of the staircase plus the
    first ``second`` tiles of its translated copy (pumping pair i=U0, j=U11)."""
    names = {}
    pos = [(x0 + k, y0) for k in range(row0_len + 1)] + [(x0 + row0_len + k, y0 + 1) for k in range(row1_len + 1)]
    for b, p in enumerate(pos):
        names[p] = 'U%d' % b
    for b in range(1, second + 1):
        names[(pos[b][0] + dx, pos[b][1] + dy)] = 'U%d' % b
    return names


def l1(*, m=3, N=8, e=3, X1=23, name='L1', roots=('H', 'O'), mimic=None, xc=None,
       tb='row1', xb=None, extra_tails=(), equal_meet=False, periodic_row5=False):
    """Hook with the class at the out-leg row.  R_O (tail Ta) leaves the tip to
    the right, runs round the hairpin end and back west over the out-leg
    (row 4), through the upper root (row 3), and east again on row 5.

    xc    : column on which R_O climbs (default just east of the hairpin end + 0).
    tb    : the second tail every native has: 'row1' (straight on along row 1),
            'dep16' (leaves Q at its first copy tile, runs on row 0), 'none'.
    extra_tails : iterable of (tag, moves-from-j) for further tails.
    """
    L = Layout(name, m=m, N=N, ell2=2 * e + 1)
    x0 = e + 2
    L.add_seed((0, 0), 'Seed')
    st = stair_names(x0, 0, 10, 1)
    shared = {(e, 3): 'C'}
    if 'H' in roots:      # upper root: up column 0 then east along row 3
        L.route('H', (0, 0), 'Seed', 'N3 E%d' % e, names=shared)
    if 'O' in roots:      # lower root: below the seed, east, then up column e into the class tile
        L.route('O', (0, 0), 'Seed', 'S1 E%d N4' % e, names=shared)
    L.route('A', (e, 3), 'C', 'E%d S1 W%d S2 E5 N1 E5' % (X1 - e, X1 - x0), names=st)
    j = (x0 + 10, 1)
    tip = (x0 + 15, 1)
    xr = X1 + 1 if xc is None else xc
    xb = xr + 1 if xb is None else xb
    if tb == 'row1':      # straight on along row 1, up an arm column
        L.route('Tb', j, 'U11', 'E5 E%d N%d' % (xb - tip[0], L.h - 1), names=st)
    elif tb == 'dep16':   # leave Q at its first copy tile, run on row 0, climb the arm
        L.route('Tb', j, 'U11', 'E1 S1 E%d N%d' % (xb - (j[0] + 1), L.h), names=st)
    xa = xr + 2
    names = dict(st)
    if mimic:             # R_O's tile on row 2 of its climb has the type of the tile it lands on
        names[(xr, 2)] = mimic
    if periodic_row5:     # R_O's eastbound row 5 is a period-10 chain, so Z gets a Lemma 5.8 pair
        names.update({(x, 5): 'V%d' % ((x - 2) % 10) for x in range(2, xa)})
    if equal_meet:        # R_O's tiles on H's root are H's own tiles (then Z = H_root R_O-tail is a native)
        names.update({(e - 1, 3): 'H@%d,3' % (e - 1), (e - 2, 3): 'H@%d,3' % (e - 2)})
    L.route('Ta', j, 'U11', 'E5 S1 E%d N4 W%d W2 S1 W1 N2 E%d N%d' % (
        xr - tip[0], xr - (e + 1), xa - 1, L.h - 5), names=names)
    for tag, moves in extra_tails:
        L.route(tag, j, 'U11', moves, names=st)
    return L


# ---------------------------------------------------------------- analysis
def native_tags(word):
    """('root tag', 'tail tag') from the type names of a route-compiled native."""
    names = [t for _, t in word]
    first = next((t.split('@')[0] for t in names if '@' in t), '?')
    last = names[-1].split('@')[0]
    return first, last


def analyse(row):
    """Compact, source-independent summary of one o7_stem.run_design result."""
    m = row['measurement']
    calls = {c['item_pos']: c for c in m['raw_calls']}
    items = m['actual_order']
    out = {'premises': {k: v['status'] for k, v in row['premises'].items()},
           'natives': [], 'carrier_pairs': []}
    for pos, it in enumerate(items):
        w = _word(it['word'])
        c = calls.get(pos, {})
        cert = c.get('certificate', {})
        E = _word(cert.get('E', []))
        stage = m['printed_schedule']['stages'][pos] if pos < len(m['printed_schedule']['stages']) else {}
        out['natives'].append({
            'pos': pos, 'id': it['original_H_id'], 'len': len(w), 'root_tail': native_tags(w),
            'class': it['visible_crossing'], 'pair': c.get('pair'), 'leaf': cert.get('leaf'),
            'k': cert.get('k'), 'E_len': len(E), 'E_tail': [(p, t) for p, t in E[-4:]],
            'Q_len': cert.get('Q_len'), 'z_Q': cert.get('z_Q'), 'r': cert.get('r'),
            'W_stop': cert.get('W_stop', {}).get('kind'),
            'A_R_tail': (lambda a: a and native_tags(_word(a)))(cert.get('A_R')),
            'AR_tail': native_tags(_word(cert['A_R'])) if cert.get('A_R') else None,
            'action': stage.get('action'), 'killer': stage.get('killer')})
    for p in row['all_carrier_pairs']:
        out['carrier_pairs'].append({k: p[k] for k in (
            'K_item_pos', 'H_item_pos', 'same_visible_class', 'H_live', 'b', 'mu_H', 'b_le_mu',
            'K_supplies_actual_stop', 'a_H', 'owner_retained_through_mu', 'IH_all_earlier_blocked',
            'native_pair_status', 'H_leaf', 'K_leaf')})
    return out


def show(a, file=None):
    import json
    print('premises', a['premises'], file=file)
    for n in a['natives']:
        print(' native', {k: n[k] for k in ('pos', 'id', 'len', 'root_tail', 'leaf', 'k', 'E_len', 'AR_tail', 'action')}, file=file)
        print('    class', n['class'], 'pair', n['pair'], 'killer', n['killer'], file=file)
        print('    E tail', n['E_tail'], file=file)
    for p in a['carrier_pairs']:
        print(' pair', p, file=file)


def zone_gate(description, cap=12000):
    """Zone admission before any census: returns (status, detail)."""
    from . import harness
    from .zone_admission import FlippedLZone, check_simple_path_zone_admission
    S = harness.from_json(description)
    zone = FlippedLZone(description['m'], description['zone']['N'])
    adm = check_simple_path_zone_admission(S.physical_system, zone, path_states_cap=cap, seconds=2)
    status = adm.get('status') or adm.get('result')
    return status, adm


def run(L, *, exhaust=False):
    """Zone gate, then the maintained measurement; a zone failure is recorded
    with its witness and the system is never counted."""
    d = L.description()
    status, adm = zone_gate(d)
    if status != 'YES':
        return {'name': L.name, 'description': d, 'zone_gate': status,
                'zone_witness': {k: adm.get(k) for k in ('status', 'reason', 'first_exit', 'witness') if k in adm},
                'admitted': False}
    row = o7_stem.run_design(d, L.name, exhaust=exhaust)
    row['zone_gate'] = status
    row['admitted'] = True
    return row


def p3_probe(row):
    """Item 2: |Q^X| and the P3 collision partner of every native, recomputed
    with engine.lemma_510 on the supplied pair; reports whether the partner is a
    tile of X's own pre-class root."""
    from . import harness
    S = harness.from_json(row['description'])
    m = row['measurement']
    members = [_word(x['path']) for x in m['H']['members']]
    calls = {c['item_pos']: c for c in m['raw_calls']}
    out = []
    for pos, it in enumerate(m['actual_order']):
        if pos not in calls:
            continue
        A = _word(it['word'])
        pair = calls[pos]['pair']
        g = engine.ell_glue(A, S.ell2)
        cert = engine.lemma_510(S, members, A, pair, g)
        zq = cert.get('z_Q')
        root = {p for p, _ in A[:g['index'] + 1]}
        out.append({'pos': pos, 'tags': native_tags(A), 'Q_len': cert.get('Q_len'),
                    'z_Q': zq, 'z_Q_in_own_root': bool(zq and zq[0] in root),
                    'z_Q_in_prefix_to_i': bool(zq and zq[0] in {p for p, _ in A[:pair['i'] + 1]}),
                    'leaf': cert.get('leaf')})
    return out


def l2(*, m=3, N=10, e=3, name='L2', xb=30, hairpin_O=22, hairpin_H=24, h_gap=2):
    """Item 2 design: the wall above the pumping tip belongs to each native's own
    pre-class root (a hook).  O's return-leg runs on row 2 under the whole tip;
    H's root puts its row-2 wall only east of x = hairpin_H - h_gap, so Q^H runs
    a few tiles further along the second copy before it is cut by H's root."""
    L = Layout(name, m=m, N=N, ell2=2 * e + 1)
    x0 = e + 1
    L.add_seed((0, 0), 'Seed')
    st = stair_names(x0, 0, 10, 1)
    col = {(0, y): 'R@0,%d' % y for y in range(1, 5)}
    col.update({(e, 1): 'C', (e, 2): 'T'})
    L.route('O', (0, 0), 'Seed', 'N5 E%d S3 W%d W1 S1' % (hairpin_O, hairpin_O - e - 1), names={**col, (0, 5): 'O@0,5'})
    L.route('H', (0, 0), 'Seed', 'N4 E%d S2 W%d N1 W%d S1 S1' % (
        hairpin_H, h_gap, hairpin_H - h_gap - e), names=col)
    L.route('A', (e, 1), 'C', 'E1 S1 E5 N1 E5', names=st)
    j = (x0 + 10, 1)
    tip = (x0 + 15, 1)
    L.route('Tb', j, 'U11', 'E5 E%d N%d' % (xb - tip[0], L.h - 1), names=st)
    return L


def l2_nested(*, m=3, N=10, e=3, name='L2-nested', xb=30, hairpin_O=22, hairpin_H=21):
    """Item 2, planar variant: H's hook is nested strictly inside O's (out-leg
    row 4, return-leg row 3), so the two roots are position-disjoint away from
    the shared column.  Only O's return-leg (row 2) lies under the tip."""
    L = Layout(name, m=m, N=N, ell2=2 * e + 1)
    x0 = e + 1
    L.add_seed((0, 0), 'Seed')
    st = stair_names(x0, 0, 10, 1)
    col = {(0, y): 'R@0,%d' % y for y in range(1, 5)}
    col.update({(e, 1): 'C', (e, 2): 'T'})
    L.route('O', (0, 0), 'Seed', 'N5 E%d S3 W%d W1 S1' % (hairpin_O, hairpin_O - e - 1), names={**col, (0, 5): 'O@0,5'})
    L.route('H', (0, 0), 'Seed', 'N4 E%d S1 W%d S1 S1' % (hairpin_H, hairpin_H - e), names=col)
    L.route('A', (e, 1), 'C', 'E1 S1 E5 N1 E5', names=st)
    j = (x0 + 10, 1)
    tip = (x0 + 15, 1)
    L.route('Tb', j, 'U11', 'E5 E%d N%d' % (xb - tip[0], L.h - 1), names=st)
    return L


def extremal_probe(row):
    """Recompute Lemma 5.10 for every native: size of the candidate family R+,
    the P5 maximum A_R (root/tail tags), the departure index r, the returned E,
    and where the untranslated continuation meets another native's pre-class root."""
    from . import harness
    S = harness.from_json(row['description'])
    m = row['measurement']
    members = [_word(x['path']) for x in m['H']['members']]
    calls = {c['item_pos']: c for c in m['raw_calls']}
    items = [_word(it['word']) for it in m['actual_order']]
    certs = []
    for pos, A in enumerate(items):
        if pos not in calls:          # a native with no Lemma 5.8 pair has no construction
            continue
        pair = calls[pos]['pair']
        g = engine.ell_glue(A, S.ell2)
        cert = engine.lemma_510(S, members, A, pair, g)
        certs.append((pos, A, g, pair, cert))
    out = []
    for pos, A, g, pair, cert in certs:
        AR = cert.get('A_R')
        rec = {'pos': pos, 'tags': native_tags(A), 'Rplus_size': cert.get('Rplus_size'),
               'leaf': cert.get('leaf'), 'r': cert.get('r'), 'E_len': len(cert.get('E', [])),
               'A_R_tags': native_tags(AR) if AR else None, 'meets': []}
        if AR is not None:
            tail = AR[cert['r'] + 1:]
            for opos, B, gB, pB, cB in certs:
                if opos == pos:
                    continue
                root = dict(B[:gB['index']])
                hit = [(p, t, root[p]) for p, t in tail if p in root]
                if hit:
                    rec['meets'].append({'native': opos, 'tags': native_tags(B),
                                         'positions': [h[0] for h in hit],
                                         'equal_types': [h[1] == h[2] for h in hit]})
        out.append(rec)
    es = {pos: cert.get('E', []) for pos, A, g, pair, cert in certs}
    div = {}
    for a in es:
        for b in es:
            if a < b:
                Ea, Eb = es[a], es[b]
                div[(a, b)] = next((u for u, (x, y) in enumerate(zip(Ea, Eb)) if x != y), min(len(Ea), len(Eb)))
    return out, div


def suffix_divergence(row):
    """First index (counted from each native's class tile) where the returned
    words E of two natives of the same class differ, and the tiles there."""
    m = row['measurement']
    calls = {c['item_pos']: c for c in m['raw_calls']}
    out = {}
    for a, b in itertools.combinations(sorted(calls), 2):
        Ea, Eb = _word(calls[a]['certificate']['E']), _word(calls[b]['certificate']['E'])
        ia = row['measurement']['actual_order'][a]['visible_crossing']['index']
        ib = row['measurement']['actual_order'][b]['visible_crossing']['index']
        sa, sb = Ea[ia:], Eb[ib:]
        u = next((k for k, (x, y) in enumerate(zip(sa, sb)) if x != y), min(len(sa), len(sb)))
        out[(a, b)] = {'first_difference_from_class': u,
                       'tiles': (sa[u] if u < len(sa) else None, sb[u] if u < len(sb) else None)}
    return out


def conflicts_between(row, a, b):
    """Positions where natives a and b (replay positions) carry different types."""
    items = [dict(_word(it['word'])) for it in row['measurement']['actual_order']]
    return sorted(p for p in set(items[a]) & set(items[b]) if items[a][p] != items[b][p])


def record(L, note=''):
    """JSON-able record of one design: gate, premises, natives, extremal choices,
    P3, carrier pairs.  Never decides admission itself."""
    row = run(L)
    rec = {'name': L.name, 'note': note, 'zone_gate': row['zone_gate'], 'admitted': row['admitted']}
    if not row['admitted']:
        fe = row['zone_witness'].get('first_exit') or {}
        rec['zone_first_exit'] = fe.get('placement') if isinstance(fe, dict) else None
        rec['trace_tail'] = [t for _, t in fe.get('legal_trace', [])[-6:]] if isinstance(fe, dict) else []
        rec['literal_class_count'] = 0
        return rec
    a = analyse(row)
    ex, _ = extremal_probe(row)
    rec.update(premises=a['premises'], natives=a['natives'], carrier_pairs=a['carrier_pairs'],
               extremal=ex, p3=p3_probe(row), divergence={'%d-%d' % k: v for k, v in suffix_divergence(row).items()},
               complete_receiver_table=row['complete_receiver_table'],
               native_conflicts={'%d-%d' % (a, b): conflicts_between(row, a, b)
                                 for a, b in itertools.combinations(range(len(a['natives'])), 2)},
               selector_status=row['selector_status'],
               literal_class_count=0 if not all(v != 'FAILS' for v in a['premises'].values()) else
               sum(1 for p in a['carrier_pairs'] if p['H_live'] and p['same_visible_class']))
    return rec


DESIGNS = [
    ('D1', lambda: l1(name='D1'), 'hook; R_O round the hairpin end, over the out-leg, through the upper root'),
    ('D2', lambda: l1(name='D2', xc=26), 'R_O column two east (shifted column x=16)'),
    ('D3', lambda: l1(name='D3', xc=27, tb='dep16', xb=29), 'second tail leaves Q earlier (first copy tile)'),
    ('D4', lambda: l1(name='D4', N=11, xc=34, xb=36), 'R_O column past the shifted hairpin; second tail column 36'),
    ('D5', lambda: l1(name='D5', N=11, xc=34, xb=33), 'as D4 with second tail column 33'),
    ('D6', lambda: l1(name='D6', mimic='U10'), 'R_O climb tile typed as the segment tile it lands on'),
    ('D7', lambda: l1(name='D7', equal_meet=True, xb=27), 'R_O uses H\'s own root tiles (Z exists)'),
    ('D8', lambda: l1(name='D8', equal_meet=True, periodic_row5=True, xb=27), 'D7 with a period-10 row 5 so Z has a pair'),
    ('D9', lambda: l2(name='D9'), 'item 2: wall above the tip belongs to each native\'s own root; walls differ'),
    ('D10', lambda: l2_nested(name='D10'), 'item 2: H hook strictly inside O hook'),
]


def main():
    import gzip, json, subprocess
    from pathlib import Path
    out = Path(__file__).resolve().parents[1] / 'validation' / 'n2-root-meet'
    out.mkdir(parents=True, exist_ok=True)
    recs = [record(f(), note) for _, f, note in DESIGNS]
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True,
                                   cwd=Path(__file__).resolve().parent).strip()
    with gzip.open(out / 'designs.json.gz', 'wt') as fh:
        json.dump({'source_HEAD': head, 'note': 'working tree includes uncommitted maintained sim files',
                   'design_count': len(recs), 'designs': recs}, fh, default=list)
    for r in recs:
        print(r['name'], r['zone_gate'], r.get('premises', {}).get('pair'), r.get('literal_class_count'))



# fixed-host study: purposeful proper-carrier interval probes.
def proper_root_detour(*, name='PC-root-low', raised=False):
    """Move O's pre-class root across the old backward return's corridor.

    All routes and bonds remain maintained Layout data. The return is always
    recomputed: an old closing request is never treated as an installed tile.
    """
    L = l1(name=name, roots=('H',))
    moves = 'S2 E14 N2 W1 S1 W10 N4' if raised else 'S2 E14 N1 W11 N4'
    L.route('O', (0, 0), 'Seed', moves, names={(3, 3): 'C'})
    return L


def proper_seed_feature(*, name='PC-seed', x=10, y=-1):
    """A stable connected seed spur toward the old return, as a negative control.

    It deliberately leaves the origin supertile. No frame-seed credit is given.
    y=-1 cuts the old branch; y=1 reaches the old native-conflict location.
    """
    L = l1(name=name)
    names = {(0, -1): 'O@0,-1'}
    word = L.route('SeedSpur', (0, 0), 'Seed',
                   'S2 E%d N%d' % (x, y + 2), names=names)
    for p, t in word:
        L.add_seed(p, t)
    return L


def proper_interval_probe(row):
    """Measure mu, tau, retained length and root/suffix identities independently.

    Every numeric index is zero-based in the *owner's* E, except b and mu_H,
    which are in H's E. m is a prefix LENGTH (the first uninstalled index).
    Compatible contacts and the excluded closing request z are separate.
    """
    from . import harness
    if not row.get('admitted'):
        return {'pairs': [], 'returns': [], 'literal_class_count': 0}
    S = harness.from_json(row['description'])
    m = row['measurement']
    items = [_word(x['word']) for x in m['actual_order']]
    gs = [x['visible_crossing'] for x in m['actual_order']]
    calls = {c['item_pos']: c for c in m['raw_calls']}
    stages = {s['item_pos']: s for s in m['printed_schedule']['stages']}
    retained = {r['item_pos']: r for r in m['printed_schedule'].get('retained_records', [])}
    returns = []
    pairs = []
    for op, call in sorted(calls.items()):
        cert = call['certificate']; E = _word(cert.get('E', [])); O = items[op]
        if not E:
            continue
        c = gs[op]['index']; root = O[:c]
        mu = zpa._conflict(S, E, dict(O))
        root_conflict = zpa._conflict(S, E, dict(root))
        k = cert['k']; z = _word([cert['z']])[0]
        prefix_exact = zpa._signature(S,E[:k+1]) == zpa._signature(S,O[:k+1])
        simple = len({p for p,t in E}) == len(E)
        returns.append({'item_pos':op, 'tags':native_tags(O), 'class_index':c,
            'leaf':cert['leaf'], 'pair':call['pair'], 'cutoff':k, 'E_length':len(E),
            'mu_O':mu, 'root_conflict_index':root_conflict,
            'root_preserved':prefix_exact and k >= c, 'E_simple':simple,
            'post_cutoff_root_contacts':[{'E_index':n,'tile':node} for n,node in enumerate(E) if n>k and node[0] in dict(root)],
            'closing_request':z, 'closing_request_in_root':z[0] in dict(root),
            'closing_request_in_E_positions':z[0] in dict(E),
            'closing_request_is_excluded':len(E)==0 or E[-1]!=z})
        for hp in range(op+1,len(items)):
            H=items[hp]; gh=gs[hp]
            same_class=(gs[op]['y'],gs[op]['sign'])==(gh['y'],gh['sign'])
            if not same_class:
                continue
            tau=zpa._conflict(S,E,dict(H))
            F=_word(retained.get(op,{}).get('F',[]))
            EH=_word(calls.get(hp,{}).get('certificate',{}).get('E',[]))
            b=zpa._conflict(S,EH,dict(F)) if EH else None
            muh=zpa._conflict(S,EH,dict(H)) if EH else None
            same_suffix=zpa._signature(S,O[c:])==zpa._signature(S,H[gh['index']:])
            hp_stage=stages.get(hp,{})
            op_stage=stages.get(op,{})
            interval=mu is not None and tau is not None and mu<tau
            proper=bool(F) and len(F)<len(E)
            actual_stop=hp_stage.get('stop')
            supplies=False
            if hp_stage.get('action')=='REPLAY' and actual_stop and EH:
                si=actual_stop.get('index')
                supplies=si is not None and si<len(EH) and zpa._conflict(S,[EH[si]],dict(F))==0
            # The target is the interval itself; E_O never conflicts with O's own root (it contains the
            # root and is simple), so requiring root_conflict == mu would make the count vacuous.
            counted=(all(x['status']=='HOLDS' for x in row['premises'].values())
                and interval
                and proper and mu<len(F)<=tau and hp_stage.get('action')=='REPLAY'
                and supplies and b is not None and muh is not None and b<=muh)
            pairs.append({'O_item_pos':op,'H_item_pos':hp,'O_tags':native_tags(O),'H_tags':native_tags(H),
                'same_complete_class_suffix':same_suffix,'mu_O':mu,'tau_H':tau,
                'own_preclass_root_conflict':root_conflict,
                'strict_interval_nonempty':interval,'retained_length_m':len(F), 'E_O_length':len(E),
                'proper_carrier':proper,'cut_in_requested_interval':interval and mu<len(F)<=tau,
                'O_action':op_stage.get('action'),'H_action':hp_stage.get('action'),
                'H_live':hp_stage.get('action')=='REPLAY','b':b,'mu_H':muh,
                'K_supplies_actual_stop':supplies,'counterexample':counted})
    return {'returns':returns,'pairs':pairs,'literal_class_count':sum(p['counterexample'] for p in pairs)}


PROPER_DESIGNS = [
    ('PC1', lambda: l1(name='PC1'), 'D1 control: same complete class suffix'),
    ('PC2', lambda: l1(name='PC2',xc=26), 'D2 control: move return climb east'),
    ('PC3', lambda: l1(name='PC3',N=11,xc=34,xb=33), 'D5 control: climb beyond hairpin'),
    ('PC4', lambda: proper_root_detour(name='PC4'), 'O own root intercepts old branch along row -1'),
    ('PC5', lambda: proper_root_detour(name='PC5',raised=True), 'O own root raised to row 0 at x=13,14'),
    ('PC6', lambda: proper_seed_feature(name='PC6',x=10), 'connected seed at old first branch step (10,-1)'),
    ('PC7', lambda: proper_seed_feature(name='PC7',x=14), 'connected seed at old branch climb (14,-1)'),
    ('PC8', lambda: proper_seed_feature(name='PC8',x=14,y=1), 'connected seed at old common conflict (14,1)'),
]


def proper_main(output):
    """Freeze the eight declared designs, their full inputs and maintained data."""
    import hashlib, json, platform, time
    from pathlib import Path
    out = Path(output)
    out.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    summaries = []
    for name, factory, purpose in PROPER_DESIGNS:
        layout = factory()
        row = run(layout)
        probe = proper_interval_probe(row)
        record = {'name': name, 'purpose': purpose, 'row': row, 'proper_interval': probe}
        payload = json.dumps(record, sort_keys=True, indent=2, default=list) + '\n'
        (out / (name + '.json')).write_text(payload)
        summaries.append({'name':name,'purpose':purpose,'sha256':hashlib.sha256(payload.encode()).hexdigest(),
            'zone_gate':row['zone_gate'],'premises':{k:v['status'] for k,v in row.get('premises',{}).items()},
            'H_count':len(row.get('measurement',{}).get('actual_order',[])),
            'closure':row.get('admission',{}).get('closure'),
            'literal_class_count':probe['literal_class_count']})
    summary={'source_pin':'9f723fc57a3ca83c3f657c828d553a236223626e',
        'task_pin':'279e504eb5dc99be79051454883478afa4c14de4',
        'design_count':len(summaries),'designs':summaries,
        'literal_class_count':sum(r['literal_class_count'] for r in summaries),
        'platform':platform.platform(),'python':platform.python_version(),
        'elapsed_seconds':time.monotonic()-start}
    (out/'summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    print(json.dumps(summary,indent=2,sort_keys=True))



# fixed-host study: fixed forked-tail experiments, never a parameter sweep.
def fork_tail_design(*, name, fork_x=22, depth=1, rise_x=35, north=False,
                     match_cross=False, later_hit=False, seed_root=False):
    """Extend D5 with a tail branching from Tb strictly after its pair receiver.

    Matching the translated crossing reuses its full tile type and hence adds
    real ports. All induced ports remain in the containment check; failed-zone
    systems do not receive complete-H credit.
    """
    L = l1(name=name, N=11, xc=34, xb=33)
    if north:
        moves = 'N%d E%d N%d' % (depth, rise_x-fork_x, L.h-1-depth)
    else:
        moves = 'S%d E%d N%d' % (depth, rise_x-fork_x, L.h-1+depth)
    names = {}
    if match_cross and depth == 1:
        names[(24,0)] = 'Ta@34,1'
    if match_cross and depth == 2:
        names[(24,-1)] = 'Ta@34,0'
    if later_hit:
        # Rise just beyond E, then touch its higher tile before going to arm.
        moves = 'S1 E%d N2 W1 N3 E%d N%d' % (25-fork_x,rise_x-24,L.h-5)
        if match_cross:
            names[(24,0)] = 'Ta@34,1'
    L.route('Th', (fork_x,1), 'Tb@%d,1'%fork_x, moves, names=names)
    if seed_root:
        # Negative frame attempt: (0,-1) lies in zone but outside origin square.
        L.add_seed((0,-1),'O@0,-1')
    return L

FORK_DESIGNS = [
 ('FC1', lambda: l1(name='FC1',N=11,xc=34,xb=33), 'D5 unchanged control; existing Ta/Tb fork has wrong owner order'),
 ('FC2', lambda: fork_tail_design(name='FC2'), 'fork Tb south at x22, cross lower return at y0'),
 ('FC3', lambda: fork_tail_design(name='FC3',north=True), 'fork Tb north at x22, attempt crossing above the return'),
 ('FC4', lambda: fork_tail_design(name='FC4',depth=2), 'fork Tb south two rows, test lower bypass'),
 ('FC5', lambda: fork_tail_design(name='FC5',fork_x=24), 'post-conflict late fork control'),
 ('FC6', lambda: fork_tail_design(name='FC6',match_cross=True,later_hit=True), 'match E at first crossing then force a later higher conflict'),
 ('FC7', lambda: fork_tail_design(name='FC7',match_cross=True), 'match E at y0 crossing, no forced higher contact'),
 ('FC8', lambda: fork_tail_design(name='FC8',depth=2,match_cross=True), 'match E at lower y-1 crossing; retain induced ports'),
 ('FC9', lambda: fork_tail_design(name='FC9',seed_root=True), 'seed feature on O root; test source-frame failure'),
 ('FC10',lambda: fork_tail_design(name='FC10',match_cross=True,later_hit=True,seed_root=True), 'O-root seed with typed-crossing intervention'),
]



def fork_intended_paths(L):
    """Recipe-level diagnostics only; these do not replace complete H."""
    from . import harness, premises
    from .zone_admission import FlippedLZone, check_lemma58_pair
    from ..core import validate_word
    S = harness.from_json(L.description())
    zone = FlippedLZone(L.m,L.N)
    def join(*parts):
        w = list(parts[0])
        for part in parts[1:]:
            assert w[-1] == part[0]
            w += part[1:]
        # The seed extension may make initial root tiles seed already.
        while len(w)>1 and w[1][0] in L.seed:
            w=w[1:]
        return w[0],w[1:]
    paths = {}
    for root in ('O','H'):
        for tail in ('Tb','Ta','Th'):
            if tail not in L.routes: continue
            if tail=='Th':
                p=L.routes['Th'][0]
                prefix=L.routes['Tb'][:L.routes['Tb'].index(p)+1]
                parent,w=join(L.routes[root],L.routes['A'],prefix,L.routes['Th'])
            else:
                parent,w=join(L.routes[root],L.routes['A'],L.routes[tail])
            try:
                valid=validate_word(S.physical_system,parent,w)['status']
                error=None
            except ValueError as exc:
                valid='FAILS';error=str(exc)
            g=engine.ell_glue(w,L.ell2)
            ps=engine.rep_pairs(S,w,L.m)[0]
            eligible=[p for p in ps if o7_stem.receiver_ok(S,w,p)]
            selected=min(eligible,key=lambda p:o7_stem.pair_columns(w,p)) if eligible else None
            pc=check_lemma58_pair(S.physical_system,w,selected['i'],selected['j'],zone,ell2=L.ell2,relaxed_l=True,seed_parent=parent) if selected and valid=='MATCH' else None
            paths[root+'+'+tail]={'parent':parent,'word':w,'word_validation':valid,
                 'validation_error':error,'class':g,'pair':selected,'pair_check':pc,
                 'h_successful':w[-1][0][1]==L.h and all(p[1]!=L.h for p,t in w[:-1])}
    names=('O+Tb','H+Th') if 'Th' in L.routes else ('O+Ta','H+Tb')
    a,b=[paths[x] for x in names];A=a['word'];B=b['word'];ga=a['class'];gb=b['class']
    sa=zpa._signature(S,A[ga['index']:]);sb=zpa._signature(S,B[gb['index']:])
    f=next((q for q,(x,y) in enumerate(zip(sa,sb)) if x!=y),min(len(sa),len(sb)))
    pa,pb=a['pair'],b['pair']
    matched=bool(pa and pb and pa['j']-ga['index']==pb['j']-gb['index']
        and pa['i']-ga['index']==pb['i']-gb['index']
        and sa[:pa['j']-ga['index']+2]==sb[:pb['j']-gb['index']+2])
    try:
        order=engine.order_H(S,[{'path':A},{'path':B}]);before=order[0][0]==0
        order_error=None
    except (ValueError,AssertionError) as exc:
        before=None;order_error=str(exc)
    return {'paths':paths,'intended_pair':{'O':names[0],'H':names[1],
       'common_class_suffix_length':f,'fork_O_index':ga['index']+f,'fork_H_index':gb['index']+f,
       'shared_through_matched_second_receiver':matched,
       'fork_strictly_after_second_receiver':bool(matched and f>pa['j']-ga['index']+1),
       'O_before_H_in_two_path_comparison':before,'order_error':order_error},
       'seed_check':premises.check_seed(S.physical_system,zone),
       'scope':'recipe paths only; no full-H or source-construction credit'}


def fork_interval_target(*, O_before_H, same_class, forked, exclusive,
                         mu, retained_length, tau, E_length, H_live,
                         supplies, b, mu_H):
    """Literal fork target predicate; no own-root-conflict requirement.

    Pure logic fixtures exercising this predicate are not physical designs.
    """
    return bool(O_before_H and same_class and forked and exclusive
        and mu is not None and tau is not None
        and mu < retained_length <= tau and retained_length < E_length
        and H_live and supplies and b is not None and mu_H is not None
        and b <= mu_H)


def fork_interval_probe(row):
    """All ordered pairs; retain reversed order as diagnostic, never counted."""
    from . import harness
    if not row.get('admitted'):
        return {'pairs':[],'literal_class_count':0,'reason':'zone gate failed; no E construction or printed replay admitted'}
    m=row['measurement']
    schedule=m.get('printed_schedule',{})
    staged={x.get('item_pos') for x in schedule.get('stages',[])}
    missing=[p for p in range(len(m.get('actual_order',[]))) if p not in staged]
    if schedule.get('status')!='COMPLETE' or missing:
        return {'status':'UNKNOWN','pairs':[],'literal_class_count':0,
                'count_scope':'no admitted literal instances; incomplete replay is not an empty-case proof',
                'reason':'printed replay incomplete; interval owner/stopping stages unavailable',
                'schedule_status':schedule.get('status'),'missing_stage_positions':missing,
                'schedule_failure':schedule.get('failure')}
    S=harness.from_json(row['description'])
    items=[_word(x['word']) for x in m['actual_order']]
    gs=[x['visible_crossing'] for x in m['actual_order']]
    calls={x['item_pos']:x for x in m['raw_calls']}
    stages={x['item_pos']:x for x in m['printed_schedule']['stages']}
    retained={x['item_pos']:_word(x['F']) for x in m['printed_schedule']['retained_records']}
    out=[]
    for op,hp in itertools.permutations(range(len(items)),2):
        if op not in calls or hp not in calls:continue
        O,H=items[op],items[hp];co,ch=gs[op]['index'],gs[hp]['index']
        so,sh=zpa._signature(S,O[co:]),zpa._signature(S,H[ch:])
        f=next((i for i,(a,b) in enumerate(zip(so,sh)) if a!=b),min(len(so),len(sh)))
        po,ph=calls[op]['pair'],calls[hp]['pair']
        same=(gs[op]['y'],gs[op]['sign'])==(gs[hp]['y'],gs[hp]['sign'])
        coherent=(po['i']-co,po['j']-co)==(ph['i']-ch,ph['j']-ch) and so[:po['j']-co+2]==sh[:ph['j']-ch+2]
        forked=bool(coherent and f>po['j']-co+1 and f<min(len(so),len(sh)))
        E=_word(calls[op]['certificate'].get('E',[]));EH=_word(calls[hp]['certificate'].get('E',[]));K=retained.get(op,[])
        mu=zpa._conflict(S,E,dict(O));tau=zpa._conflict(S,E,dict(H))
        exclusive=bool(mu is not None and zpa._signature(S,[E[mu]])!=[] and
             E[mu][0] in dict(O) and not any(p==E[mu][0] and zpa.observe._type_equal(S,t,dict(O)[p]) for p,t in H))
        strict=mu is not None and tau is not None and mu<tau
        cut=bool(strict and mu<len(K)<=tau and len(K)<len(E))
        b=zpa._conflict(S,EH,dict(K)) if K else None;muh=zpa._conflict(S,EH,dict(H))
        st=stages[hp];si=(st.get('stop') or {}).get('index')
        supplies=bool(op<hp and st.get('action')=='REPLAY' and si is not None and si<len(EH) and zpa._conflict(S,[EH[si]],dict(K))==0)
        target=fork_interval_target(O_before_H=op<hp, same_class=same, forked=forked,
            exclusive=exclusive, mu=mu, retained_length=len(K), tau=tau, E_length=len(E),
            H_live=st.get('action')=='REPLAY', supplies=supplies, b=b, mu_H=muh)
        out.append({'O_item_pos':op,'H_item_pos':hp,'O_tags':native_tags(O),'H_tags':native_tags(H),
          'O_before_H':op<hp,'same_class':same,'coherent_pair_shared_prefix':coherent,
          'fork_strictly_after_second_receiver':forked,'fork_from_class':f,
          'mu_O':mu,'tau_H':tau,'mu_at_O_only_tile':exclusive,'strict_interval':strict,
          'm':len(K),'E_length':len(E),'cut_in_interval':cut,'H_action':st.get('action'),
          'b':b,'mu_H':muh,'K_supplies_actual_stop':supplies,'target_before_premise_gate':target,
          'literal_counterexample':target and all(x['status']=='HOLDS' for x in row['premises'].values())})
    return {'pairs':out,'literal_class_count':sum(x['literal_counterexample'] for x in out)}


def fork_record(L,purpose):
    from . import harness
    from .zone_admission import FlippedLZone
    from ..core import validate_trace
    d=L.description();status,gate=zone_gate(d)
    trace=gate.get('first_exit',{}).get('legal_trace') if gate.get('first_exit') else None
    checked=None
    if trace is not None:
        S=harness.from_json(d);zone=FlippedLZone(L.m,L.N)
        checked={'validation':{'status':validate_trace(S.physical_system,trace)['status']},
          'all_previous_inside':all(zone(p) for p,t in trace[:-1]),
          'last_outside':not zone(trace[-1][0]),'first_outside':trace[-1],
          'trace_length':len(trace)}
        assert checked['validation']['status']=='MATCH' and checked['all_previous_inside'] and checked['last_outside']
    row=run(L) if status=='YES' else {'name':L.name,'description':d,'zone_gate':status,'admitted':False}
    return {'name':L.name,'purpose':purpose,'zone_gate':gate,'independent_escape_recheck':checked,
       'intended':fork_intended_paths(L),'row':row,'fork_interval':fork_interval_probe(row)}


def fork_main(output):
    import hashlib,json,platform,time
    from pathlib import Path
    out=Path(output);out.mkdir(parents=True,exist_ok=True);start=time.monotonic();summary=[]
    for name,f,purpose in FORK_DESIGNS:
        rec=fork_record(f(),purpose)
        payload=json.dumps(rec,sort_keys=True,indent=2,default=list)+'\n';(out/(name+'.json')).write_text(payload)
        summary.append({'name':name,'purpose':purpose,'sha256':hashlib.sha256(payload.encode()).hexdigest(),
           'zone_status':rec['zone_gate']['status'],'intended_pair':rec['intended']['intended_pair'],
           'escape':rec['independent_escape_recheck'],'literal_class_count':rec['fork_interval']['literal_class_count']})
    data={'source_pin':'82ca94926a82f965160d39f6218d87c9cf285257','task_pin':'439011f13dd1ca7c5187804454028a9c8ba01339',
       'design_count':len(summary),'designs':summary,'literal_class_count':sum(x['literal_class_count'] for x in summary),
       'python':platform.python_version(),'platform':platform.platform(),'elapsed_seconds':time.monotonic()-start}
    (out/'summary.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print(json.dumps(data,sort_keys=True,indent=2))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proper-carrier-output', metavar='DIRECTORY')
    parser.add_argument('--fork-carrier-output', metavar='DIRECTORY')
    options = parser.parse_args()
    if options.fork_carrier_output:
        fork_main(options.fork_carrier_output)
    elif options.proper_carrier_output:
        proper_main(options.proper_carrier_output)
    else:
        main()

