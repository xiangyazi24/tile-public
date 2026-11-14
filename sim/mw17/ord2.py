#!/usr/bin/env python3
"""SIM-D shared helpers (stdlib only; python3 -I).

* dot_to_desc        : Source's survivor JSON (`system`, `info.parameters`) -> our description (Source's rank kept verbatim).
* good               : Source's certificate filter (search_pair_merges.py lines 22-24 of 17-dot-S1-support/construction).
* enumerate_histories: the ORD2 history search over ALL permitted certificate choices, written against our ctx
                       (history.prepare / history._cert); same state machine as Source's `examine` (lines 40-70 there) but it also
                       carries the retained prefixes F per stage (for krb_of) and the assignment vector of each survivor.
* graphs_for_vector  : D, Dret, Dfull ([historical locator omitted] `graphs`, imported, not copied).
* EdgesRet           : edge test for the selector on Dret / Dfull with the choice-independent over-approximation of the third
                       party (see class doc).
"""
from .provenance import recorded
import os, sys, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
from . import harness as H
from . import history as history
from . import ssgraph as ssgraph
from . import ssselect as ssselect
from . import _o1_graph as o1_run
X = H.X
GOOD_FIELDS = ('cutoff_visible_in_E', 'E_nowhere_h', 'E_same_ell_glue', 'E_conflicts_A', 'EC', 'REP_VIS', 'NRTC')
RECORD_LEAVES = ('P4', 'P8a', 'P9')


def norm(v):
    return json.loads(json.dumps(v, default=list))


def good(c):
    """Source's `good` (search_pair_merges.py): record leaf and all seven validity flags."""
    return c.get('leaf') in RECORD_LEAVES and all(c.get(f) for f in GOOD_FIELDS)


def dot_to_desc(sysd, N, name=None, note=''):
    """Source's serial_system -> our description.  types {name: {N,E,S,W}} -> [N,E,S,W]; rank copied verbatim; zone flippedL(m, N)."""
    types = {n: [p[k] for k in 'NESW'] for n, p in sysd['types'].items()}
    return {'name': name or sysd['name'], 'h': sysd['h'], 'ell2': sysd['ell2'], 'm': sysd['m'], 'note': note,
            'types': types, 'seed': {'%d,%d' % tuple(p): t for p, t in sysd['seed']},
            'rank': dict(sysd['rank']), 'zone': {'kind': 'flippedL', 'm': sysd['m'], 'N': N}}


def call_lists(ctx, pos):
    """[(pair_index, cert)] for member pos: every REP pair whose Lemma 5.10 call returns without an engine error."""
    out = []
    for pi in range(len(ctx['pairs'][pos])):
        try:
            out.append((pi, history._cert(ctx, pos, pi)))
        except (AssertionError, IndexError, TypeError, KeyError):
            out.append((pi, None))
    return out


@recorded
def enumerate_histories(ctx, history_cap=2000, permitted=good):
    """NONPRINTED legacy SKIP/branch search over permitted certificate choices.  Returns dict(survivors, complete, active_calls).
    survivor = {stage, old_P4_matching, own_leaf, history[...], vec (pair index per stage, None where skipped), pi, krb}."""
    S, items = ctx['S'], ctx['items']
    paths = [P for _, P, g in items]
    allcert = []
    for pos in range(len(items)):
        allcert.append([(pi, c) for pi, c in call_lists(ctx, pos) if c is not None and permitted(c)])
    states = [(dict(S.seed), [], [], [], [])]       # alpha, recs [(stage, cert, F)], hist, Fs, vec
    complete, survivors, active = True, [], 0
    for j, (_, P, g) in enumerate(items):
        nxt = []
        for alpha, recs, hist, Fs, vec in states:
            if X.conflicts(alpha, P):
                nxt.append((alpha, recs, hist + [{'stage': j, 'skip': True}], Fs + [[]], vec + [None]))
                continue
            inv = all(X.conflicts(alpha, paths[k]) for k in range(j))
            if not inv:
                continue
            for pi, c in allcert[j]:
                active += 1
                F, beta = X.replay(S, alpha, c['E'])
                cutoff_present = len(F) >= c['k'] + 1
                compat = not X.conflicts(beta, P)
                hh = {'stage': j, 'leaf': c['leaf'], 'pair': {'i': c['i'], 'j': c['j'], 'delta': c['delta']}, 'F_len': len(F),
                      'E_len': len(c['E']), 'cutoff_present': cutoff_present, 'survives': compat, 'INV_before': inv}
                if compat:
                    old = []
                    for ridx, rc, RF in recs:
                        rg = X.ell_glue(RF, S.ell2)
                        if rc['leaf'] == 'P4' and rg and rg['y'] == g['y'] and rg['sign'] == g['sign']:
                            old.append(ridx)
                    krb = history.krb_of(S, c, alpha, P, Fs)
                    survivors.append({'stage': j, 'old_P4_matching': old, 'own_leaf': c['leaf'], 'history': hist + [hh],
                                      'vec': vec + [pi], 'pi': pi, 'krb': krb, 'P': P, 'E': c['E'], 'F': F,
                                      'alpha': list(alpha.items()), 'beta': list(beta.items())})
                elif cutoff_present:
                    nxt.append((beta, recs + [(j, c, F)], hist + [hh], Fs + [F], vec + [pi]))
        if len(nxt) > history_cap:
            complete = False
            nxt = nxt[:history_cap]
        states = nxt
        if not states:
            break
    return {'survivors': survivors, 'complete': complete, 'active_calls': active,
            'policy': 'NONPRINTED_LEGACY_SEARCH',
            'scope': 'SKIP blocked natives, branch on permitted calls, stop branches at survivors; not the source every-E history'}


def complete_vector(ctx, vec, n):
    """pad / fill a partial survivor vector with pair 0 (members after the survivor stage and skipped stages)."""
    v = list(vec) + [None] * (n - len(vec))
    return [(x if x is not None else (0 if ctx['pairs'][i] else None)) for i, x in enumerate(v)]


def certs_for_vector(ctx, vec):
    return [history._cert(ctx, pos, pi) if pi is not None else None for pos, pi in enumerate(vec)]


def graphs_for_vector(S, ctx, vec):
    """D, Dret, Dfull of o1_run on the certificates chosen by vec.  -> {name: {'edges': [(from,to,r,q)], 'cycle': [..]|None}}"""
    items = ctx['items']
    certs = certs_for_vector(ctx, vec)
    gr = o1_run.graphs(S, items, certs)
    return {nm: {'edges': [(e['from'], e['to'], e['r'], e['q']) for e in gr[nm]['edges']], 'cycle': gr[nm]['cycle']}
            for nm in ('D', 'Dret', 'Dfull')}, certs


class EdgesRet(ssselect.Edges):
    """Selector edge test for Dret / Dfull (19-source-O1 section 3), through o1_run.edge.
    mode 'Dfull': r = |E_A| - 1 only.  mode 'Dret': r = |E_A| - 1, or E_A[r+1] type-conflicts the full word of a record B not in
    {A, P}.  The third party B depends on the choice vector, which the selector has not fixed; here B ranges over EVERY permitted
    call of every other member (class-free, as in o1_run).  This is a superset of the true Dret edge set of any complete choice
    vector, so a SUCCESS of the selector with these edges implies an acyclic true Dret for that vector (sound), while a FAIL does
    not imply a cycle of the true Dret (use graphs_for_vector over vectors for that)."""

    def __init__(self, items, doms, mode):
        super().__init__(items, doms)
        self.mode = mode
        self.pm = {x: [o1_run.pmap(c['E']) for c in doms[x]] for x in doms}

    def edge(self, p, ci, a, di):
        key = (p, ci, a, di)
        if key in self.memo:
            return self.memo[key]
        c, d = self.doms[p][ci], self.doms[a][di]
        EA = d['E']
        if self.mode == 'Dfull':
            ok = lambda r, n=len(EA): r == n - 1
        else:
            others = [m for x, ms in self.pm.items() if x not in (p, a) for m in ms]

            def ok(r, EA=EA, others=others):
                if r == len(EA) - 1:
                    return True
                pos, t = EA[r + 1]
                return any(pos in m and m[pos] != t for m in others)
        self.memo[key] = o1_run.edge(self.items[p][1], c['E'], EA, d['k'], ok)
        return self.memo[key]


def factory(mode):
    return lambda items, doms: EdgesRet(items, doms, mode)


def cycle_of(nodes, edges):
    return o1_run.find_cycle(list(nodes), [{'from': a, 'to': b} for a, b in edges])


def sample_vectors(sizes, k):
    """Up to k evenly spaced index vectors of the product of range(sizes[i]) (mixed-radix decode of indices 0, stride, 2*stride, ...).
    Exhaustive (lexicographic) when the product is <= k.  Does not iterate the whole product.  -> (total, stride, iterator)"""
    total = 1
    for s_ in sizes:
        total *= s_
    stride = max(1, total // k)

    def gen():
        for idx in range(0, total, stride):
            v, x = [], idx
            for s_ in reversed(sizes):
                v.append(x % s_)
                x //= s_
            yield list(reversed(v))
    return total, stride, gen()
