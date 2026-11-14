#!/usr/bin/env python3
"""Surviving-stop precedence graph D (15-pro-S2.md sections 4.1-4.5), a diagnostic beside the levels.

Vertices: members P of H that have a Lemma 5.10 record (leaf P4/P8a/P9) with reference E_P and cutoff k_P.
class(P) = (y, sign) of P's lowest l-glue as engine2.ell_glue returns it (sign +1 = east crossing).
Edge P -> A (class(P) = class(A), A != P) iff some r, k_A <= r < |E_A|, with F = E_A[0..r]:
  1. P is compatible with F (no position carries different types in P and F);
  2. E_P has a type conflict with F; q = first such index of E_P;
  3. P is compatible with E_P[0..q-1].
The witness of an edge is the smallest such r, with q, the position and the two types.
Per class: a topological order (Kahn, ties by the fixed injective path code) or one explicit directed cycle.
A cycle is CLAIMED only: it refutes this order prescription for this certificate family, not the theorem.
Stdlib only."""
import os, sys
from . import harness as H
X = H.X


def _pmap(path):
    return {p: t for p, t in path}


def edge_witness(P, EP, kP, EA, kA):
    """Smallest r satisfying 1-3 for the edge P -> A, or None."""
    Pm = _pmap(P)
    posE = {p: (i, t) for i, (p, t) in enumerate(EP)}
    # index of the first conflict of E_P with P (condition 3 needs q <= cP)
    cP = next((i for i, (p, t) in enumerate(EP) if p in Pm and Pm[p] != t), None)
    if cP is None:
        return None
    q = None
    qinfo = None
    for r in range(len(EA)):
        p, t = EA[r]
        if p in Pm and Pm[p] != t:
            return None                      # condition 1 fails for this r and every larger one
        if p in posE and posE[p][1] != t:
            i = posE[p][0]
            if q is None or i < q:
                q, qinfo = i, {'pos': p, 'E_P_type': posE[p][1], 'F_type': t, 'F_index': r}
        if r >= kA and q is not None and q <= cP:
            return {'r': r, 'q': q, **qinfo, 'cP': cP}
    return None


# ---- Lemma 1 of 20-pro-S4 (second implementation of the edge test) ------------------------------------------------------
def first_conflict_with(P, E):
    """First index u of E whose tile type-conflicts (same position, different type) with the path P, else None."""
    Pm = _pmap(P)
    return next((u for u, (p, t) in enumerate(E) if p in Pm and Pm[p] != t), None)


def prefix_data(P, EP, kP, EA, kA):
    """delta_P, V_P = E_P[0..delta_P] (conflicting tile included), tau/J of E_A against P, W = E_A[0..J]."""
    dP = first_conflict_with(P, EP)
    tau = first_conflict_with(P, EA)
    tau = len(EA) if tau is None else tau
    return dP, tau - 1


def words_conflict(V, W):
    """First (index in V, index in W, position, type in V, type in W) positional type conflict between two words."""
    Wm = {p: (i, t) for i, (p, t) in enumerate(W)}
    for u, (p, t) in enumerate(V):
        if p in Wm and Wm[p][1] != t:
            return {'q': u, 's': Wm[p][0], 'pos': p, 'E_P_type': t, 'W_type': Wm[p][1]}
    return None


def canonical_edge(P, EP, kP, EA, kA):
    """Edge(P,c;A,d) iff J_{A|P} >= k_A and V_P conflicts with W_{A|P} (class equality is checked by the caller).
    Returns the witness dict or None.  Safe(P,c;A,d) is `canonical_edge(...) is None`."""
    dP, J = prefix_data(P, EP, kP, EA, kA)
    if dP is None or J < kA:
        return None
    w = words_conflict(EP[:dP + 1], EA[:J + 1])
    if w is None:
        return None
    w.update(delta_P=dP, J=J)
    return w


def ssgraph(S, items, certs):
    """items = order_H list [(n, P, g)], certs aligned with items.  Returns a JSON-serialisable dict."""
    rec = {}
    for pos, (n, P, g) in enumerate(items):
        c = certs[pos]
        if c is not None and c.get('leaf') in ('P4', 'P8a', 'P9'):
            rec[n] = {'P': P, 'class': (g['y'], g['sign']), 'E': c['E'], 'k': c['k'], 'leaf': c['leaf'], 'pos': pos}
    classes = {}
    for n, r in rec.items():
        classes.setdefault(r['class'], []).append(n)
    out = {'classes': [], 'ss_cycle': False, 'canonical_pairs': 0}
    for cl in sorted(classes):
        nodes = sorted(classes[cl])
        edges = []
        adj = {n: [] for n in nodes}
        for a in nodes:                 # edge a -> b : process a before b
            for b in nodes:
                if a == b:
                    continue
                w = edge_witness(rec[a]['P'], rec[a]['E'], rec[a]['k'], rec[b]['E'], rec[b]['k'])
                if w:
                    edges.append({'from': a, 'to': b, **w})
                    adj[a].append(b)
        for a in nodes:                       # second implementation: must agree edge for edge
            for b in nodes:
                if a == b:
                    continue
                ex = any(e['from'] == a and e['to'] == b for e in edges)
                cw = canonical_edge(rec[a]['P'], rec[a]['E'], rec[a]['k'], rec[b]['E'], rec[b]['k'])
                out['canonical_pairs'] = out.get('canonical_pairs', 0) + 1
                if ex != (cw is not None):
                    out.setdefault('canonical_disagreements', []).append({'from': a, 'to': b, 'existential': ex, 'canonical': cw})
        indeg = {n: 0 for n in nodes}
        for e in edges:
            indeg[e['to']] += 1
        order, avail = [], sorted((n for n in nodes if indeg[n] == 0), key=lambda n: S.code(rec[n]['P']))
        while avail:
            n = avail.pop(0)
            order.append(n)
            for m in adj[n]:
                indeg[m] -= 1
                if indeg[m] == 0:
                    avail.append(m)
            avail.sort(key=lambda n: S.code(rec[n]['P']))
        entry = {'class': list(cl), 'nodes': nodes, 'leaves': {str(n): rec[n]['leaf'] for n in nodes}, 'edges': edges}
        if len(order) == len(nodes):
            entry['topological_order'] = order
        else:
            rest = set(nodes) - set(order)
            cyc = _find_cycle(rest, adj)
            ws = []
            for u, v in zip(cyc, cyc[1:] + cyc[:1]):
                ws.append(next(e for e in edges if e['from'] == u and e['to'] == v))
            entry['cycle'] = cyc
            entry['cycle_witnesses'] = ws
            out['ss_cycle'] = True
        out['classes'].append(entry)
    out['canonical_agrees'] = 'canonical_disagreements' not in out
    return out


def _find_cycle(rest, adj):
    """Every vertex left by Kahn has a predecessor in `rest`; walk predecessors until a repeat, then reverse."""
    pred = {n: [m for m in rest if n in adj[m]] for n in rest}
    n = min(rest)
    seen, path = {}, []
    while n not in seen:
        seen[n] = len(path)
        path.append(n)
        n = pred[n][0]
    cyc = path[seen[n]:]
    return list(reversed(cyc))


if __name__ == '__main__':
    import json, argparse
    from . import history
    from .provenance import publish_result
    from ..results import run_context
    ap = argparse.ArgumentParser(description='print the D graph of a system description (JSON file)')
    ap.add_argument('desc')
    a = ap.parse_args()
    d = H.load(a.desc)
    S = H.from_json(d)
    reps, info, ctx = history.run_policy(S, d.get('m', 1))
    r = reps[0]
    raw = ssgraph(S, r['_ctx']['items'], r['_ctx']['certs']) if '_ctx' in r else {'status':'NOT_APPLICABLE','reason':'H empty'}
    context = run_context(d,system=S,model_id='mw17',policy_id='first-pair-ssgraph',
        parameters={'m':d.get('m',1),'pair_policy':'first'},domain='selected first-pair reference graph',
        caps={'census_cap':2000000,'max_assign':32,'max_pairs':8,'lemma_510_box_periods':60,
              'exchange_search_cap':history.REAL_EXCHANGE.__defaults__[-1]})
    print(json.dumps(publish_result(raw,context=context),indent=1,default=str))
