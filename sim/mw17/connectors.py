#!/usr/bin/env python3
"""B3: connector tests of 11-pro-C3P1.md at a produced state: EXTRA-ENTRY (section 2.1) and COMPONENT-EAR (section 3).
State = (S, P, g*, beta [, own reference E and retained prefix F]).  For a global residual beta = alpha u asm(F');
for a local residual (alpha = asm(E_first) only, no own replay) beta = alpha and the result is labelled local;
EXTRA-ENTRY needs the own excursion and is not applicable there.
Conventions (all from 11 section 2.1 / 3.1): g-safe edge = does not meet ell, or crosses ell strictly above g*'s height;
Bond uses installed types (beta's type at beta positions, P's own type on P positions); a direction is eps-earlier than
P[u]->P[u+1] when its turn rank (incoming edge P[u-1]->P[u]) is smaller.  A positive result is CLAIMED, scoped to the
premises verified for the state; a negative result is the printed finite certificate, not a T7 obstruction.
Requires odd ell2 (ell between columns); otherwise the tests are reported unsupported.  Stdlib only."""
import os, sys
from . import harness as H
X = H.X

MAX_PATH_LISTED = 400


def edge_safe(S, a, b, gy):
    """Edge between lattice neighbours a, b (positions)."""
    if a[1] == b[1] and a[0] + b[0] == S.ell2:        # horizontal edge crossing ell
        return a[1] > gy
    return True                                         # odd ell2: vertical edges never meet ell


def _earlier(P, u, cand_pos, eps):
    hin = X.heading(P[u - 1][0], P[u][0])
    tc = X.turn_rank(hin, X.heading(P[u][0], cand_pos), eps)
    tp = X.turn_rank(hin, X.heading(P[u][0], P[u + 1][0]), eps)
    return tc is not None and tp is not None and tc < tp


def extra_entry(S, P, g, eps, E, F):
    n, p = len(P), g['index']
    res = {'applicable': False}
    i = next((k for k in range(min(len(E), len(P))) if E[k] != P[k]), None)
    if i is None:
        res['reason'] = 'E has no difference from P'
        return res
    d = i - 1
    if E[i][0] == P[i][0]:
        res['reason'] = 'type-only own branch (no off-P material)'
        res['d'] = d
        return res
    b = len(F)
    res.update(d=d, b=b)
    if not d + 1 < b:
        res['reason'] = 'empty branch: b <= d+1 (first distinct proposal not retained)'
        return res
    ppos = {q: k for k, (q, t) in enumerate(P)}
    rho = next((k for k in range(d + 1, b) if E[k][0] in ppos), b)
    res.update(applicable=True, rho=rho)
    gy = g['y']
    safe = {}
    ok = True
    for r in range(d + 1, rho):                      # all consecutive edges of E[d..r] g-safe
        ok = ok and edge_safe(S, E[r - 1][0], E[r][0], gy)
        safe[r] = ok
    pairs = []
    for r in range(d + 1, rho):
        if not safe[r]:
            break
        for dv in X.DIRS.values():
            q = X.add(E[r][0], dv)
            u = ppos.get(q)
            if u is None or not (p + 1 <= u < d and u + 2 <= n - 2):
                continue
            if S.bonds(P[u], E[r]) and edge_safe(S, P[u][0], E[r][0], gy) and _earlier(P, u, E[r][0], eps):
                pairs.append({'u': u, 'r': r, 'direction': X.heading(P[u][0], E[r][0]), 'P_u': P[u], 'E_r': E[r]})
    res['pairs'] = pairs
    res['count'] = len(pairs)
    return res


def component_ear(S, P, g, eps, beta):
    n, p = len(P), g['index']
    gy = g['y']
    ppos = {q: k for k, (q, t) in enumerate(P)}
    V = {q: t for q, t in beta.items() if q not in ppos and q not in S.seed}
    comp, comps = {}, []
    for q0 in sorted(V):
        if q0 in comp:
            continue
        cid = len(comps)
        comp[q0] = cid
        members, fr = [q0], [q0]
        while fr:
            q = fr.pop()
            for dv in X.DIRS.values():
                r = X.add(q, dv)
                if r in V and r not in comp and S.bonds((q, V[q]), (r, V[r])) and edge_safe(S, q, r, gy):
                    comp[r] = cid
                    members.append(r)
                    fr.append(r)
        comps.append(members)
    I = [dict() for _ in comps]            # v -> (x, y) witness tile positions
    Ep = [dict() for _ in comps]           # u -> (x, direction)
    for x, t in V.items():
        for dv in X.DIRS.values():
            q = X.add(x, dv)
            v = ppos.get(q)
            if v is None or v > n - 2:
                continue
            if S.bonds((x, t), P[v]) and edge_safe(S, x, q, gy):
                cid = comp[x]
                I[cid].setdefault(v, x)
                if p + 1 <= v and v + 2 <= n - 2 and v >= 1 and _earlier(P, v, x, eps):
                    Ep[cid].setdefault(v, (x, X.heading(P[v][0], x)))
    productive, negative = [], []
    for cid, members in enumerate(comps):
        if not I[cid] and not Ep[cid]:
            continue
        mx = max(I[cid]) if I[cid] else None
        wit = []
        for u in sorted(Ep[cid]):
            if mx is not None and mx > u:
                x, dirn = Ep[cid][u]
                y = I[cid][mx]
                wit.append({'u': u, 'v': mx, 'entry_tile': x, 'direction': dirn, 'exit_tile': y,
                            'path': _bfs(S, V, x, y, gy)})
        if wit:
            productive.append({'component': cid, 'size': len(members), 'witnesses': wit})
        else:
            negative.append({'component': cid, 'size': len(members), 'I_K': sorted(I[cid])[:50], 'I_K_count': len(I[cid]),
                             'max_I': mx, 'EpsilonEntry': sorted(Ep[cid])[:50], 'EpsilonEntry_count': len(Ep[cid]),
                             'certificate': 'max I(K)<=u for every u in EpsilonEntry(K)' if Ep[cid] else 'EpsilonEntry(K) empty'})
    return {'components': len(comps), 'productive_count': len(productive), 'productive': productive, 'negative': negative}


def _bfs(S, V, x, y, gy):
    prev = {x: None}
    fr = [x]
    while fr and y not in prev:
        nxt = []
        for q in fr:
            for dv in X.DIRS.values():
                r = X.add(q, dv)
                if r in V and r not in prev and S.bonds((q, V[q]), (r, V[r])) and edge_safe(S, q, r, gy):
                    prev[r] = q
                    nxt.append(r)
        fr = nxt
    path, q = [], y
    while q is not None:
        path.append(q)
        q = prev.get(q)
    path.reverse()
    return path if len(path) <= MAX_PATH_LISTED else {'length': len(path), 'first': path[:3], 'last': path[-3:]}


def run_state(S, scope, P, g, beta, E=None, F=None):
    if S.ell2 % 2 == 0:
        return {'scope': scope, 'unsupported': 'even ell2'}
    eps = g['sign']
    out = {'scope': scope, 'n': len(P), 'p': g['index'], 'eps': eps, 'beta_size': len(beta)}
    out['extra_entry'] = extra_entry(S, P, g, eps, E, F) if E is not None else {'applicable': False, 'reason': 'no own record (local residual)'}
    out['component_ear'] = component_ear(S, P, g, eps, beta)
    return out


def run_all(S, ctxd):
    """ctxd = rep['_ctx'] of history.run_assignment.  Global residual -> scope 'global'; else each local residual -> 'local'."""
    res = []
    rs = ctxd.get('rstate')
    if rs:
        res.append(run_state(S, 'global', rs['P'], rs['g'], rs['beta'], rs['E'], rs['F']))
    else:
        for ls in ctxd.get('lstates', []):
            res.append(run_state(S, 'local', ls['P'], ls['g'], ls['beta']))
    return res


def summary(res):
    """Compact line for results.jsonl."""
    return [{'scope': r['scope'], 'unsupported': r.get('unsupported'),
             'extra_entry_pairs': (r.get('extra_entry') or {}).get('count'),
             'extra_entry_applicable': (r.get('extra_entry') or {}).get('applicable'),
             'productive_components': (r.get('component_ear') or {}).get('productive_count'),
             'components': (r.get('component_ear') or {}).get('components')} for r in res]
