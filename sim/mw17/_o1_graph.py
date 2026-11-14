"""Verbatim graph helpers from the frozen O1 support; no historical runtime imports."""

def pmap(path):
    return {p: t for p, t in path}

def first_conflict(word, amap):
    """first index of word whose position carries a different type in amap (dict), or None"""
    for i, (p, t) in enumerate(word):
        if p in amap and amap[p] != t:
            return i
    return None

def edge(P, EP, EA, kA, ok_r):
    """15 4.2 edge P->A with the witness r restricted by ok_r(r); smallest such r, or None."""
    Pm = pmap(P)
    cP = first_conflict(EP, Pm)          # first index of E_P conflicting P (None: no conflict at all)
    posE = {p: (i, t) for i, (p, t) in enumerate(EP)}
    q = None
    info = None
    for r in range(len(EA)):
        p, t = EA[r]
        if p in Pm and Pm[p] != t:
            return None                  # P incompatible with E_A[0..r] and every longer prefix
        if p in posE and posE[p][1] != t:
            i = posE[p][0]
            if q is None or i < q:
                q, info = i, {'pos': p, 'E_P_type': posE[p][1], 'F_type': t, 'F_index': r}
        if r >= kA and q is not None and (cP is None or q <= cP) and ok_r(r):
            return dict(r=r, q=q, cP=cP, **info)
    return None

def graphs(S, items, certs):
    rec = {}
    for pos, (n, P, g) in enumerate(items):
        c = certs[pos]
        if c is not None and c.get('leaf') in ('P4', 'P8a', 'P9'):
            rec[pos] = {'P': P, 'cls': (g['y'], g['sign']), 'E': c['E'], 'k': c['k'], 'leaf': c['leaf']}
    out = {}
    for name in ('D', 'Dret', 'Dfull'):
        edges = []
        for a in rec:
            for b in rec:
                if a == b or rec[a]['cls'] != rec[b]['cls']:
                    continue
                EA, kA = rec[b]['E'], rec[b]['k']
                if name == 'D':
                    ok = lambda r: True
                elif name == 'Dfull':
                    ok = lambda r, n=len(EA): r == n - 1
                else:
                    def ok(r, EA=EA, a=a, b=b):
                        if r == len(EA) - 1:
                            return True
                        p, t = EA[r + 1]
                        for c in rec:
                            if c in (a, b):
                                continue
                            m = pmap(rec[c]['E'])
                            if p in m and m[p] != t:
                                return True
                        return False
                w = edge(rec[a]['P'], rec[a]['E'], EA, kA, ok)
                if w:
                    edges.append({'from': a, 'to': b, **w})
        out[name] = {'edges': edges, 'cycle': find_cycle(list(rec), edges)}
    out['records'] = {pos: {'cls': r['cls'], 'leaf': r['leaf'], 'k': r['k'], 'E_len': len(r['E']), 'P_len': len(r['P'])}
                      for pos, r in rec.items()}
    return out

def find_cycle(nodes, edges):
    adj = {n: [] for n in nodes}
    for e in edges:
        adj[e['from']].append(e['to'])
    colour, stack = {n: 0 for n in nodes}, []

    def dfs(u):
        colour[u] = 1
        stack.append(u)
        for v in adj[u]:
            if colour[v] == 1:
                return stack[stack.index(v):]
            if colour[v] == 0:
                c = dfs(v)
                if c:
                    return c
        colour[u] = 2
        stack.pop()
        return None
    for n in nodes:
        if colour[n] == 0:
            c = dfs(n)
            if c:
                return c
    return None
