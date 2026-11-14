"""Pinned G3 constructors; production uses maintained engine only."""
from . import engine as X

def ports(s):
    return tuple(None if p == '0' else p for p in s.split())

def PC1():
    chain = [('A0', (-1, 0)), ('B', (0, 0)), ('C', (1, 0)), ('C3', (1, 1)), ('C4', (1, 2)), ('C5', (1, 3)), ('C6', (2, 3)),
             ('C7', (3, 3)), ('C8', (4, 3)), ('C9', (5, 3)), ('C10', (6, 3)), ('C11', (7, 3)), ('C12', (7, 2)), ('C13', (7, 1)),
             ('C14', (6, 1)), ('C15', (5, 1)), ('C16', (4, 1)), ('C17', (3, 1)), ('C18', (3, 0)), ('D', (4, 0)), ('D2', (5, 0)),
             ('D3', (6, 0)), ('D4', (7, 0)), ('D5', (8, 0)), ('D6', (8, 1)), ('D7', (8, 2)), ('D8', (8, 3)), ('D9', (8, 4))]
    labels = {('B', 'C'): 'g', ('C18', 'D'): 'g'}
    T = {n: {s: None for s in 'NESW'} for n, p in chain}
    T['S'] = {s: None for s in 'NESW'}
    T['S']['E'] = 's'; T['A0']['W'] = 's'
    for (a, pa), (b, pb) in zip(chain, chain[1:]):
        d = X.heading(pa, pb)
        lab = labels.get((a, b), f'{a}-{b}')
        T[a][d] = lab; T[b][X.OPP[d]] = lab
    T = {n: (v['N'], v['E'], v['S'], v['W']) for n, v in T.items()}
    box = (-8, 14, -9, 9)
    return X.System('PC1 (F r08 positive control, 29 types)', T, {(-2, 0): 'S'}, 4, -1, box=box, m=1)

def flippedL_zone(m, N):
    def z(p):
        bx, by = p[0] // m, p[1] // m
        return (0 <= bx <= N + 1 and -1 <= by <= 1) or (bx, by) == (-1, 0) or (N <= bx <= N + 2 and by >= 0)
    return z

def template(variant, N, ell_x, rank_A_first, m=2, h=20):
    """Position-coded realisation of D r08x section 8's geometry.  variant T1: Source's P (D, W, Turn, East row, BranchUp);
    T2: P = A with B at the copied position, continuing east.  Returns (System, info)."""
    R = 2 * (N + 1)
    I = int(ell_x) + 2
    J = I + 6
    # A as (name, pos) with base names; types are position-coded: name@x,y
    A = [('V0', (0, 1)), ('V0', (0, 2)), ('NE', (0, 3))]
    A += [('TopH', (x, 3)) for x in range(1, R - 1)] + [('TopDown', (R - 1, 3)), ('DownLeft', (R - 1, 2))]
    A += [('LowW', (x, 2)) for x in range(R - 2, I, -1)]
    A += [('LowDown', (I, 2)), ('DropV', (I, 1)), ('DropRight', (I, 0)), ('B', (I + 1, 0)), ('C', (I + 1, 1))]
    A += [('H', (x, 1)) for x in range(I + 2, R)] + [('UpCorner', (R, 1))] + [('UpV', (R, y)) for y in range(2, h + 1)]
    T = {}

    def tname(base, pos):
        return f'{base}@{pos[0]},{pos[1]}'

    def ensure(name):
        T.setdefault(name, {s: None for s in 'NESW'})

    def link(na, pa, nb, pb, lab):
        d = X.heading(pa, pb)
        ensure(na); ensure(nb)
        assert T[na][d] in (None, lab) and T[nb][X.OPP[d]] in (None, lab), ('port clash', na, nb, d)
        T[na][d] = lab; T[nb][X.OPP[d]] = lab

    seedname = 'Seed'
    ensure(seedname)
    Anames = [tname(b, p) for b, p in A]
    link(seedname, (0, 0), Anames[0], A[0][1], 'seed-v')
    i_idx = next(k for k, (b, p) in enumerate(A) if p == (I, 0))
    j_idx = next(k for k, (b, p) in enumerate(A) if p == (J, 1))
    for k in range(len(A) - 1):
        (ba, pa), (bb, pb) = A[k], A[k + 1]
        lab = 'g' if k in (i_idx, j_idx) else f'{pa[0]},{pa[1]}-{pb[0]},{pb[1]}'
        link(Anames[k], pa, Anames[k + 1], pb, lab)
    Bname, Cname = Anames[i_idx + 1], Anames[i_idx + 2]
    Hj1 = Anames[j_idx + 1]               # H at (J+1, 1)
    Hj2 = Anames[j_idx + 2]               # H at (J+2, 1)
    Pnames = list(Anames[:j_idx + 1]) + [Bname]
    Ppos = [p for b, p in A[:j_idx + 1]] + [(J + 1, 1)]
    if variant == 'T1':
        tail = [('D', (J + 1, 0)), ('W', (J, 0)), ('W', (J - 1, 0)), ('W', (J - 2, 0)), ('Turn', (J - 3, 0)), ('DownRight', (J - 3, -1))]
        tail += [('East', (x, -1)) for x in range(J - 2, R)] + [('BranchUp', (R, -1)), ('UpV', (R, 0)), ('UpV', (R, 1))]
        tnames = [tname(b, p) for b, p in tail]
        link(Bname, (J + 1, 1), tnames[0], tail[0][1], 'b')          # B's south port (fresh label)
        for k in range(len(tail) - 1):
            link(tnames[k], tail[k][1], tnames[k + 1], tail[k + 1][1], f'P{tail[k][1]}-{tail[k + 1][1]}')
        # join P's UpV@(R,1) to A's UpV@(R,2) with A's existing label there
        lab = T[Anames[j_idx + 1 + (R - (J + 2)) + 1]]['N']           # UpCorner@(R,1) north label
        link(tnames[-1], (R, 1), tname('UpV', (R, 2)), (R, 2), lab)
        Pnames += tnames + [tname('UpV', (R, y)) for y in range(2, h + 1)]
        Ppos += [p for b, p in tail] + [(R, y) for y in range(2, h + 1)]
    elif variant == 'T2':
        # B continues east: give B the east label of H@(J+1,1) -> H@(J+2,1)
        lab = T[Hj1]['E']
        ensure(Bname)
        assert T[Bname]['E'] is None
        T[Bname]['E'] = lab
        Pnames += Anames[j_idx + 2:]
        Ppos += [p for b, p in A[j_idx + 2:]]
    else:
        raise ValueError(variant)
    types = {n: (v['N'], v['E'], v['S'], v['W']) for n, v in T.items()}
    rank = {n: k for k, n in enumerate(types)}
    # the type-only first difference B vs H at (J+1,1): smaller rank = more right-priority = later in ORD2
    if rank_A_first:
        rank[Bname], rank[Hj1] = 0, 1          # P (B) later, A (H) first
    else:
        rank[Bname], rank[Hj1] = 1, 0
    name = f'G3-T {variant} N={N} ell={ell_x} m={m} h={h} order={"A<P" if rank_A_first else "P<A"} ({len(types)} position-coded types)'
    S = X.System(name, types, {(0, 0): seedname}, h, int(2 * ell_x), rank=rank, zone=flippedL_zone(m, N), m=m,
                 note='position-coded confined realisation of D r08x section 8 geometry; labels unique except g on the two REP edges' +
                      (' and B east port (T2)' if variant == 'T2' else ''))
    info = {'A_len': len(A), 'P_len': len(Pnames), 'I': I, 'J': J, 'R': R, 'i': i_idx, 'j': j_idx}
    return S, info
