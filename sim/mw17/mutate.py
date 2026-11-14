"""The five legacy SIM-A mutation operators, with explicit SIM-E admission.

Source: plan 0b14af0fe case3/sim/mutate.py. Operators preserve source semantics;
plan descendants recompute final distinct-row frame and invalidate old geometry.
No silent alias merge and no simulation occurs here.
"""
import copy
from . import harness as H
from .observe import frame_checks

OPP = {0: 2, 1: 3, 2: 0, 3: 1}      # index into [N, E, S, W]
SIDE = 'NESW'


def _labels(d):
    return sorted({p for ps in d['types'].values() for p in ps if p is not None})


def _fresh(d, base):
    n = base
    while n in d['types']:
        n += "'"
    return n


def op_merge_labels(d, rng):
    """(a) merge two glue labels: every occurrence of l2 becomes l1."""
    labs = _labels(d)
    if len(labs) < 2:
        return None
    l1, l2 = rng.sample(labs, 2)
    c = copy.deepcopy(d)
    for n, ps in c['types'].items():
        c['types'][n] = [l1 if p == l2 else p for p in ps]
    return c, 'a: merge labels %s <- %s' % (l1, l2)


def op_merge_types(d, rng):
    """(b) merge two types with no port clash (ports are unioned; the second name disappears)."""
    names = sorted(d['types'])
    if len(names) < 2:
        return None
    for _ in range(60):
        a, b = rng.sample(names, 2)
        pa, pb = d['types'][a], d['types'][b]
        if all(x is None or y is None or x == y for x, y in zip(pa, pb)):
            c = copy.deepcopy(d)
            c['types'][a] = [x if x is not None else y for x, y in zip(pa, pb)]
            del c['types'][b]
            del c['rank'][b]
            c['seed'] = {k: (a if v == b else v) for k, v in c['seed'].items()}
            H.normalise_rank(c)
            return c, 'b: merge types %s <- %s' % (a, b)
    return None


def op_port(d, rng):
    """(c) null one port, or copy a label onto a null port so that it matches an existing opposite port."""
    names = sorted(d['types'])
    t = rng.choice(names)
    c = copy.deepcopy(d)
    if rng.random() < 0.5:
        nz = [i for i, p in enumerate(c['types'][t]) if p is not None]
        if not nz:
            return None
        i = rng.choice(nz)
        old = c['types'][t][i]
        c['types'][t][i] = None
        return c, 'c: null port %s of %s (was %s)' % (SIDE[i], t, old)
    nulls = [i for i, p in enumerate(c['types'][t]) if p is None]
    rng.shuffle(nulls)
    for i in nulls:
        opts = sorted({ps[OPP[i]] for n, ps in c['types'].items() if ps[OPP[i]] is not None})
        if opts:
            lab = rng.choice(opts)
            c['types'][t][i] = lab
            return c, 'c: copy label %s onto null port %s of %s' % (lab, SIDE[i], t)
    return None


def op_h_ell(d, rng):
    """(d) h by +-1 or ell2 by +-2."""
    if d.get('plan'):
        return None                 # plan constants follow K; h and ell are not free
    c = copy.deepcopy(d)
    if rng.random() < 0.5:
        dh = rng.choice((-1, 1))
        if c['h'] + dh < 1:
            return None
        c['h'] += dh
        return c, 'd: h %+d -> %d' % (dh, c['h'])
    de = rng.choice((-2, 2))
    c['ell2'] += de
    return c, 'd: ell2 %+d -> %d' % (de, c['ell2'])


def op_split(d, rng):
    """(e) split a type into two (inverse of b): either a port partition (union = original) or an exact copy that
    sits next to the original in the rank order.  Seed tiles keep the original name."""
    t = rng.choice(sorted(d['types']))
    c = copy.deepcopy(d)
    n2 = _fresh(c, t + "'")
    ps = c['types'][t]
    nz = [i for i, p in enumerate(ps) if p is not None]
    if len(nz) >= 2 and rng.random() < 0.5:
        moved = rng.sample(nz, rng.randint(1, len(nz) - 1))
        c['types'][n2] = [ps[i] if i in moved else None for i in range(4)]
        c['types'][t] = [None if i in moved else ps[i] for i in range(4)]
        kind = 'partition'
    else:
        c['types'][n2] = list(ps)
        kind = 'copy'
    c['rank'][n2] = c['rank'][t] + 0.5
    H.normalise_rank(c)
    return c, 'e: split %s -> %s + %s (%s)' % (t, t, n2, kind)


def op_private_contact(d, rng):
    """Detach one port into a fresh namespace, changing physical matching.

    This is deliberately one-sided. Renaming every occurrence of a glue is
    an isomorphism and cannot eliminate the near-miss saving hybrid.
    """
    contacts = [(t, i) for t, row in d['types'].items()
                for i, p in enumerate(row) if p is not None]
    if not contacts:
        return None
    t, i = rng.choice(contacts)
    c = copy.deepcopy(d)
    existing = set(_labels(c))
    label = 'n2:private:'+t+':'+SIDE[i]
    while label in existing:
        label += "'"
    old = c['types'][t][i]
    c['types'][t][i] = label
    return c, 'n2: private contact %s.%s %s -> %s' % (t, SIDE[i], old, label)


def op_remove_reentry(d, rng):
    """Remove one actual contact; downstream census must recheck natives."""
    contacts = [(t, i) for t, row in d['types'].items()
                for i, p in enumerate(row) if p is not None]
    if not contacts:
        return None
    t, i = rng.choice(contacts)
    c = copy.deepcopy(d)
    old = c['types'][t][i]
    c['types'][t][i] = None
    return c, 'n2: remove reentry %s.%s (was %s)' % (t, SIDE[i], old)


LEGACY_OPS = [op_merge_labels, op_merge_types, op_port, op_h_ell, op_split]
OPS = LEGACY_OPS + [op_private_contact, op_remove_reentry]



def mutate(d, rng, op=None, tries=20):
    """Return one changed valid candidate or None; never mutate the parent."""
    old_hash = H.canonical_hash(d)
    for _ in range(tries):
        r = (op or rng.choice(OPS))(d, rng)
        if r is None:
            continue
        child, record = r
        # Rank and source names stay explicit. Duplicate physical rows are rejected.
        if not H.full_row_identity(child)['injective']:
            continue
        if child.get('plan'):
            K = H.full_row_identity(child)['distinct_full_rows']
            values = H.plan_values(K, child.get('m', 2))
            child.update(K_final=K, h=values['h'], ell2=values['ell2'])
            child['zone'] = {'kind':'flippedL', 'm':child.get('m',2), 'N':values['N']}
            child['true_zone'] = dict(child['zone'])
        elif child['zone'] != d['zone']:
            continue
        try:
            if not H.valid_seed(child):
                continue
            if child.get('plan') and not frame_checks(child)['holds']:
                continue
        except (ValueError, KeyError, TypeError):
            continue
        if H.canonical_hash(child) == old_hash:
            continue
        if 'generator' in child:
            child['generator']['geometry'] = {'status':'INVALIDATED_BY_MUTATION'}
            child['generator']['history_status'] = 'UNSUPPLIED'
            child['generator']['closure_status'] = 'NOT_RUN'
            child['generator']['K_final'] = H.full_row_identity(child)['distinct_full_rows']
        child['mutation'] = {'parent_hash':old_hash, 'operator':record,
                             'coordinate_witnesses_valid':False,
                             'frame_recomputed':bool(child.get('plan'))}
        return child, record
    return None
