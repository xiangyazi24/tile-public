"""Deterministic zone-search inputs; construction never certifies admission.

All emitted descriptions use the maintained harness and physical core. Independent
families compile positioned paths to ordinary oriented tile rows, without loading
any frozen construction. The metadata supplies replayable intended words only.
"""
import copy
import hashlib
import itertools
import json
import random
from pathlib import Path

from . import harness, mutate


def physical_fingerprint(description):
    """Conservative name/rank invariant fingerprint of the oriented glue graph.

    Color refinement may identify additional graphs, which only suppresses search
    inputs. It cannot give relabelled inventories distinct population credit.
    Duplicate full rows are collapsed, as in the physical core. Observation frame,
    rank, provenance and names are excluded; absolute seed coordinates are retained.
    """
    rows = list(dict.fromkeys(tuple(r) for r in description['types'].values()))
    names = {n: rows.index(tuple(r)) for n, r in description['types'].items()}
    roots = [[] for _ in rows]
    for p, name in description['seed'].items():
        roots[names[name]].append(tuple(map(int, p.split(','))))
    labels = sorted({g for row in rows for g in row if g is not None})
    incidence = {g: [] for g in labels}
    for t, row in enumerate(rows):
        for side, g in enumerate(row):
            if g is not None:
                incidence[g].append((side, t))
    colors = [0]*len(rows)
    glue_colors = {g: 0 for g in labels}
    signatures = None
    # Each refinement splits classes; 2*(V+E)+1 bounds stabilization.
    for _ in range(2*(len(rows)+len(labels))+1):
        signatures = [(colors[i], tuple(sorted(roots[i])), tuple(None if g is None else glue_colors[g] for g in row))
                      for i, row in enumerate(rows)]
        ordered = sorted(set(signatures), key=lambda s: (s[0], repr(s[1:])))
        index = {s: i for i, s in enumerate(ordered)}
        new_colors = [index[s] for s in signatures]
        gs = {g: (glue_colors[g], tuple(sorted((i, new_colors[t]) for i, t in incidence[g]))) for g in labels}
        ordered_glues = sorted(set(gs.values()), key=lambda s: (s[0], repr(s[1:])))
        index_glues = {s: i for i, s in enumerate(ordered_glues)}
        new_glues = {g: index_glues[gs[g]] for g in labels}
        if new_colors == colors and new_glues == glue_colors:
            break
        colors, glue_colors = new_colors, new_glues
    payload = {'rows': sorted(signatures, key=repr), 'temperature': description.get('temperature', 1)}
    return hashlib.sha256(json.dumps(payload, separators=(',', ':')).encode()).hexdigest()


def load_certified_bases(directory):
    """Read every actual admission-YES row; retain its exact evidence source."""
    result = []
    for path in sorted(Path(directory).glob('zone-population.row-*.json')):
        row = json.loads(path.read_text())
        if row.get('admission', {}).get('status') != 'YES':
            continue
        d = row['description']
        result.append({'description': d, 'provenance': {
            'source_row': path.name, 'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'source_description_sha256': row.get('description_sha256'),
            'source_admission': {k: row['admission'][k] for k in ('status', 'method', 'closure_status') if k in row['admission']},
            'source_index': row.get('index'), 'source_family': row.get('family')},
            '_reachable_positions': {rec['type']: rec['position'] for rec in
                row.get('admission', {}).get('certificate', {}).get('records', [])}})
    if not result:
        raise ValueError('no admission-YES zone-population rows found')
    return result


def _walk(points, dx, dy, length):
    for _ in range(length):
        x, y = points[-1]
        points.append((x+dx, y+dy))


def independent_path_family(*, m=8, span=None, rise=None, delta_y=None,
                            roots=1, N=16, folded=True, branch_order=0):
    """Compile an independent folded corridor, repeated E glue and arm tail.

    The intended reference word stays geometrically in the flipped L. Other
    reachable words, including reverse hybrids, require global certification.
    Two uses of the E glue create shared-prefix alternatives and a nonzero
    displacement. The next forward period intersects the preceding west fold.
    No frozen target, source table or historical path constructor is consulted.
    """
    if type(m) is not int or not 8 <= m <= 24 or roots not in (1, 2):
        raise ValueError('m8..24 and one/two roots required')
    span = 3*m if span is None else span
    rise = max(3, m//2) if rise is None else rise
    delta_y = 1 if delta_y is None else delta_y
    if not (3*m <= span <= 6*m and 2 <= rise < m and 0 <= delta_y < rise-1):
        raise ValueError('invalid folded period dimensions')
    points = [(0, 0)]
    _walk(points, 1, 0, 2*m)
    first = len(points)-1
    short = max(2, span//4)
    overshoot = max(short+1, span//2 if folded else 2*span//3)
    _walk(points, 1, 0, short)
    _walk(points, 0, 1, rise)
    _walk(points, 1, 0, span+overshoot-short)
    _walk(points, 0, -1, rise-delta_y-1)
    _walk(points, -1, 0, overshoot)
    _walk(points, 0, -1, 1)
    second = len(points)-1
    displacement = (span, delta_y)
    # The second E edge and its straight suffix are below the west fold.
    # Repeating the period instead rises through that old west fold, blocking
    # a second full cycle without hiding either repeated edge from the south.
    _walk(points, 1, 0, (N+1)*m-points[-1][0])
    _walk(points, 0, 1, 10*m-points[-1][1])
    if len(points) != len(set(points)):
        raise ValueError('self-intersecting intended path')
    rows = {f'p{i}': [None]*4 for i in range(len(points))}
    direction = {(0, 1): 0, (1, 0): 1, (0, -1): 2, (-1, 0): 3}
    for i, (a, b) in enumerate(zip(points, points[1:])):
        side = direction[(b[0]-a[0], b[1]-a[1])]
        label = 'repeat' if i in (first, second) else f'e{i}'
        rows[f'p{i}'][side] = label
        rows[f'p{i+1}'][(side+2)%4] = label
    seed = {'0,0': 'p0'}
    if roots == 2:
        rows['p0'][0] = 'seedbond'
        rows['second-root'] = [None, 'e0', 'seedbond', None]
        seed['0,1'] = 'second-root'
    names = list(rows)
    if branch_order:
        a, b = names.index(f'p{first+1}'), names.index(f'p{second+1}')
        names[a], names[b] = names[b], names[a]
    d = {'name': f'independent-fold-m{m}-d{displacement}-r{roots}',
         'types': rows, 'rank': {n: i for i, n in enumerate(names)}, 'seed': seed,
         'm': m, 'h': 10*m, 'ell2': 3, 'plan': False,
         'zone': {'kind': 'flippedL', 'm': m, 'N': N},
         'generator': {'family': 'independent-seed-rooted-fold',
             'independent_of_frozen': True, 'seed_roots': roots,
             'intended_delta': list(displacement), 'repeat_edges': [first, second],
             'reference_seed_parent': [[0, 0], 'p0'],
             'reference_word': [[list(p), f'p{i}'] for i, p in enumerate(points) if i],
             'geometry_status': 'INTENDED_WORD_ONLY', 'admission_status': 'NOT_RUN'}}
    return d


def _profile_variants(base, rng, round_index):
    """Add proper subprofiles of reachable donor rows; original routes remain.

    Every new positive path can replace this row by its donor, so such additions
    do not create new coordinate paths in the temperature-one simple-path test.
    Their changed terminal/turn behavior still needs native-H/fork measurement.
    """
    d = base['description']
    candidates = []
    existing = {tuple(row) for row in d['types'].values()}
    # Exact contact-graph reachability is a cheap inventory screen, not a
    # geometric admission claim. Exclude the long serial arm caps for yield.
    reachable = set(base.get('_reachable_positions', {}))
    if not reachable:
        index = {}
        for t, row in d['types'].items():
            for side, g in enumerate(row):
                if g is not None:
                    index.setdefault((side, g), []).append(t)
        reachable = set(d['seed'].values())
        pending = list(reachable)
        while pending:
            t = pending.pop()
            for side, g in enumerate(d['types'][t]):
                for u in index.get(((side+2)%4, g), []):
                    if u not in reachable:
                        reachable.add(u)
                        pending.append(u)
    for t in sorted(reachable):
        if t.startswith('__zc_tip'):
            continue
        row = d['types'][t]
        ports = [i for i, g in enumerate(row) if g is not None]
        for mask in range(1, 1 << len(ports)):
            profile = tuple(row[i] if i in {ports[k] for k in range(len(ports)) if mask & (1 << k)}
                            else None for i in range(4))
            if profile not in existing:
                candidates.append((t, profile))
    # Stable shuffled ordering gives each base many different physical subsets.
    candidates = sorted(set(candidates), key=repr)
    rng.shuffle(candidates)
    if not candidates:
        return None
    count = 1 + round_index//max(1, len(candidates))
    selected = [candidates[(round_index+k)%len(candidates)] for k in range(min(count, 6))]
    child = copy.deepcopy(d)
    records = []
    for donor, profile in selected:
        if profile in {tuple(r) for r in child['types'].values()}:
            continue
        name = f'zone-subprofile-{len(child["types"])}'
        child['types'][name] = list(profile)
        child['rank'][name] = len(child['rank'])
        records.append({'donor': donor, 'new_type': name, 'profile': list(profile),
                        'donor_reachable_position': base.get('_reachable_positions', {}).get(donor)})
    child['generator'] = {'family': 'certified-base-subprofiles', 'admission_status': 'NOT_RUN'}
    child['mutation'] = {'operator': 'proper-reachable-subprofiles', 'edits': records}
    return child if records else None


def candidate_stream(bases, *, seed=1729, mutation_rounds=None, random_count=None):
    """Interleave all certified bases and independent families, deduplicated.

    None means no limit. Each round visits EVERY supplied certified base, then
    emits an independently constructed path family. Records have family,
    provenance, description and physical_sha256; no diagnostic is run here.
    """
    if not bases:
        raise ValueError('at least one certified base required')
    rng = random.Random(seed)
    seen = set()
    def emit(family, provenance, d):
        key = physical_fingerprint(d)
        if key in seen:
            return None
        seen.add(key)
        return {'family': family, 'provenance': provenance, 'description': d, 'physical_sha256': key}
    for base in bases:
        row = emit('certified-base', dict(base['provenance'], operation='identity-baseline'), copy.deepcopy(base['description']))
        if row:
            yield row
    # Front-load the independent m/root coverage before mutation target credit.
    for m, roots in itertools.product(range(8, 25), (1, 2)):
        if random_count == 0:
            break
        parameters = dict(m=m, roots=roots, folded=bool(m%2))
        d = independent_path_family(**parameters)
        row = emit('independent-seed-rooted-fold', {'seed': seed, 'round': 'coverage',
                   'parameters': parameters, 'construction_source': 'literal-independent-oriented-path'}, d)
        if row:
            yield row
    for round_index in itertools.count():
        mutation_active = mutation_rounds is None or round_index < mutation_rounds
        random_active = random_count is None or round_index < random_count
        if not mutation_active and not random_active:
            return
        if random_active:
            m = 8 + round_index % 17
            span = rng.randint(3*m, 6*m)
            rise = rng.randint(3, m-1)
            dy = rng.choice((0, 1))
            parameters = dict(m=m, span=span, rise=rise, delta_y=dy,
                              roots=1+(round_index%2), folded=bool(round_index%2), branch_order=rng.randrange(2))
            d = independent_path_family(**parameters)
            row = emit('independent-seed-rooted-fold', {'seed': seed, 'round': round_index, 'parameters': parameters,
                        'construction_source': 'literal-independent-oriented-path'}, d)
            if row:
                yield row
        if mutation_active:
            for base in bases:
                child = _profile_variants(base, rng, round_index)
                if child is not None:
                    provenance = dict(base['provenance'], round=round_index, operation=child['mutation'])
                    row = emit('certified-base-mutation', provenance, child)
                    if row:
                        yield row
                # Contact edits are a separate stream, never represented as
                # geometrically certified by inheritance.
                if round_index % 3 == 2:
                    result = mutate.mutate(base['description'], rng,
                        op=(mutate.op_remove_reentry, mutate.op_port, mutate.op_merge_labels)[(round_index//3)%3], tries=3)
                    if result:
                        child, operation = result
                        row = emit('certified-base-contact-edit', dict(base['provenance'], round=round_index, operation=operation), child)
                        if row:
                            yield row
