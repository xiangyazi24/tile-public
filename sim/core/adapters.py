"""Named, explicit legacy format adapters. No generic blank coercion."""
import json
from .physical import PhysicalSystem


def from_mw17(types, seed, *, rank=None, require_stable_seed=False):
    """MW17 ports: None is blank; every other hashable label is positive.

    Full NESW profiles are canonical physical identities; input aliases are retained
    only in PhysicalSystem.aliases/source_types for provenance.

    Type-tag encoding preserves even old numeric positive labels. The new
    harness schema separately requires string/null; this adapter does not
    reinterpret a raw legacy 0 as blank.
    """
    labels = {}
    rows = {}
    for name, row in types.items():
        ports = [row[d] for d in 'NESW'] if isinstance(row, dict) else list(row)
        converted = []
        for value in ports:
            if value is None:
                converted.append(None)
            else:
                key = json.dumps([type(value).__name__, value], sort_keys=True)
                labels.setdefault(key, 1); converted.append(key)
        rows[name] = converted
    return PhysicalSystem(2, labels, rows, seed, policy={'adapter': 'engine2-v1', 'rank': rank or {}},
                          provenance={'blank': 'None only', 'positive_label_codec': 'typed-json'},
                          require_stable_seed=require_stable_seed, identity_mode='physical')


def full_table_to_mw17(case):
    """Full-table-v1 explicitly declares integer zero/null blank, other labels positive."""
    labels = {}
    rows = {}
    for name, row in case['table_NESW'].items():
        converted = []
        for value in row:
            if value is None or type(value) is int and value == 0:
                converted.append(None)
            else:
                key = json.dumps([type(value).__name__, value], sort_keys=True)
                labels[key] = value; converted.append(key)
        rows[name] = converted
    K = len({tuple(row) for row in rows.values()})
    return {'name': case.get('id', 'full-table'), 'types': rows,
            'seed': {f'{x},{y}': t for x, y, t in case['seed']},
            'rank': case.get('rank', {name: i for i, name in enumerate(rows)}),
            'm': case['m'], 'h': case.get('h', 10 * case['m']),
            'ell2': case.get('ell2', int(2 * case.get('ell', K * (3 * case['m'] + 1) + case['m'] + 1.5))),
            'zone': {'kind': 'flippedL', 'm': case['m'], 'N': case['N']},
            'adapter_provenance': {'adapter': 'full-table-v1', 'blank': 'integer zero or null', 'label_map': labels}}


def from_tileviz(system, *, require_stable_seed=True, identity_mode='physical'):
    """Lossless 3D import or constant-z 2D plane import; reject multiple 2D layers."""
    dim = system.dim
    if dim == 2:
        planes = {p[2] for p in system.seed}
        if len(planes) != 1:
            raise ValueError('2D tileviz seed must occupy one explicitly recorded z plane')
        plane = next(iter(planes)); names = ('N', 'E', 'S', 'W')
        seed = [((p[0], p[1]), t.name) for p, t in system.seed.items()]
    elif dim == 3:
        plane = None; names = ('E', 'W', 'N', 'S', 'U', 'D')
        seed = [(tuple(p), t.name) for p, t in system.seed.items()]
    else:
        raise ValueError('unsupported tileviz dimension')
    glues, rows = {}, {}
    for tile in system.tiles:
        row = []
        for direction in names:
            glue = tile.glue(direction)
            if not glue.label and glue.strength == 0:
                row.append(None); continue
            key = json.dumps([glue.label, glue.strength])
            glues[key] = glue.strength; row.append(key)
        if tile.name in rows and rows[tile.name] != row:
            raise ValueError('one tile name denotes conflicting full profiles')
        rows[tile.name] = row
    return PhysicalSystem(dim, glues, rows, seed, temperature=system.temperature,
                          provenance={'adapter': 'tileviz-v1', '2d_plane_z': plane,
                                      'glue_identity': 'explicit (source label,strength) pair'},
                          require_stable_seed=require_stable_seed, identity_mode=identity_mode)
