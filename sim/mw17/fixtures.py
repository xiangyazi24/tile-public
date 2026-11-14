"""Named fixture readers; raw source bytes stay under sim/fixtures/mw17."""
import json
from pathlib import Path
from ..core.adapters import full_table_to_mw17
from . import harness

ROOT = Path(__file__).resolve().parents[1] / 'fixtures' / 'mw17'

def read(relative):
    return json.loads((ROOT / relative).read_text())


def description(name):
    if name == 'd8':
        data = read('d8/instance-input.json'); old = data['system']
        return {'name': old['name'], 'types': {n: [row[s] for s in 'NESW'] for n, row in old['types'].items()},
                'seed': {f'{p[0]},{p[1]}': t for p, t in old['seed']}, 'rank': dict(old['rank']),
                'm': old['m'], 'h': old['h'], 'ell2': old['ell2'],
                'zone': {'kind': 'flippedL', 'm': old['m'], 'N': data['N']}}
    paths = {'x185': 'x185/control.json', 'f7-m3': 'f7-m3/model.json',
             'type-split': 'n2-203/type-split-base.json', 'w2-201': 'w2-201/model.json'}
    case = read(paths[name]); result = full_table_to_mw17(case)
    if 'ell_twice' in case:
        result['ell2'] = case['ell_twice']
    return result


def system(name):
    return harness.from_json(description(name))


def word(triples):
    return [(tuple(row[:2]), row[2]) for row in triples]


def strict_slab_description(n=2, cycle=False):
    """278's explicit string-zero blank convention, not a generic coercion."""
    from . import _slab_builder
    rows, seed = _slab_builder.build(n, cycle)
    types = {name: [None if row[d] == '0' else row[d] for d in 'NESW'] for name, row in rows.items()}
    K = harness.final_type_count({'types': types})
    return {'name': f'278-{"CYCLE" if cycle else "TERM"}-{n}', 'types': types,
            'seed': {f'{x},{y}': t for (x,y),t in seed.items()},
            'rank': {t:i for i,t in enumerate(types)}, 'm': 2, 'h': 20,
            'ell2': 14*K+7, 'zone': {'kind':'flippedL','m':2,'N':20*(K+1)},
            'adapter_provenance': {'source':'278 builder','blank':'string zero explicitly declared'}}
