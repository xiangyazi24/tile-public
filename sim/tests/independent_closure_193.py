"""Test-only source-format bridge to the frozen independent193 validator.

Scope: 2D, temperature one, all nonblank face strengths exactly one, calibrated
flipped-L frame, canonical full profiles. This performs no production search.
It is never imported by sim.core/reference/mw17 production modules.
"""
import hashlib
import importlib.machinery
import importlib.util
from pathlib import Path
from _support import ROOT
from sim.core import canonicalized
from sim.mw17 import harness

PIN = '439deeb29b529323094cb61c49c0141e48c28e59'
SHA256 = 'b6e519d4bc0666fe4883af3c87bc2daf0652b71d402c3665d2788840aa9f0357'


def validate_graph(description, graph, *, seconds=60):
    desc = harness.resolve(description)
    S = harness.from_json(desc)
    physical = canonicalized(S.physical_system)
    if physical.dimension != 2 or physical.temperature != 1:
        raise ValueError('frozen193 validator supports only 2D temperature-one inputs')
    if any(g is not None and g.strength != 1 for tile in physical.types.values() for g in tile.faces):
        raise ValueError('frozen193 validator requires unit strength on every nonblank face')
    if desc['zone']['kind'] != 'flippedL':
        raise ValueError('frozen193 validator requires an explicitly calibrated flipped-L frame')
    path = ROOT / 'sim/fixtures/mw17/oracle/assembly_validate_193.py.txt'
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError('independent193 validator source hash mismatch')
    loader = importlib.machinery.SourceFileLoader('_test_only_independent_193', str(path))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    validator = importlib.util.module_from_spec(spec); loader.exec_module(validator)
    table = {name: [0 if glue is None else glue.label for glue in tile.faces]
             for name, tile in physical.types.items()}
    case = {'table_NESW': table, 'seed': [[x,y,t] for (x,y),t in physical.seed.items()],
            'K': len(table), 'm': desc['m'], 'N': desc['zone']['N']}
    states = [[[x,y,t] for (x,y),t in state] for state in graph['states']]
    edges = []
    for edge in graph['edges']:
        p,t = edge['placement']
        supports = [[support['neighbor'][0],support['neighbor'][1],support['type'],
                     support['direction'],table[t][support['direction']]] for support in edge['supports']]
        edges.append({'source': edge['source'], 'target': edge['target'],
                      'placed': [p[0],p[1],t], 'positive_supports': supports})
    summary = dict(graph['summary'])
    first = summary['first_outside']
    if first is not None:
        if 'seed_position' in first:
            raise ValueError('source193 frame excludes an initially outside seed')
        first = {'assembly_attachment_word': [[p[0],p[1],t] for p,t in first['word']]}
    summary.update(assembly_states_discovered=len(states), witnessed_edges=len(edges),
                   first_outside=first,
                   all_production_confined=not bool(first) if summary['closure_status']=='COMPLETE' else None)
    adapted = {'summary': summary, 'states': states, 'edges': edges,
               'terminal_state_ids': graph['terminal_state_ids']}
    result = validator.validate(case, adapted, seconds=seconds)
    return {'validator_source_commit': PIN, 'validator_source_sha256': SHA256,
            'adapter': 'canonical-graph-to193/unit2d-v1',
            'scope': 'actual serialized graph; independent old face rule, not new production enumeration',
            'result': result, 'alias_map': dict(physical.aliases),
            'status': result['status']}
