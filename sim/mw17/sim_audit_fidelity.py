"""DB61 hand controls retained as repaired 102D regressions."""
import json
from .engine import System, conflicts, run_instance
from .zone_admission import FlippedLZone, check_simple_path_zone_admission
from ..core import validate_trace


def after_height_escape():
    points = [(0, 0)] + [(1, y) for y in range(11)] + [(0, 10)]
    types = {f't{i}': [None]*4 for i in range(len(points))}
    directions = {(0, 1): 0, (1, 0): 1, (0, -1): 2, (-1, 0): 3}
    for i, (a, b) in enumerate(zip(points, points[1:])):
        d = directions[(b[0]-a[0], b[1]-a[1])]
        types[f't{i}'][d] = types[f't{i+1}'][(d+2)%4] = f'g{i}'
    zone = FlippedLZone(1, 1)
    system = System('DB61-after-height-escape', types, {points[0]: 't0'}, 10, 1, zone=zone)
    H, exits, dead, count, positions = system.census()
    word = [(p, f't{i}') for i, p in enumerate(points) if i]
    trace = validate_trace(system.physical_system, word)
    admission = check_simple_path_zone_admission(system.physical_system, zone, seconds=5, path_states_cap=1000)
    return {'hand_expected': {'H_count': 1, 'global_zone': False, 'first_exit': [0, 10]},
            'H': H, 'census_exit_count': len(exits), 'legacy_inferred_global': not exits,
            'repaired_global': system.global_zone_admission()['status'] == 'YES',
            'full_trace_status': trace['status'], 'global_admission': admission,
            'scope': 'h=10m exact FlippedL geometry control; zone hypothesis intentionally fails'}


def duplicate_profile_conflict():
    system = System('DB61-alias-conflict', {
        'seed': (None, 'g', None, None), 'A': (None, None, None, 'g'),
        'B': (None, None, None, 'g')}, {(0, 0): 'seed'}, 10, 1, box=(-2, 2, -2, 11))
    same = system.source_types['A'] == system.source_types['B']
    return {'same_full_profile': same, 'physical_conflict_expected': False,
            'engine_conflict': conflicts({(1, 0): 'A'}, [((1, 0), 'B')], system),
            'aliases': dict(system.aliases),
            'identity_mode': system.physical_system.identity_mode,
            'scope': 'generic non-plan legacy-symbolic input; not a claim audited datasets contain aliases'}


def report():
    return {'schema': 'DB61-fidelity-controls/1', 'after_height_escape': after_height_escape(),
            'duplicate_profile_conflict': duplicate_profile_conflict(), 'literal_class_count': 0}


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
