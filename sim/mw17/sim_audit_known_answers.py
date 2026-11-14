"""DB61 independent, hand-specified small-system oracle (not theorem instances).

No expected native/pair/enclosure is obtained from the implementation under test.
See known-answer-report.md for the paper derivation and premise limitations.
"""
from . import engine
from ..reference import enumerate_assemblies


def small_system(post_h=False):
    types = {'S': ('s', None, None, None), 'A': (None, 'a', 's', None),
             'B': ('b', None, None, 'a'),
             'C': ('c' if post_h else None, None, 'b', None)}
    if post_h:
        types['D'] = (None, None, 'c', None)
    return engine.System('post-h-escape' if post_h else 'no-pair', types,
                         {(0, 0): 'S'}, 2, 1, box=(0, 2, 0, 2), m=1)


def wall_system():
    types = {'S': ('s', 'z', None, None), 'Z': (None, 'z', None, 'z'),
             'V': ('v', None, None, 'z'), 'W': (None, None, 'v', None),
             'A': (None, 'a', 's', None), 'R': (None, 'a', None, 'a'),
             'C': ('b', None, None, 'a'), 'T': (None, None, 'b', None)}
    seed = {(0, 0): 'S', **{(x, 0): 'Z' for x in range(1, 8)},
            (8, 0): 'V', (8, 1): 'W'}
    return engine.System('seven-native-wall', types, seed, 2, 1,
                         box=(0, 8, 0, 2), m=1)


SMALL_H = [[((0, 1), 'A'), ((1, 1), 'B'), ((1, 2), 'C')]]
# Independent coordinate formulas: turn north at x=k, 1 <= k <= 7.
WALL_H = [[((0, 1), 'A')] + [((x, 1), 'R') for x in range(1, k)]
          + [((k, 1), 'C'), ((k, 2), 'T')] for k in range(1, 8)]
WALL_PAIRS = [[], [], [], [], [(1, 4)], [(1, 4), (1, 5), (2, 5)],
              [(1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (3, 6)]]
WALL_E = [((0, 1), 'A')] + [((x, 1), 'R') for x in range(1, 8)]
WALL_Z = ((8, 1), 'R')


def compare():
    out = []
    for S, expected in [(small_system(), SMALL_H), (small_system(True), SMALL_H),
                        (wall_system(), WALL_H)]:
        H, escapes, dead, count, _ = S.census()
        paths = [r['path'] for r in H]
        assert sorted(map(repr, paths)) == sorted(map(repr, expected))
        if S.name == 'seven-native-wall':
            assert [P[-1][0][0] for _, P, _ in engine.order_H(S, H)] == list(range(1, 8))
        pair_rows = []
        enclosures = []
        for P in expected:
            pairs, g = engine.rep_pairs(S, P, m=1)
            pair_rows.append([(p['i'], p['j']) for p in pairs])
            for pair in pairs:
                cert = engine.lemma_510(S, paths, P, pair, g)
                assert cert['leaf'] == 'P4'
                assert cert['E'] == WALL_E and cert['z'] == WALL_Z
                assert cert['k'] == pair['j']
                assert cert['D'] == WALL_E[pair['j']+1:] + [WALL_Z]
                enclosures.append({'native_turn_x': P[-1][0][0], 'pair': (pair['i'], pair['j']),
                                   'leaf': cert['leaf'], 'E': cert['E'], 'k': cert['k']})
        assert pair_rows == (WALL_PAIRS if S.name == 'seven-native-wall' else [[]])
        report = engine.run_instance(S, skip=False)
        # Reconstruct alpha through the records. Compare actual compatibility,
        # independently of run_instance's English summary.
        alpha = dict(S.seed)
        if S.name == 'seven-native-wall':
            _, alpha = engine.replay(S, alpha, WALL_E)
        compatible = [k+1 for k, P in enumerate(expected) if not engine.conflicts(alpha, P)]
        closure = enumerate_assemblies(S.physical_system, zone=S.inbox)['summary']
        assert closure['closure_status'] == 'COMPLETE'
        row = {'whole_assembly_closure': closure,
               'seed_stable': S.physical_system.seed_validation['seed_stable'],
               'system': S.name, 'H': paths, 'pairs': pair_rows, 'enclosures': enclosures,
               'first_h_escape_count': len(escapes), 'outcome': report['outcome'],
               'compatible_native_numbers_after_records': compatible,
               'case3': 'NOT_ENTERED: every available E replays completely; no earlier F conflict',
               'literal_theorem_instance': False}
        if S.name == 'post-h-escape':
            full_path = SMALL_H[0] + [((1, 3), 'D')]
            F, assembly = engine.replay(S, dict(S.seed), full_path)
            assert F == full_path and (1, 3) in assembly and not S.inbox((1, 3))
            row['physical_escape_witness'] = full_path
            row['reported_globally_confined'] = report['census']['globally_confined']
        out.append(row)
    return out


if __name__ == '__main__':
    import json
    print(json.dumps(compare(), indent=2))
