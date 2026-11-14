import copy
import unittest
from _support import ROOT
from sim.mw17 import clean_seed_zu as Z


class CleanSeed(unittest.TestCase):
    def test_only_seed_changes_and_inventory_is_retained(self):
        m = {'seed': [[-3, 2, 'Z'], [-4, 2, 'Wall']], 'm': 3, 'h': 30,
             'table_NESW': {'Z': [None, 'a', None, 'b'], 'Wall': [None, 'b', None, None]},
             'paths': {'P': [[-2, 2, 'F']]}}
        old = copy.deepcopy(m); new = Z.anchor_only(m)
        self.assertEqual(m, old)
        self.assertEqual(new['seed'], [[-3, 2, 'Z']])
        self.assertEqual(new['table_NESW'], old['table_NESW'])
        self.assertEqual(new['paths'], old['paths'])
        self.assertFalse(Z.seed_geometry(new)['outside_clean_cross'])

    def test_missing_anchor_fails_instead_of_reseeding_arbitrarily(self):
        with self.assertRaises(ValueError):
            Z.anchor_only({'seed': [[0, 0, 'Z']]})

    def test_negative_coordinate_cross_uses_floor_division(self):
        g = Z.seed_geometry({'seed': [[-3, 2, 'Z'], [4, -1, 'Wall']], 'm': 3, 'h': 30})
        self.assertEqual(g['outside_clean_cross'], [[4, -1, 'Wall']])

    def test_literal_wall_replay_uses_shared_core(self):
        model = Z.C.compile_host('tiny-clean-wall', {'P': [((0, 0), 'A'), ((1, 0), 'B')]},
            {'P': 0}, [((-1, 0), 'Seed')], [],
            {'m': 1, 'h': 1, 'ell2': 1, 'zone': {'kind': 'box', 'box': [-2, 2, -1, 1]}}, {}, designate=False)
        S = Z.C.system(model)
        replay = Z.replay_literal(S.physical_system, Z.hosts._word(model['paths']['P']))
        self.assertIsNone(replay['stop'])
        self.assertEqual(sum(e['action'] == 'GROW' for e in replay['events']), 2)

    def test_forced_prefix_only_root_preserves_inventory_and_private_seams(self):
        original = Z.C.p9_126('suffix-repair')
        model = Z.forced_prefix_497(original); S = Z.C.system(model)
        self.assertEqual(model['seed'], [[0, 2, 'Z']])
        self.assertEqual(list(S.seed_starts()), [((0, 2), ((-1, 2), 'SB0'))])
        self.assertEqual(model['rank'] | original['rank'], model['rank'])
        modified = {('Z', 1), ('SB25', 3), ('F', 2)}
        for t, row in original['table_NESW'].items():
            for side, value in enumerate(row):
                if (t, side) not in modified:
                    self.assertEqual(model['table_NESW'][t][side], value)
        self.assertEqual(len(model['table_NESW']), len(original['table_NESW']) + 8)
        for name, raw in model['paths'].items():
            word = Z.hosts._word(raw)
            self.assertEqual(word[34], ((1, 2), 'F'))
            self.assertTrue(all(S.bonds(a, b) for a, b in zip(word[:35], word[1:36])))
            self.assertEqual(len({p for p, t in word}), len(word))


if __name__ == '__main__':
    unittest.main()
