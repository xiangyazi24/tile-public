import unittest
from types import SimpleNamespace
from _support import ROOT
from sim.mw17 import cross_leaf_zs as C


class CrossLeafFields(unittest.TestCase):
    def setUp(self):
        self.S = SimpleNamespace(types={t: {d: t + d for d in 'NESW'} for t in ('A', 'B', 'C')})

    def test_off_native_stop_before_own_conflict(self):
        P = [((0, 0), 'A'), ((1, 0), 'A')]
        E = [((0, 0), 'A'), ((0, 1), 'A'), ((1, 0), 'B')]
        W = [((0, 1), 'C')]
        rows = C.separator_witnesses(self.S, W, E, P, cP=2, kP=0, cW=0)
        self.assertEqual(rows[0]['branch'], 'BEFORE_C_OFF_NATIVE')
        self.assertFalse(rows[0]['owner_conflicts_native_P'])
        self.assertTrue(rows[0]['b_gt_kP'])

    def test_native_equal_owner_at_first_own_conflict(self):
        P = [((0, 0), 'A'), ((1, 0), 'A')]
        E = [((0, 0), 'A'), ((1, 0), 'B')]
        rows = C.separator_witnesses(self.S, [((1, 0), 'A')], E, P, cP=1, kP=0, cW=0)
        self.assertEqual(rows[0]['branch'], 'AT_C_NATIVE_EQUAL')
        self.assertTrue(rows[0]['owner_on_native_P'])
        self.assertFalse(rows[0]['owner_conflicts_native_P'])

    def test_full_type_alias_is_not_wrong_owner(self):
        self.S.types['Alias'] = dict(self.S.types['A'])
        self.assertIsNone(C.first_conflict(self.S, [((0, 0), 'Alias')], [((0, 0), 'A')]))

    def test_fixed_seed_blocker_has_no_aliases_and_stays_below_h(self):
        model = C.p9_126('seed-block')
        rows = list(map(tuple, model['table_NESW'].values()))
        self.assertEqual(len(rows), len(set(rows)))
        self.assertLess(max(y for x, y, t in model['seed']), model['h'])
        self.assertEqual(model['seed'][-1][:2], [4, -1])
        baseline = C.p9_126()
        self.assertEqual(model['paths'], baseline['paths'])

    def test_maximal_replay_does_not_truncate_at_own_conflict(self):
        model = C.compile_host('tiny',
            {'E': [((0, 0), 'A'), ((1, 0), 'B'), ((2, 0), 'C')],
             'P': [((0, 0), 'A'), ((1, 0), 'D')]},
            {'E': 0, 'P': 0}, [((-1, 0), 'Seed')], [],
            {'m': 1, 'h': 4, 'ell2': 1, 'zone': {'kind': 'box', 'box': [-1, 4, -1, 4]}},
            {}, designate=False)
        S = C.system(model)
        P = C.hosts._word(model['paths']['P'])
        E = C.hosts._word(model['paths']['E'])
        result = C.leaf_chronology(S, [P], [{'index': 0, 'certificate': {'leaf': 'P4', 'k': 0, 'E': E}}])
        self.assertEqual(result['steps'][0]['cP'], 1)
        self.assertEqual(result['steps'][0]['retained_count'], 3)
        self.assertIsNone(result['steps'][0]['stop'])

    def test_suffix_repair_preserves_the_preferred_P9_donor_prefix(self):
        old = C.p9_126('seed-block')
        new = C.p9_126('suffix-repair')
        for n in ('S_P0', 'S_A1', 'S_P1', 'S_A0'):
            oldw = C.hosts._word(old['paths'][n])
            neww = C.hosts._word(new['paths'][n])
            end = oldw.index(((21, -4), next(t for p, t in oldw if p == (21, -4))))
            self.assertEqual(oldw[:end + 1], neww[:end + 1])
        self.assertNotIn([22, -2, 'D0_3'], new['paths']['S_P0'])


if __name__ == '__main__':
    unittest.main()
