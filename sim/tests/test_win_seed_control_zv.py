"""Regression for a weak control excluded by the REP premise."""
import unittest
from _support import ROOT
from sim.mw17 import win_seed_control_zv as C


class WeakControl(unittest.TestCase):
    def test_exact_model_keeps_assigned_words_and_foreign_input(self):
        m = C.build()
        self.assertEqual(m['seed'], [[0, 0, 'S']])
        self.assertEqual(m['paths']['EP'][-1], [3, 0, 'Y'])
        self.assertEqual(m['paths']['EQ'][-1], [2, 2, 'Z'])
        self.assertEqual(m['table_NESW']['F'], [None, None, None, m['table_NESW']['A'][3]])
        self.assertEqual(len({tuple(v) for v in m['table_NESW'].values()}), len(m['table_NESW']))

    def test_weak_trap_is_complete_but_actual_call_premise_fails(self):
        r = C.measure(seconds=2)
        self.assertTrue(r['checks_all'], r['checks'])
        self.assertEqual(r['REP_pairs'], [[], []])
        self.assertEqual([x['typed_agreement_through'] for x in r['necessary_EC_witnesses']], [1, 3])
        self.assertTrue(all(x['turn_ranks_native_proposed'] == [1, 0] and not x['lower_ray_hit_indices'] for x in r['necessary_EC_witnesses']))
        self.assertEqual(r['weak_fixed_word_DAG']['WIN_seed'], False)
        self.assertTrue(all(v['leaf'] == 'UNPROVEN_FIXED_WORD' for v in r['proposed_words'].values()))


if __name__ == '__main__':
    unittest.main()
