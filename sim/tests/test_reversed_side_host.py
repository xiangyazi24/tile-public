"""Tiny static checks for 477-R1; no call-family or catalog enumeration."""
import unittest

from sim.mw17 import engine, hosts, observe, reversed_side_host, shift4_zs


class ReversedSideHostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.model = reversed_side_host.build()
        cls.S = shift4_zs.system(cls.model)
        cls.words = {n: hosts._word(w) for n, w in cls.model['paths'].items()}

    def test_native_paths_and_literal_pair_selection(self):
        self.assertEqual(self.model['designated_pairs'], {})
        for n, A in self.words.items():
            self.assertEqual(hosts.native_validation(self.S, A)['status'], 'MATCH')
            self.assertEqual(observe._first_h_membership(self.S, A)['status'], 'MATCH')
            self.assertEqual(engine.ell_glue(A, self.S.ell2), {'col2': 3, 'index': 0, 'sign': 1, 'y': 0})
            pair = self.model['design']['nominal_old_pair' if n == 'O' else 'nominal_current_pair']
            candidates = engine.rep_pairs(self.S, A, self.S.m)[0]
            self.assertTrue(any((r['i'], r['j']) == (pair['i'], pair['j']) for r in candidates))

    def test_exterior_fork_has_numeric_priority_and_late_ray(self):
        O, P = self.words['O'], self.words['P']
        pair = self.model['design']['nominal_old_pair']
        ref = [engine.pump_word(O, pair['i'], pair['j'], n) for n in range(pair['j'] + 8)]
        fork = observe.aligned_geometric_fork(self.S, P, ref)
        self.assertTrue(fork['SIDE_FP'])
        self.assertGreaterEqual(fork['delta_old'], pair['j'] + 2)
        self.assertEqual(engine.turn_rank('S', 'E', 1), 0)
        self.assertEqual(engine.turn_rank('S', 'S', 1), 1)
        seam = self.model['design']['nominal_old_splice_index']
        old_sites = {p for p, t in ref}
        self.assertFalse(any(p in old_sites for p, t in P[seam + 1:]))
        self.assertEqual(len(engine.ray_hit(25, -4, P[seam + 1:])), 2)

    def test_one_rank_table_and_no_chords(self):
        self.assertLess(self.S.rank['W54'], self.S.rank['W42'])
        self.assertEqual(self.model['design']['isolation']['chords'], [])
        data = [{'path': A} for A in self.words.values()]
        with engine.clause_b_reversed(True):
            self.assertEqual([list(self.words)[n] for n, _, _ in engine.order_H(self.S, data)], ['O', 'P'])
        self.assertFalse(engine.CLAUSE_B['reversed'])


if __name__ == '__main__':
    unittest.main()
