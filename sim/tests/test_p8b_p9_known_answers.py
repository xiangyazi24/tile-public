"""Hand-derived P8b/P9 control, SIM-ZONE-4 Q0.

Uses the maintained 126 seed-block geometry and its eight explicit input words.
This is a finite-input leaf unit test, NOT complete-H or global-zone admission.
MW17 P8b/P9, pp.30-32: backward translation -9 stops at (30,-1);
the two south branches at (6,0) form S; forward +9 stops at (30,-1).
"""
import unittest
from _support import ROOT
from sim.core import validate_trace
from sim.mw17 import cross_leaf_zs as C, engine as E


class P8bP9KnownAnswers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        model = C.p9_126('seed-block')
        cls.S = C.system(model)
        cls.words = {name: C.hosts._word(raw) for name, raw in model['paths'].items()}
        cls.A = cls.words['P']
        cls.g = E.ell_glue(cls.A, 1)
        cls.cert = E.lemma_510(cls.S, list(cls.words.values()), cls.A,
                             {'i': 75, 'j': 84, 'delta': (9, 0)}, cls.g)

    def test_input_words_are_actual_physical_first_h_paths(self):
        self.assertEqual(len(self.words), 8)
        for word in self.words.values():
            self.assertEqual(validate_trace(self.S.physical_system, word)['status'], 'MATCH')
            self.assertEqual(word[-1][0][1], 30)
            self.assertTrue(all(p[1] != 30 for p, _ in word[:-1]))

    def test_six_condition_pair_and_visible_glue(self):
        self.assertEqual(self.A[75], ((3, 0), 'T3'))
        self.assertEqual(self.A[84], ((12, 0), 'T12'))
        self.assertTrue(E.literal_pair_checks(self.S, self.A, 75, 84, m=3, ell2=1)['holds'])
        self.assertEqual(self.g, {'index': 72, 'y': 0, 'sign': 1, 'col2': 1})

    def test_pump_first_collision_is_common_return_at_30_0(self):
        # P ends its original repeated row at x=22. Pumping instead keeps
        # T4,...,T12 periods through x=29 and requests T12 at x=30,
        # already occupied by the pre-row return through (30,-1),(30,0).
        c = self.cert
        self.assertEqual(c['Q_len'], 102)
        self.assertEqual(c['z_Q'], ((30, 0), 'T12'))
        self.assertEqual(c['Q'][-1], ((29, 0), 'T11'))
        self.assertIn((30, 0), dict(self.A[:85]))

    def test_p5_domain_has_only_yp_south_departure(self):
        # YP departs at x=18 south while Q continues east: E->S rank2
        # is later than E->E rank1. S_P* depart before j, A-prefix
        # members disagree at index1, and P's x=21 departure is straight.
        c = self.cert
        names = [n for n, r in zip(self.words, c['Rplus_records']) if r['verdict'] == 'MEMBER']
        self.assertEqual(names, ['YP'])
        self.assertEqual(c['r'], 90)
        self.assertEqual(c['A_R'], self.words['YP'])

    def test_p7_backward_translation_first_collision(self):
        # YP after j translated by -9 follows row x=4..9, down to
        # (9,-3), right to (30,-3), then up. (30,-2) is free;
        # (30,-1) is occupied by C4 in the native prefix, so is excluded.
        c = self.cert
        expected = self.A[:76] + [((p[0]-9, p[1]), t) for p, t in self.words['YP'][85:116]]
        self.assertEqual(c['W'], expected)
        self.assertEqual(len(c['W']), 107)
        self.assertEqual(c['W'][-1], ((30, -2), 'Y25'))
        self.assertEqual(c['W_stop'], {'kind': 'collision', 'with': 'word',
                                      'tile': ((30, -1), 'Y26'), 'offset': 31})
        self.assertEqual(self.A[37], ((30, -1), 'C4'))

    def test_p8b_exact_two_members_and_turns(self):
        c = self.cert
        names = [n for n, r in zip(self.words, c['Splus_records']) if r['verdict'] == 'MEMBER']
        self.assertEqual(names, ['S_P0', 'S_P1'])
        self.assertEqual(c['Splus_size'], 2)
        for name in names:
            r = c['Splus_records'][list(self.words).index(name)]
            self.assertEqual(r['departure_index'], 78)  # (6,0)
            self.assertEqual((r['incoming'], r['candidate_step'], r['reference_step']), ('E', 'S', 'E'))
            self.assertEqual(r['turn_ranks'], (2, 1))
            self.assertEqual(r['ray_incidence_edges'], [])
            self.assertEqual(r['lowest_ell_edge'], self.g)
        self.assertEqual(c['A_S'], self.words['S_P0'])  # declared finite-input tie code
        self.assertEqual(c['b'], 78)

    def test_p9_forward_translation_excludes_first_collision(self):
        # Translate S_P0 after i by +9: row x=13,14,15, then
        # (15,-1),...,(29,-1). Next (30,-1) already carries C4.
        c = self.cert
        expected = self.A[:85] + [((p[0]+9, p[1]), t) for p, t in self.words['S_P0'][76:94]]
        self.assertEqual(c['leaf'], 'P9')
        self.assertEqual(c['E'], expected)
        self.assertEqual(len(c['E']), 103)
        self.assertEqual(c['E'][-1], ((29, -1), 'V0_15'))
        self.assertEqual(c['z'], ((30, -1), 'V0_16'))
        self.assertEqual(c['E_stop'], {'kind': 'collision', 'with': 'word',
                                      'tile': ((30, -1), 'V0_16'), 'offset': 18})
        self.assertEqual(c['D'], expected[85:] + [c['z']])

    def test_p9_output_physical_visibility_and_blocking(self):
        c = self.cert
        self.assertEqual(c['k'], 84)
        self.assertEqual(validate_trace(self.S.physical_system, c['E'])['status'], 'MATCH')
        for field in ('cutoff_visible_in_E', 'E_nowhere_h', 'E_same_ell_glue', 'E_conflicts_A', 'EC'):
            self.assertTrue(c[field], field)
        self.assertEqual(c['P9_EC_violators'], [])
        # The translated branch meets the native return at a different full tile type.
        native = dict(self.A)
        self.assertTrue(any(p in native and not C.equal_type(self.S, t, native[p]) for p, t in c['E']))


if __name__ == '__main__':
    unittest.main()
