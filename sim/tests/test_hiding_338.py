# 5AA2 PREMISE-CHANGE: DB61 Printed ell; MW17 L1196-1198,1786-1788. Frozen bytes retained.
"""Literal 338 fixture checks; REP catalogs and graph measurement run separately."""
import json
import unittest

from _support import ROOT
from sim.mw17 import engine, harness, hosts, observe


CASE = json.loads((ROOT / 'sim/fixtures/hosts/hiding_338.json').read_text())


class Hiding338Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.description = hosts._description(CASE)
        cls.S = harness.from_json(cls.description)
        cls.O, cls.P = (hosts._word(CASE['displayed_first_h_words'][name])
                        for name in ('old', 'current'))
        cls.E = hosts._word(CASE['retained_reference_E'])

    def test_full_inventory_frame_and_seed(self):
        frame = observe.frame_checks(self.description)
        self.assertEqual((frame['K_final'], frame['m'], frame['N'], frame['h'], frame['ell2']),
                         (64, 2, 1300, 20, 907))
        self.assertFalse(frame['holds'])
        self.assertEqual([k for k,v in frame['checks'].items() if not v], ['ell2_ok'])
        from sim.mw17 import premises
        from sim.mw17.zone_admission import FlippedLZone
        ell = premises.check_ell(self.S.physical_system, FlippedLZone(2, frame['N']), self.S.ell2, {'status':'UNKNOWN'})
        self.assertEqual(ell['status'], 'RELAXED')
        self.assertEqual(ell['required_ell2'], self.S.ell2 - 4)
        self.assertEqual(len({tuple(v) for v in CASE['table_NESW'].values()}), 64)
        self.assertEqual(len([t for t in CASE['table_NESW'] if t.startswith('U')]), 19)
        self.assertEqual(len([t for t in CASE['table_NESW'] if t.startswith('D')]), 26)
        self.assertEqual((self.S.rank['C'], self.S.rank['O2']), (0, 1))
        self.assertEqual(self.S.seed, {(0, 0): 'S'})

    def test_literal_words_positive_simple_first_height_in_zone(self):
        for word, length in ((self.O, 2636), (self.P, 2645)):
            self.assertEqual(len(word), length)
            self.assertEqual(hosts.native_validation(self.S, word)['status'], 'MATCH')
            self.assertTrue(all(self.S.inbox(p) for p, _ in word))
            self.assertTrue(all(p[1] < 20 for p, _ in word[:-1]))
            self.assertEqual(word[-1][0][1], 20)
            self.assertEqual(engine.ell_glue(word, self.S.ell2), CASE['selected_ell'])
        self.assertEqual(self.O[:479], self.P[:479])
        self.assertEqual(self.O[479], ((464, 0), 'O2'))
        self.assertEqual(self.P[479], ((463, -1), 'PS'))

    def test_visible_pair_and_two_distinct_hider_orders_without_catalog(self):
        for index in (455, 477):
            self.assertTrue(engine.visible(self.O, index))
        self.assertTrue(engine.visible(self.P, 455))
        self.assertFalse(engine.visible(self.P, 477))
        self.assertEqual(engine.ray_hit(925, 0, self.P), [479, 481])
        self.assertEqual(engine.heading(self.P[479][0], self.P[480][0]), 'W')
        self.assertEqual(engine.heading(self.P[481][0], self.P[482][0]), 'E')
        self.assertTrue(engine.visible(self.P, 481))

    def test_retention_and_contact_scope(self):
        self.assertEqual(len(self.E), 480)
        self.assertEqual(self.E, hosts._word(CASE['retained_word_F']))
        self.assertEqual(self.E, self.O[:478] + [((463, 0), 'T'), ((464, 0), 'C')])
        self.assertEqual(hosts.native_validation(self.S, self.E)['status'], 'MATCH')
        contacts = observe.common_positions(self.P, self.E, system=self.S)
        self.assertEqual(len(contacts), 479)
        self.assertTrue(all(c['agreement'] for c in contacts))
        self.assertEqual([(c['a'], c['b']) for c in contacts if c['b'] > 477], [(478, 478)])
        self.assertEqual([c for c in contacts if c['a'] >= 479], [])

    def test_pullback_literal_production_and_first_exit(self):
        B = self.O[:456] + [((p[0] - 6, p[1]), t) for p, t in self.P[478:]]
        self.assertEqual(hosts.native_validation(self.S, B)['status'], 'MATCH')
        outside = next((n, node) for n, node in enumerate(B) if not self.S.inbox(node[0]))
        self.assertEqual(outside, (2606, ((2597, 4), 'PV')))
        self.assertEqual(len(B), 2623)


if __name__ == '__main__':
    unittest.main()
