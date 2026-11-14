# 5AA2 PREMISE-CHANGE: DB61 Printed ell; MW17 L1196-1198,1786-1788. Frozen bytes retained.
"""340 literal geometry and physical words; no REP catalog or escape scan."""
import json
import unittest

from _support import ROOT
from sim.core import replay_literal
from sim.mw17 import engine, harness, hosts, observe


CASE = json.loads((ROOT / 'sim/fixtures/hosts/zero_seam_340.json').read_text())


class ZeroSeam340Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.description = hosts._description(CASE)
        cls.S = harness.from_json(cls.description)
        cls.O, cls.P = (hosts._word(CASE['displayed_first_h_words'][name])
                        for name in ('old', 'current'))
        cls.E = hosts._word(CASE['retained_reference_E'])

    def test_inventory_frame_and_declared_indices(self):
        f = observe.frame_checks(self.description)
        self.assertFalse(f['holds'])
        self.assertEqual([k for k,v in f['checks'].items() if not v], ['ell2_ok'])
        from sim.mw17 import premises
        from sim.mw17.zone_admission import FlippedLZone
        ell = premises.check_ell(self.S.physical_system, FlippedLZone(2, f['N']), self.S.ell2, {'status':'UNKNOWN'})
        self.assertEqual(ell['status'], 'RELAXED')
        self.assertEqual(ell['required_ell2'], self.S.ell2 - 4)
        self.assertEqual(tuple(f[k] for k in ('K_final', 'm', 'N', 'h', 'ell2')), (64, 2, 1300, 20, 907))
        self.assertEqual((len(self.O), len(self.P), len(self.E)), (2642, 2661, 1630))
        self.assertEqual((self.S.rank['C'], self.S.rank['O2']), (0, 1))
        self.assertEqual(self.O[1602], ((1598, 1), 'Z'))
        self.assertEqual(self.O[1605], ((1600, 0), 'I'))
        self.assertEqual(self.O[1627], ((1606, 0), 'J'))
        self.assertEqual(self.P[1634], ((1604, 1), 'X'))

    def test_positive_first_height_words_and_retained_reference(self):
        for word in (self.O, self.P, self.E):
            self.assertEqual(hosts.native_validation(self.S, word)['status'], 'MATCH')
            self.assertTrue(all(self.S.inbox(p) for p, _ in word))
        for word in (self.O, self.P):
            self.assertEqual(word[-1][0][1], 20)
            self.assertTrue(all(p[1] < 20 for p, _ in word[:-1]))
            self.assertEqual(engine.ell_glue(word, self.S.ell2), CASE['selected_ell'])
        self.assertEqual(self.O[:1629], self.P[:1629])
        self.assertTrue(all(p[1] != 20 for p, _ in self.E))

    def test_hiders_and_contact_scope_without_pair_catalog(self):
        self.assertTrue(engine.visible(self.O, 1605) and engine.visible(self.O, 1627))
        self.assertTrue(engine.visible(self.P, 1605))
        self.assertEqual(engine.ray_hit(3213, 0, self.P), [1629, 1641])
        self.assertTrue(engine.visible(self.P, 1641))
        contacts = observe.common_positions(self.P, self.E, system=self.S)
        self.assertEqual(len(contacts), 1629)
        self.assertTrue(all(c['agreement'] for c in contacts))
        self.assertEqual([(c['a'], c['b']) for c in contacts if c['b'] > 1627], [(1628, 1628)])
        self.assertEqual([c for c in contacts if c['a'] >= 1629], [])

    def test_pullback_source_collision_and_zero_join(self):
        B = self.O[:1606] + [((p[0] - 6, p[1]), t) for p, t in self.P[1628:]]
        result = replay_literal(self.S.physical_system, B)
        self.assertEqual(len(result['retained_word']), 1612)
        stop = result['stop']
        self.assertEqual((stop['action'], stop['index'], stop['position'], stop['requested_type'], stop['owner_type']),
                         ('WRONG_OWNER', 1612, (1598, 1), 'X', 'Z'))
        self.assertTrue(all(self.S.inbox(p) for p, _ in result['retained_word']))
        self.assertEqual(B[1613], ((1597, 1), 'Y'))
        self.assertEqual(self.S.physical_system.bond_strength('Z', 'Y', 3), 0)
        self.assertTrue(self.S.bonds(((1598, 1), 'X'), ((1597, 1), 'Y')))

    def test_named_escape_and_zone_boundary_scope(self):
        word = self.P[:2638] + [((2603, -2), 'L'), ((2604, -2), 'L')]
        self.assertEqual(hosts.native_validation(self.S, word)['status'], 'MATCH')
        first = next((n, node) for n, node in enumerate(word) if not self.S.inbox(node[0]))
        self.assertEqual(first, (2639, ((2604, -2), 'L')))
        self.assertTrue(self.S.inbox((2604, 3)) and self.S.inbox((2605, 3)))
        self.assertFalse(self.S.inbox((2606, 3)))

    def test_four_blank_adjacent_cross_faces(self):
        for left, right in (('X', 'U20'), ('U3', 'Y'), ('C', 'Y0'), ('X0', 'U21')):
            self.assertIsNone(self.S.port(left, 'E'))
            self.assertIsNone(self.S.port(right, 'W'))


if __name__ == '__main__':
    unittest.main()
