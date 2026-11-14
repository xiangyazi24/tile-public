"""Global containment is complete closure, never zone-restricted growth."""
import unittest
from _support import ROOT
from sim.core import PhysicalSystem, validate_trace
from sim.mw17.zone_admission import FlippedLZone, check_zone_admission, check_lemma58_pair


class ZoneAdmission(unittest.TestCase):
    def test_paper_boundaries_and_infinite_arm(self):
        z = FlippedLZone(2, 4)
        for p in [(0, -2), (11, 3), (-2, 0), (-1, 1), (8, 100000), (13, 0)]:
            self.assertTrue(z(p), p)
        for p in [(0, -3), (7, 4), (-3, 0), (-1, -1), (-1, 2), (14, 0)]:
            self.assertFalse(z(p), p)
        self.assertEqual(z.h, 20)
        self.assertIsNone(z.rectangles[-1][-1])

    def test_invalid_parameters(self):
        for m, N in [(0, 1), (1, -1), (True, 1), (1, 2.0)]:
            with self.assertRaises(ValueError):
                FlippedLZone(m, N)

    def test_exhaustive_containment(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': [None, 'a', None, None],
                          'End': [None, None, None, 'a']}, {(0, 0): 'S'})
        r = check_zone_admission(s, FlippedLZone(1, 4), seconds=1)
        self.assertEqual(r['status'], 'YES')
        self.assertEqual(r['closure']['summary']['states'], 2)
        self.assertTrue(r['hypotheses']['global_no_escape']['holds'])
        self.assertEqual(r['hypotheses']['simulation_of_target']['status'], 'unverified')
        self.assertIsNone(r['hypotheses']['h_equals_10m']['holds'])
        declared = check_zone_admission(s, FlippedLZone(1, 4), h=9, seconds=1)
        self.assertFalse(declared['hypotheses']['h_equals_10m']['holds'])

    def test_escaping_growth_is_not_filtered(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': [None, None, 'a', None],
                          'Down': ['a', None, 'a', None]}, {(0, 0): 'S'})
        r = check_zone_admission(s, FlippedLZone(1, 4), tiles_cap=5, seconds=1)
        self.assertEqual(r['status'], 'NO')
        self.assertEqual(r['first_exit']['placement'], ((0, -2), 'Down'))
        word = r['first_exit']['legal_trace']
        self.assertEqual(word, [((0, -1), 'Down'), ((0, -2), 'Down')])
        self.assertEqual(validate_trace(s, word)['status'], 'MATCH')
        self.assertEqual(r['closure']['summary']['cap_reason'], 'tiles_cap')

    def test_supplied_escape_survives_tiny_closure_cap(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': [None, None, 'a', None],
                          'Down': ['a', None, 'a', None]}, {(0, 0): 'S'})
        word = [((0, -1), 'Down'), ((0, -2), 'Down'), ((0, -3), 'Down')]
        r = check_zone_admission(s, FlippedLZone(1, 4), states_cap=1,
                                 witness_trace=word, seconds=1)
        self.assertEqual(r['status'], 'NO')
        self.assertEqual(r['first_exit']['source'], 'supplied_legal_trace')
        self.assertEqual(len(r['first_exit']['legal_trace']), 2)
        self.assertEqual(r['closure']['summary']['closure_status'], 'UNKNOWN')
        self.assertIsNone(r['closure']['summary']['first_outside'])
        with self.assertRaises(ValueError):
            check_zone_admission(s, FlippedLZone(1, 4), witness_trace=[((0, -2), 'Down')])

    def test_capped_no_escape_is_unknown(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': [None, 'a', None, None],
                          'End': [None, None, None, 'a']}, {(0, 0): 'S'})
        for caps in [{'states_cap': 1}, {'edges_cap': 1, 'depth_cap': 0}, {'tiles_cap': 1}]:
            r = check_zone_admission(s, FlippedLZone(1, 4), seconds=1, **caps)
            self.assertEqual(r['status'], 'UNKNOWN')
            self.assertIsNone(r['first_exit'])
            self.assertEqual(r['hypotheses']['global_no_escape']['status'], 'unverified')

    def test_seed_outside_has_empty_legal_trace(self):
        s = PhysicalSystem(2, {}, {'S': [None] * 4}, {(0, -2): 'S'})
        r = check_zone_admission(s, FlippedLZone(1, 4), seconds=1)
        self.assertEqual(r['status'], 'NO')
        self.assertEqual(r['first_exit']['seed_position'], (0, -2))
        self.assertEqual(r['first_exit']['legal_trace'], [])
        self.assertFalse(r['hypotheses']['seed_in_origin_m_square']['holds'])

    def make_path(self, positions):
        # One universal positive tile gives a physically legal simple path.
        s = PhysicalSystem(2, {'a': 1}, {'T': ['a'] * 4}, {positions[0]: 'T'})
        return s, [(p, 'T') for p in positions]

    def test_direct_pair_and_relaxed_line_metadata(self):
        s, path = self.make_path([(x, 0) for x in range(6)])
        r = check_lemma58_pair(s, path, 1, 4, FlippedLZone(1, 4), ell2=1, relaxed_l=True)
        self.assertEqual(r['status'], 'YES')
        self.assertEqual(r['delta'], (3, 0))
        self.assertEqual(r['hypotheses']['printed_l']['status'], 'relaxed')
        self.assertEqual(r['hypotheses']['printed_l']['required_ell2'], 13)
        self.assertFalse(r['hypotheses']['printed_l']['holds'])
        self.assertFalse(r['hypotheses']['h_successful']['holds'])
        native = check_lemma58_pair(s, path[1:], 0, 3, FlippedLZone(1, 4),
                                   ell2=1, relaxed_l=True, seed_parent=path[0])
        # Omitting the seed also omits this word's only ell crossing: geometry is not a literal pair.
        self.assertEqual(native['status'], 'UNKNOWN')
        self.assertEqual(native['geometry_status'], 'YES')
        self.assertEqual(native['literal_pair_status'], 'UNAVAILABLE')
        self.assertTrue(native['hypotheses']['legal_seed_rooted_path']['holds'])
        # Boundary is strict at the line; the sender of edge 0 is left of 1/2.
        bad = check_lemma58_pair(s, path, 0, 3, FlippedLZone(1, 4), ell2=1)
        self.assertFalse(bad['checks']['right_of_l'])
        near = check_lemma58_pair(s, path, 1, 3, FlippedLZone(1, 4), ell2=1)
        self.assertFalse(near['checks']['horizontal_distance'])

    def test_south_visibility_obstruction(self):
        positions = [(x, 0) for x in range(6)]
        positions += [(5, 1)] + [(x, 1) for x in range(4, -1, -1)]
        positions += [(0, 2)] + [(x, 2) for x in range(1, 6)]
        s, path = self.make_path(positions)
        r = check_lemma58_pair(s, path, 1, len(path) - 2,
                              FlippedLZone(1, 4), ell2=1, relaxed_l=True)
        self.assertTrue(r['checks']['horizontal_distance'])
        self.assertTrue(r['checks']['direction_of_displacement'])
        self.assertTrue(r['checks']['same_positive_glue_type'])
        self.assertTrue(r['checks']['vertical_distance'])
        self.assertFalse(r['checks']['both_south_visible_east_edges'])
        self.assertEqual(r['status'], 'NO')

    def test_vertical_distance_inclusive_boundary(self):
        for height, expected in [(3, True), (4, False)]:
            positions = [(0, 0), (1, 0), (2, 0)]
            positions += [(2, y) for y in range(1, height + 1)]
            positions += [(3, height), (4, height), (5, height)]
            s, path = self.make_path(positions)
            r = check_lemma58_pair(s, path, 1, len(path) - 2,
                                  FlippedLZone(1, 4), ell2=1, relaxed_l=True)
            self.assertEqual(r['checks']['vertical_distance'], expected)
            self.assertTrue(r['checks']['both_south_visible_east_edges'])
            self.assertEqual(r['status'], 'YES' if expected else 'NO')

    def test_glue_types_must_match(self):
        s = PhysicalSystem(2, {'a': 1, 'b': 1},
                           {'T': ['a'] * 4, 'B': ['a', 'b', 'a', 'a'],
                            'C': ['a', 'a', 'a', 'b']}, {(0, 0): 'T'})
        path = [((x, 0), 'B' if x == 4 else 'C' if x == 5 else 'T')
                for x in range(6)]
        r = check_lemma58_pair(s, path, 1, 4, FlippedLZone(1, 4), ell2=1)
        self.assertFalse(r['checks']['same_positive_glue_type'])
        self.assertEqual(r['status'], 'NO')

    def test_pair_requires_legal_path(self):
        s, path = self.make_path([(x, 0) for x in range(6)])
        path[2] = ((20, 20), 'T')
        with self.assertRaises(ValueError):
            check_lemma58_pair(s, path, 1, 4, FlippedLZone(1, 4), ell2=1)


if __name__ == '__main__':
    unittest.main()
