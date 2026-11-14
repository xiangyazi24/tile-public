"""Small certificates for the temperature-one position/type relaxation."""
import unittest
from _support import ROOT
from sim.core import PhysicalSystem, validate_trace
from sim.mw17.zone_admission import FlippedLZone, check_relaxed_zone_admission, check_simple_path_zone_admission


class RelaxedZoneAdmission(unittest.TestCase):
    def test_separate_simple_path_certificate_resolves_spurious_walk(self):
        s = self.spurious_system()
        zone = lambda p: p != (1, -1)
        self.assertEqual(check_relaxed_zone_admission(s, zone)['status'], 'UNKNOWN')
        r = check_simple_path_zone_admission(s, zone)
        self.assertEqual(r['status'], 'YES')
        self.assertEqual(r['certificate']['kind'], 'finite_complete_simple_seed_path_trie')
        self.assertEqual(r['closure']['expanded'], r['closure']['states'])
        self.assertEqual(check_simple_path_zone_admission(s, zone, path_states_cap=1)['status'], 'UNKNOWN')
        self.assertEqual(check_simple_path_zone_admission(s, zone, seconds=0)['status'], 'UNKNOWN')

    def test_simple_path_real_escape_and_multiseed(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': [None, None, 'a', None],
                          'D': ['a', None, 'a', None]}, {(0, 0): 'S'})
        r = check_simple_path_zone_admission(s, FlippedLZone(1, 4))
        self.assertEqual(r['status'], 'NO')
        self.assertEqual(validate_trace(s, r['first_exit']['legal_trace'])['status'], 'MATCH')
        s = PhysicalSystem(2, {'a': 1, 'b': 1}, {
            'S': [None, 'a', None, None], 'End': ['b', None, None, 'a'],
            'Top': [None, None, 'b', None]}, {(0, 0): 'S', (1, 0): 'End'})
        r = check_simple_path_zone_admission(s, lambda p: p in {(0, 0), (1, 0), (1, 1)})
        self.assertEqual(r['status'], 'YES')
        self.assertEqual(sum(row['parent'] is None for row in r['certificate']['records']), 2)

    def test_finite_certificate(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': [None, 'a', None, None],
                          'End': [None, None, None, 'a']}, {(0, 0): 'S'})
        r = check_relaxed_zone_admission(s, FlippedLZone(1, 4))
        self.assertEqual(r['status'], 'YES')
        self.assertEqual(r['closure']['status'], 'COMPLETE')
        self.assertEqual(set(r['certificate']['states']), {((0, 0), 'S'), ((1, 0), 'End')})
        self.assertTrue(r['certificate']['queue_exhausted'])

    def test_real_escape_is_replayed(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': [None, None, 'a', None],
                          'D': ['a', None, 'a', None]}, {(0, 0): 'S'})
        r = check_relaxed_zone_admission(s, FlippedLZone(1, 4))
        self.assertEqual(r['status'], 'NO')
        self.assertEqual(r['first_exit']['placement'], ((0, -2), 'D'))
        self.assertEqual(validate_trace(s, r['first_exit']['legal_trace'])['status'], 'MATCH')

    def spurious_system(self):
        # Only the seed-rooted prefix can physically grow. E would replace A.
        return PhysicalSystem(2, dict.fromkeys('abcdef', 1), {
            'S': [None, 'a', None, None],
            'A': [None, 'b', None, 'a'],
            'B': ['c', None, None, 'b'],
            'C': [None, None, 'c', 'd'],
            'D': [None, 'd', 'e', None],
            'E': ['e', None, 'f', None],
            'F': ['f', None, None, None]}, {(0, 0): 'S'})

    def test_spurious_different_tile_at_revisited_coordinate(self):
        r = check_relaxed_zone_admission(self.spurious_system(), lambda p: p != (1, -1))
        self.assertEqual(r['status'], 'UNKNOWN')
        self.assertTrue(r['relaxed_exit']['spurious'])
        walk = r['relaxed_exit']['walk']
        self.assertIn(((1, 0), 'A'), walk)
        self.assertIn(((1, 0), 'E'), walk)
        self.assertTrue(r['path_search']['exhausted'])
        self.assertIsNone(r['first_exit'])

    def test_relaxed_seed_replacement_never_becomes_legal_escape(self):
        s = PhysicalSystem(2, dict.fromkeys('abcde', 1), {
            'S': [None, 'a', None, None], 'A': ['b', None, None, 'a'],
            'B': [None, None, 'b', 'c'], 'C': [None, 'c', 'd', None],
            'D': ['d', None, None, 'e'], 'F': [None, 'e', None, None]},
            {(0, 0): 'S'})
        r = check_relaxed_zone_admission(s, lambda p: p != (-1, 0))
        self.assertEqual(r['status'], 'UNKNOWN')
        self.assertEqual(r['relaxed_exit']['collisions'], [{
            'walk_index': 4, 'position': (0, 0), 'existing_type': 'S',
            'requested_type': 'D', 'immutable_seed': True}])
        self.assertIsNone(r['first_exit'])

    def test_cap_and_infinite_arm_are_unknown(self):
        s = PhysicalSystem(2, {'a': 1}, {'S': ['a', None, None, None],
                          'U': ['a', None, 'a', None]}, {(4, 0): 'S'})
        for caps, reason in [({'states_cap': 8}, 'states_cap'), ({'seconds': 0}, 'seconds')]:
            r = check_relaxed_zone_admission(s, FlippedLZone(1, 4), **caps)
            self.assertEqual(r['status'], 'UNKNOWN')
            self.assertEqual(r['closure']['cap_reason'], reason)
            self.assertIsNone(r['certificate'])
        r = check_relaxed_zone_admission(self.spurious_system(), lambda p: p != (1, -1),
                                         path_states_cap=1)
        self.assertEqual(r['status'], 'UNKNOWN')
        self.assertEqual(r['path_search']['cap_reason'], 'path_states_cap')

    def test_multiseed_immutable_and_all_roots(self):
        s = PhysicalSystem(2, {'a': 1, 'b': 1}, {
            'S': [None, 'a', None, None], 'End': ['b', None, None, 'a'],
            'Top': [None, None, 'b', None],
            'Wrong': [None, None, None, 'a']}, {(0, 0): 'S', (1, 0): 'End'})
        r = check_relaxed_zone_admission(s, lambda p: p in {(0, 0), (1, 0), (1, 1)})
        self.assertEqual(r['status'], 'YES')
        states = r['certificate']['states']
        self.assertIn(((1, 1), 'Top'), states)
        # Occupancy is relaxed even at seed sites; real replay keeps the seed.
        self.assertIn(((1, 0), 'Wrong'), states)
        escaped = check_relaxed_zone_admission(s, lambda p: p == (0, 0))
        self.assertEqual(escaped['status'], 'NO')
        self.assertEqual(escaped['first_exit']['legal_trace'], [])

    def test_temperature_two_not_certified(self):
        s = PhysicalSystem(2, {}, {'S': [None] * 4}, {(0, 0): 'S'}, temperature=2)
        r = check_relaxed_zone_admission(s, lambda p: True)
        self.assertEqual(r['status'], 'UNKNOWN')
        self.assertEqual(r['closure']['cap_reason'], 'unsupported_temperature')

    def test_mismatching_other_seed_neighbor_does_not_forbid_birth(self):
        s = PhysicalSystem(2, {'a': 1, 'b': 1, 'c': 1}, {
            'S': ['b', 'a', None, None], 'L': [None, 'b', 'b', None],
            'R': [None, None, 'c', 'b'], 'T': ['a', None, None, 'a']},
            {(0, 0): 'S', (0, 1): 'L', (1, 1): 'R'})
        r = check_relaxed_zone_admission(s, lambda p: p != (1, 0))
        self.assertEqual(r['status'], 'NO')
        self.assertEqual(validate_trace(s, r['first_exit']['legal_trace'])['status'], 'MATCH')


if __name__ == '__main__':
    unittest.main()
