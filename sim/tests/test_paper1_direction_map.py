"""F5 golden axis contract; deliberately not a paper1 adapter implementation."""
import json
import unittest
from _support import ROOT
from sim.core import PhysicalSystem, legal_attachments


class Paper1DirectionMap(unittest.TestCase):
    def setUp(self):
        self.fixture = json.loads((ROOT/'sim/fixtures/core/paper1-direction-map.json').read_text())

    def test_declared_six_distinct_label_permutation(self):
        f = self.fixture
        self.assertEqual(f['source_order'], ['xm', 'xp', 'ym', 'yp', 'zm', 'zp'])
        self.assertEqual(f['core_order'], ['+x', '-x', '+y', '-y', '+z', '-z'])
        self.assertEqual(f['core_take_source_indices'], [1, 0, 3, 2, 5, 4])
        self.assertEqual(len(set(f['source_faces'])), 6)
        converted = [f['source_faces'][i] for i in f['core_take_source_indices']]
        self.assertEqual(converted, f['expected_core_faces'])
        self.assertNotEqual(f['source_faces'], f['expected_core_faces'])
        self.assertEqual(f['actual_paper1_adapter_first_fixture'], 'PENDING_PORT')

    def test_core_axis_and_opposite_with_six_receiver_probes(self):
        f = self.fixture
        canonical = [f['source_faces'][i] for i in f['core_take_source_indices']]
        types = {'S': canonical}
        for direction, label in enumerate(f['expected_core_faces']):
            row = [None]*6
            row[f['expected_core_opposite'][direction]] = label
            types['R'+str(direction)] = row
        system = PhysicalSystem(3, {label: 1 for label in canonical}, types, {(0, 0, 0): 'S'})
        self.assertEqual(system.axes, tuple(map(tuple, f['expected_core_axes'])))
        self.assertEqual(system.opposite, tuple(f['expected_core_opposite']))
        expected = {(tuple(axis), 'R'+str(i)) for i, axis in enumerate(f['expected_core_axes'])}
        actual = {(r['position'], r['type']) for r in legal_attachments(system, system.seed)}
        self.assertEqual(actual, expected)
        # Omitting the source-order swap must fail the same golden observation.
        wrong = PhysicalSystem(3, {label: 1 for label in canonical},
                               dict(types, S=f['source_faces']), {(0, 0, 0): 'S'})
        self.assertNotEqual({(r['position'], r['type']) for r in legal_attachments(wrong, wrong.seed)}, expected)


if __name__ == '__main__':
    unittest.main()
