"""Cheap replay and cap semantics for the historical Z2 measurement runner."""
import json
from pathlib import Path
import tempfile
import unittest
from _support import ROOT
from sim.core.physical import from_description
from sim.mw17.frozen_adapter import convert_frozen
from sim.mw17.zone_admission import FlippedLZone
from sim.mw17.zone_measurements import admitted_rows, first_exit, measure, word


def source_data():
    return {'case': 'south', 'frame': {'m': 1, 'h': 3, 'ell_x2': 3,
            'xmin': -5, 'xmax': 5, 'ymin': -5, 'ymax': None},
            'seed': [{'pos': [0, 0], 'tile': 'seed'}],
            'type_order': ['seed', 'a', 'b', 'c'],
            'tiles': {'seed': {'S': 'g0'}, 'a': {'N': 'g0', 'S': 'g1'},
                      'b': {'N': 'g1', 'S': 'g2'}, 'c': {'N': 'g2'}}}


class ZoneMeasurementsTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / 'a0000.json'
        self.report = self.root / 'report.json'
        self.source.write_text(json.dumps(source_data()))
        self.report.write_text(json.dumps({'row': {'tag': 'a0000', 'O': 'N0', 'H': 'N0',
            'admitted': True, 'calibration': True},
            'paths': {'N0': [[0, -1, 'a'], [0, -2, 'b'], [0, -3, 'c']]}}))

    def test_first_exit_requires_physical_legality(self):
        system = from_description(convert_frozen(source_data()).physical)
        trace = word([[0, -1, 'a'], [0, -2, 'b'], [0, -3, 'c']])
        r = first_exit(system, trace, FlippedLZone(1, 40), path_name='N0')
        self.assertEqual(r['index_zero_based_birth'], 1)
        self.assertEqual(r['placement'], [[0, -2], 'b'])
        trace[0] = ((0, -1), 'c')
        with self.assertRaises(ValueError):
            first_exit(system, trace, FlippedLZone(1, 40), path_name='N0')

    def test_supplied_escape_is_no_with_independent_unknown_closure(self):
        r = measure(self.source, self.report,
                    closure_caps={'states_cap': 1, 'edges_cap': 1, 'seconds': 1})
        self.assertEqual(r['status'], 'NO')
        self.assertEqual(r['reference_closure']['closure_status'], 'UNKNOWN')
        self.assertEqual(r['reference_closure']['cap_reason'], 'states_cap')
        self.assertEqual(r['all_N_escape']['status'], 'NO')
        self.assertEqual(r['zone']['N'], 40)
        self.assertFalse(r['frame']['h_matches'])
        self.assertEqual(r['canonical_physical_aliases']['a'], 'a')
        json.dumps(r)

    def test_wrapper_uses_physical_system_and_keeps_source_hash(self):
        converted = convert_frozen(source_data())
        wrapped = self.root / 'converted.json'
        wrapped.write_text(json.dumps({'physical': converted.physical,
            'legacy': converted.legacy, 'provenance': converted.provenance}))
        a, b = measure(self.source, self.report), measure(wrapped, self.report)
        self.assertEqual(a['semantic_sha256'], b['semantic_sha256'])
        self.assertNotEqual(a['source_sha256'], b['source_sha256'])
        self.assertEqual(b['reference_closure']['cap_reason'], 'states_cap')
        self.assertEqual(b['status'], 'NO')

    def test_admissions_do_not_use_geometry_class_as_filter(self):
        rows = [{'tag': 'a0', 'admitted': True, 'geometry_class': False},
                {'tag': 'a1', 'admitted': False, 'geometry_class': True}]
        (self.root / 'attempts.jsonl').write_text('\n'.join(map(json.dumps, rows)))
        self.assertEqual([r['tag'] for r in admitted_rows(self.root)], ['a0'])


if __name__ == '__main__':
    unittest.main()
