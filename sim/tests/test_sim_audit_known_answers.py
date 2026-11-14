"""Hand-answer regressions after the printed-schedule and confinement repairs."""
import unittest
from _support import ROOT
from sim.mw17 import sim_audit_known_answers as ka


class KnownAnswers(unittest.TestCase):
    def test_all_natives_pairs_and_ten_nonempty_p4_calls(self):
        rows = ka.compare()
        self.assertEqual([len(r['H']) for r in rows], [1, 1, 7])
        self.assertEqual(len(rows[2]['enclosures']), 10)

    def test_empty_pair_summary_is_not_a_blocking_certificate(self):
        row = ka.compare()[0]
        self.assertEqual(row['compatible_native_numbers_after_records'], [1])
        self.assertIn('UNAVAILABLE', row['outcome'])

    def test_first_h_census_is_not_global_no_escape(self):
        row = ka.compare()[1]
        self.assertFalse(row['reported_globally_confined'])
        self.assertEqual(row['first_h_escape_count'], 0)
        self.assertIsNotNone(row['whole_assembly_closure']['first_outside'])
        self.assertEqual(row['physical_escape_witness'][-1], ((1, 3), 'D'))

    def test_nonempty_enclosures_block_all_seven_natives(self):
        row = ka.compare()[2]
        self.assertEqual(row['compatible_native_numbers_after_records'], [])
        self.assertIn('UNAVAILABLE', row['outcome'])


if __name__ == '__main__':
    unittest.main()
