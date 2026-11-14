"""Repaired regressions: old false-positive observations must no longer occur."""
import unittest
from sim.mw17.sim_audit_fidelity import after_height_escape, duplicate_profile_conflict


class FidelityControls(unittest.TestCase):
    def test_flipped_l_post_height_escape_disproves_legacy_flag(self):
        r = after_height_escape()
        self.assertEqual(len(r['H']), 1)
        self.assertEqual(r['H'][0]['path'][-1][0], (1, 10))
        self.assertEqual(r['census_exit_count'], 0)
        self.assertTrue(r['legacy_inferred_global'])  # deprecated inference only
        self.assertFalse(r['repaired_global'])
        self.assertEqual(r['full_trace_status'], 'MATCH')
        self.assertEqual(r['global_admission']['status'], 'NO')
        self.assertEqual(r['global_admission']['first_exit']['placement'][0], (0, 10))
        self.assertEqual(r['global_admission']['first_exit']['trace_validation'], 'MATCH')

    def test_legacy_symbolic_alias_false_conflict(self):
        r = duplicate_profile_conflict()
        self.assertTrue(r['same_full_profile'])
        self.assertFalse(r['physical_conflict_expected'])
        self.assertEqual(r['aliases']['B'], 'A')
        self.assertFalse(r['engine_conflict'])


if __name__ == '__main__':
    unittest.main()
