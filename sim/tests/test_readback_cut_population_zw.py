"""Metadata preservation checks; no simulation is imported."""
import unittest
from _support import ROOT
from sim.tools import readback_cut_population_zw as R


class RecoveryPreservation(unittest.TestCase):
    def test_only_declared_recovery_rows_may_change(self):
        prior={'recovered':'old-digest','capped':'preserved-cap-digest'}
        current={'recovered':'new-digest','capped':'preserved-cap-digest'}
        self.assertEqual(R.verify_preservation(prior,current,{'recovered'},1),['capped'])
        current['capped']='changed-cap-digest'
        with self.assertRaisesRegex(ValueError,'outside recovery subset'):
            R.verify_preservation(prior,current,{'recovered'},1)

    def test_domain_and_reused_count_are_checked(self):
        with self.assertRaisesRegex(ValueError,'domain mismatch'):
            R.verify_preservation({'a':'x'},{'b':'x'},set(),1)
        with self.assertRaisesRegex(ValueError,'domain mismatch'):
            R.verify_preservation({'a':'x'},{'a':'x'},{'absent'},0)
        with self.assertRaisesRegex(ValueError,'count mismatch'):
            R.verify_preservation({'a':'x'},{'a':'x'},set(),0)
