"""Source-coordinate diagnostics only; no TAS/census/calls are constructed."""
import json
import unittest
from _support import ROOT
from sim.mw17 import east_preflight_zs2 as east


class EastPreflight(unittest.TestCase):
    def case(self):
        return json.loads((ROOT/'sim/fixtures/hosts/east_owner_return_constraints.json').read_text())

    def test_fixed_call_height_and_forced_copy_contact_failures(self):
        r=east.preflight(self.case())
        self.assertEqual(r['old_intended_REP']['first_provable_failed_condition'],2)
        self.assertEqual((r['old_intended_REP']['dx'],r['old_intended_REP']['required_3m']),(4,6))
        h=r['current_height_preflight'];self.assertEqual(h['first_height_in_fixed_segment_position'],(-11,20))
        self.assertTrue(h['height_occurs_before_cutoff']);self.assertFalse(h['proposed_full_current_word_is_H'])
        copy=r['formal_copy_preflight']
        self.assertEqual(copy['first_forced_contact_with_fixed_native_prefix']['position'],(17,6))
        self.assertTrue(copy['forced_contact_before_X'])

    def test_positive_closing_edge_is_not_misreported_as_null_conflict(self):
        r=east.preflight(self.case())
        self.assertTrue(r['X_alternative_closing_edge']['positive_displayed_exception_to_null'])
        self.assertTrue(r['X_alternative_closing_edge']['already_in_fixed_source_prefix'])
        self.assertEqual(set(r['actual_scope_audits'].values()),{'NOT_RUN_UNSUPPLIED_COMPLETE_TAS'})
        self.assertEqual(r['model_status'],'UNSUPPLIED_COMPLETE_TILE_TABLE')


if __name__=='__main__':unittest.main()
