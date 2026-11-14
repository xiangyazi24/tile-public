"""Concrete owner designs must retain every actual owner/interception premise."""
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import n2_local6_owner as M


class N2Local6OwnerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        wanted={'top-unaliased','top-compatible','same-pair','lower-compatible'}
        cls.rows={d['id']:M.measure(d) for d in M.DESIGNS if d['id'] in wanted}

    def test_same_pair_has_actual_earlier_owner_but_blocks_H(self):
        r=self.rows['same-pair']
        self.assertEqual(r['formal_order'],['O','H'])
        self.assertTrue(all(r['receiver_matched'].values()))
        self.assertTrue(r['inventory_P4_audit']['O']['holds'])
        self.assertEqual(r['old_replay']['retained_length'],r['old_replay']['E_length'])
        self.assertTrue(r['fork']['inward'])
        self.assertGreaterEqual(r['fork']['q_K'],r['pairs']['O']['j']+2)
        self.assertFalse(r['H_live'])
        self.assertIsNone(r['b'])
        self.assertIsNotNone(r['mu'])
        self.assertIn('H_live',r['failed_predicates'])

    def test_compatible_top_period_has_concrete_right_family_members(self):
        r=self.rows['top-compatible']
        members=[x for x in r['calls']['O']['Rplus_records'] if x['verdict']=='MEMBER']
        self.assertEqual(len(members),2)
        self.assertEqual({x['candidate_step'] for x in members},{'S'})
        self.assertEqual({x['reference_step'] for x in members},{'E'})
        self.assertNotEqual(r['calls']['O']['leaf'],'P4')
        self.assertIn('old_P4',r['failed_predicates'])

    def test_type_aliases_do_not_hide_liveness_or_inventory_P4_failure(self):
        r=self.rows['top-unaliased']
        self.assertEqual(r['calls']['O']['leaf'],'P4')
        self.assertFalse(r['inventory_P4_audit']['O']['holds'])
        self.assertIsNone(r['checks']['old_P4'])
        self.assertEqual(r['full_P4_status']['O'],'UNKNOWN_SAMPLED_FAMILY_ONLY')
        self.assertEqual(r['fork']['status'],'NON_GEOMETRIC_FORK')
        self.assertFalse(r['H_live'])

    def test_lower_graft_uses_actual_P8a_not_requested_P4(self):
        r=self.rows['lower-compatible']
        self.assertEqual(r['calls']['O']['leaf'],'P8a')
        self.assertFalse(r['checks']['old_P4'])
        self.assertFalse(r['fork_after_O_receiver'])
        self.assertTrue(r['b_le_mu'])
        self.assertFalse(r['H_live'])

    def test_duplicate_owner_stops_before_call_or_replay(self):
        recipe=next(d for d in M.DESIGNS if d['id']=='top-direct-owner-turn')
        with patch.object(M.engine,'lemma_510',side_effect=AssertionError('invalid native must stop')):
            r=M.measure(recipe)
        self.assertEqual(r['failed_predicates'],['native_simplicity'])
        self.assertFalse(r['simplicity']['O']['holds'])
        self.assertEqual(r['simplicity']['O']['position'][1],-3)
        self.assertEqual(r['calls'],{})

    def test_type_count_calibration_and_selected_receiver_are_explicit(self):
        for r in self.rows.values():
            self.assertEqual(r['model']['zone']['N'],10*r['calibration']['U'])
            self.assertEqual(r['model']['generator']['X'],4*r['model']['zone']['N'])
            self.assertTrue(all(r['receiver_matched'].values()))
            self.assertEqual(set(r['selected_is_first_minimum_pair']),{'O','H'})
            self.assertFalse(r['status']=='LOCAL_OWNER_PREMISES_REALIZED')

    def test_literal_paper_calibration_and_explicit_seed_escape(self):
        for r in self.rows.values():
            U=r['calibration']['U'];m=r['model']['m']
            self.assertEqual(r['model']['ell2'],2*U*(3*m+1)+2*m+3)
            self.assertEqual(r['no_escape']['witness_legality'],'MATCH')
            self.assertTrue(r['no_escape']['outside'])
            self.assertFalse(r['no_escape']['holds'])

    def test_selected_minimum_is_membership_not_arbitrary_tie_break(self):
        r=self.rows['top-unaliased']
        self.assertTrue(all(r['selected_is_minimum_pair'].values()))
        self.assertFalse(r['minimum_pairs']['H']['unique'])
        self.assertFalse(r['selected_is_first_minimum_pair']['H'])

    def test_partial_repair_skips_the_already_matched_receiver(self):
        recipe=next(d for d in M.DESIGNS if d['id']=='lower-first-contact-compatible')
        _,_,_,detail=M.construct(recipe)
        self.assertEqual(len(detail['aliases']),2)
        self.assertNotEqual(detail['aliases'][0],detail['aliases'][1])

    def test_whole_inventory_unknown_is_never_a_refutation(self):
        r=self.rows['top-unaliased']
        self.assertIsNone(r['checks']['old_inventory_P4'])
        self.assertIn('old_inventory_P4',r['unmeasured_predicates'])
        self.assertNotIn('old_inventory_P4',r['failed_predicates'])


if __name__=='__main__':unittest.main()
