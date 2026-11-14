"""Partial geometry cannot certify the missing full current period."""
import json
import unittest
from _support import ROOT
from sim.mw17 import preell_preflight_zu3 as pre


class PreellPreflight(unittest.TestCase):
    def result(self):return pre.preflight(json.loads((ROOT/'sim/fixtures/hosts/preell_constraints_zu3.json').read_text()))

    def test_old_given_route_simple_and_lowest_selected_edge(self):
        r=self.result();self.assertTrue(r['old_route_simple']);self.assertTrue(r['selected_edge_matches_given_route'])
        self.assertEqual([x['height'] for x in r['old_given_route_ell_crossings']],[6,5,0])
        self.assertTrue(r['old_target_before_given_selected_edge']);self.assertEqual(r['local_old_prefix_ray_hits'],{'old_source':[],'old_cutoff':[]})

    def test_only_six_requests_determined_and_target_is_sixth(self):
        r=self.result();self.assertEqual(len(r['determined_first_copy']),6)
        self.assertEqual(r['determined_first_copy'][-1],{'offset':6,'position':(56,-2)})
        self.assertEqual(r['first_given_old_route_contact']['copy_offset'],6)
        self.assertIsNone(r['not_inherited_from_383']['period_length']);self.assertIsNone(r['not_inherited_from_383']['offset13_stop'])

    def test_full_firstheight_calls_and_compatibility_are_not_paid_by_partial_route(self):
        r=self.result();self.assertEqual(r['status'],'UNSUPPLIED_COMPLETE_CALL_INTERFACE')
        self.assertEqual(r['full_first_height'],{'old':'UNSUPPLIED','current':'UNSUPPLIED'})
        self.assertEqual(r['native_stem_contacts_with_given_old_route'],[])
        self.assertEqual(len(r['six_fields']['old']),6);self.assertEqual(len(r['six_fields']['current']),6)
        self.assertTrue(all(v=='UNSUPPLIED' for v in r['combined_required_provenance'].values()))
        self.assertIsNone(r['postfork_indices']['k_P'])


if __name__=='__main__':unittest.main()
