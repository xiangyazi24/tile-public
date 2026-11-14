"""Fixed edge contradiction is conditional on the required native alignment."""
import json
import unittest
from _support import ROOT
from sim.mw17 import offset_preflight_zu2 as pre
from sim.mw17.east_preflight_zs2 import expand


class OffsetPreflight(unittest.TestCase):
    def case(self):return json.loads((ROOT/'sim/fixtures/hosts/offset_constraints_zu2.json').read_text())

    def test_fixed_successor_conflict_strictly_inside_old_period(self):
        out=pre.preflight(self.case());self.assertEqual(out['status'],'UNREALIZABLE_REQUIRED_ALIGNED_ORIGINALS')
        edge=next(r for r in out['OFFSET']['alignment_obstruction']['decisive_edges'] if r['sender']==(43,-2))
        self.assertEqual(edge['old_successor'],(43,-1));self.assertEqual(edge['current_successor'],(44,-2))
        self.assertTrue(edge['strictly_before_old_cutoff']);self.assertEqual(out['OFFSET']['old']['delta'],(13,0))
        self.assertEqual(out['OFFSET']['current']['delta'],(12,0))

    def test_missing_alignment_or_source_order_does_not_refute_unequal_displacements(self):
        raw=self.case()['offset'];old,current=[expand(raw[k]) for k in ('old_period_waypoints','current_period_waypoints')]
        for values in ((False,True,True,True),(True,False,True,True),(True,True,False,True),(True,True,True,False)):
            out=pre.alignment_obstruction(old,current,old_p4=values[0],old_after_ell=values[1],shared_through_old_cutoff=values[2],simple=values[3])
            self.assertEqual(out['status'],'NOT_EXCLUDED_BY_THIS_ALIGNMENT_LEMMA')

    def test_local_copy_and_preell_remain_separate_from_full_calls(self):
        out=pre.preflight(self.case());self.assertEqual(out['OFFSET']['target_copy_offsets'],[6])
        self.assertEqual(out['OFFSET']['current']['first_fixed_segment_contact'],{'offset':13,'position':(60,1),'earlier_index':31,'included':False})
        self.assertEqual(out['PREELL']['status'],'UNSUPPLIED_FULL_PROVENANCE');self.assertEqual(out['PREELL']['target_copy_offsets'],[6])
        self.assertEqual(out['PREELL']['condition_1_old_current'],[True,True])
        self.assertIsNone(out['OFFSET']['actual_ell_and_indices']['k_P'])


if __name__=='__main__':unittest.main()
