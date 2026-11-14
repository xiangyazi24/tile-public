"""Literal copy arithmetic and the exact conditional P4 obstruction only."""
import copy
import json
import unittest
from _support import ROOT
from sim.mw17 import exterior_preflight_zt2 as pre
from sim.mw17.east_preflight_zs2 import expand


class ExteriorPreflight(unittest.TestCase):
    def case(self):return json.loads((ROOT/'sim/fixtures/hosts/exterior_copy_12_zt2.json').read_text())

    def test_first_copy_target_six_before_displayed_repeat_thirteen(self):
        result=pre.preflight(self.case())
        self.assertEqual(result['target_copy_offsets'],[6]);self.assertEqual(result['first_copy'][5]['position'],(56,-2))
        self.assertEqual(result['first_displayed_P3_stop'],{'copy_offset':13,'position':(60,1),'first_index':31,'owner_class':'DISPLAYED_NATIVE_PERIOD','included':False})
        self.assertEqual(len(result['first_copy']),12);self.assertTrue(result['copy_inside_source_low_band'])
        self.assertEqual(result['local_source_and_cutoff_ray_hits'],{'source':[],'cutoff':[]})
        self.assertEqual(result['whole_original_first_height']['current'],'UNSUPPLIED')

    def test_old_P4_forces_prior_retained_owner_at_current_native_source(self):
        result=pre.preflight(self.case());ancestry=result['ancestry']
        self.assertEqual(result['status'],'UNREALIZABLE_REQUIRED_PREMISES')
        self.assertEqual(ancestry['forced_old_F_preimage'],(44,-2));self.assertEqual(ancestry['current_native_offsets_at_preimage'],[6])
        self.assertTrue(all(ancestry['checks'].values()))
        self.assertIsNone(result['aligned_indices']['k_P'])

    def test_ancestry_does_not_exclude_other_leaves_or_different_displacements(self):
        case=self.case();positions=expand(case['current_period_waypoints'])
        for key in ('required_old_P4','required_target_after_old_cutoff','required_current_compatible_with_old_F'):
            changed=copy.deepcopy(case);changed[key]=False
            self.assertEqual(pre.ancestry_obstruction(changed,positions)['status'],'NOT_EXCLUDED_BY_THIS_LEMMA')
        changed=copy.deepcopy(case);changed['old_edges'][1]=[[17,6],[18,6]]
        self.assertEqual(pre.ancestry_obstruction(changed,positions)['status'],'NOT_EXCLUDED_BY_THIS_LEMMA')


if __name__=='__main__':unittest.main()
