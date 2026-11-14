"""O7 regressions distinguish raw near misses from coherent premise admission."""
import unittest
from _support import ROOT
from sim.core import PhysicalSystem
from sim.mw17 import o7_stem as o, premises


class O7Stem(unittest.TestCase):
    def test_receiver_uses_full_profile_not_sender_glue(self):
        s=PhysicalSystem(2,{'a':1,'b':1},
            {'T':[None,'a',None,'a'],'U':['b','a',None,'a'],
             'alias':[None,'a',None,'a']},{(0,0):'T'})
        path=[((i,0),t) for i,t in enumerate(['T','T','T','U'])]
        pair={'i':0,'j':2}
        self.assertFalse(premises.receiver_profiles_match(s,path,pair))
        path[-1]=((3,0),'alias')
        self.assertTrue(premises.receiver_profiles_match(s,path,pair))
        self.assertFalse(premises.receiver_profiles_match(s,path,{'i':-1,'j':2}))

    def test_raw_stop_and_coherent_liveness_failure(self):
        d=o.swapped_description();raw=o.measure(d,[2,0,0,0,0,0])
        pair=next(p for p in raw['all_carrier_pairs'] if p['K_item_pos']==0 and p['H_item_pos']==1)
        self.assertEqual((pair['b'],pair['mu_H']),(65,65))
        self.assertTrue(o.literal_stem_predicate(pair))
        self.assertEqual(o.class_count(raw),0)
        coherent=o.run_design(d,'test')
        self.assertEqual(coherent['receiver_coherent_assignment'],[0,0,None,None,None,None])
        self.assertEqual(coherent['measurement']['printed_schedule']['stages'][1]['action'],'SKIP')
        self.assertEqual(coherent['premises']['pair']['status'],'HOLDS')
        self.assertEqual(coherent['premises']['pair']['extra_restrictions'],[])

    def test_full_six_native_receiver_repair(self):
        r=o.run_design(o.receiver_glue_graft(),'graft')
        self.assertEqual(len(r['measurement']['actual_order']),6)
        for key in ('zone','complete-H','pair','E-construction','seed','order'):
            self.assertEqual(r['premises'][key]['status'],'HOLDS',key)
        self.assertEqual([x['receiver_valid_domain_size'] for x in r['receiver_table']],[1,1,1,1,4,2])
        self.assertEqual(o.class_count(r),0)

    def test_different_roots_do_not_imply_different_return_suffix(self):
        r=o.run_design(o.prefix_branch(root=True,landing=1),'roots')
        rows=[p for p in o.identity_comparisons(r) if p['different_root']]
        self.assertTrue(rows)
        self.assertTrue(all(p['returns_differ'] for p in rows))
        self.assertFalse(any(p['return_suffix_after_cutoff_differs'] for p in rows))
        self.assertFalse(any(o.literal_stem_predicate(p) for p in r['all_carrier_pairs']))

    def test_T_min_uses_spatial_columns_not_edge_indices(self):
        H=[((10,0),'T'),((11,0),'T'),((2,0),'T'),((3,0),'T'),((9,0),'T'),((10,0),'T')]
        self.assertLess(o.pair_columns(H,{'i':0,'j':2}),o.pair_columns(H,{'i':0,'j':4}))

if __name__=='__main__': unittest.main()
