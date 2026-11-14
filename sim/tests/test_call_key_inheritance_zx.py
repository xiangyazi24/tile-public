import json
import unittest
from _support import ROOT
from sim.mw17 import call_key_inheritance_zx as A,win_seed_zv as W,cut_population_zw as Z,observe
import test_rep_visibility as V


class CallKeyInheritance(unittest.TestCase):
    def test_frozen_I3_actual_positive_key_increase_and_lost_pair(self):
        raw=Z.normalize(json.loads((ROOT/'sim/fixtures/hosts/win-seed-zW-I3.json').read_text()))
        S,H,c,cs,_=W.unpack(raw)
        ranks,_=Z.I.printed_ranks(S,Z.rank_census_view(Z.raw_census(raw),H))
        result=A.inherited_rows(S,H,c,cs,ranks)
        self.assertEqual(result['status'],'MEASURED')
        positives=[r for r in result['rows'] if r['key_increase_instance']]
        self.assertEqual([(r['W'],r['Q'],r['s'],r['kQ_minus_kW']) for r in positives],[(1,2,112,12),(0,2,112,12)])
        self.assertTrue(all(r['W_original_native_pair']['actual_REP'] for r in positives))
        self.assertTrue(all(not r['Q_inherited_pair']['actual_REP'] for r in positives))
        self.assertTrue(all(not r['E_prefix_contains_i_j_receivers'] for r in positives))
        self.assertTrue(all(not r['native_pair_transfer']['all_positioned_full_endpoints_equal'] for r in positives))
        self.assertEqual(result['bins']['s_ge_jW']['pairs'],2)
        cap=A.inherited_rows(S,H,c,cs,ranks,pairs_cap=1)
        self.assertEqual(cap['status'],'UNKNOWN_CAP')
        self.assertEqual(cap['pair_count'],1)

    def test_diagnostics_match_existing_visibility_observer(self):
        V.RepVisibility.setUpClass();T=V.RepVisibility
        detail=A.pair_detail(T.S,T.P,2,7)
        exact=observe.inspect_rep_visibility(T.S,T.O,T.P,{'i':2,'j':7},Z.I.engine.ell_glue(T.O,1),internal_computation=True)['paths']['P']
        self.assertEqual(detail['actual_REP'],exact['actual_REP'])
        self.assertFalse(detail['actual_REP'])
        for name in ('i','j'):
            self.assertEqual(detail['edges'][name]['visible'],exact['edges'][name]['whole_path_visible'])
            self.assertEqual(detail['edges'][name]['hiding_edges'],exact['edges'][name]['whole_path_ray_blockers'])
        self.assertEqual(detail['horizontal_metric'],exact['horizontal_bound'])
        self.assertEqual(detail['vertical_metric'],exact['vertical_bound'])
        old=A.pair_detail(T.S,T.O,2,7)
        transfer=A.native_transfer(T.S,T.O,T.P,2,7,old,detail)
        self.assertTrue(transfer['all_positioned_full_endpoints_equal'])
        self.assertTrue(transfer['selected_ell_sign_equal'])

    def test_j_tile_boundary_does_not_include_receiver(self):
        S=type('S',(),{'types':{'T':{d:None for d in 'NESW'}}})()
        E=[((n,0),'T') for n in range(5)]
        Q=E[:4]+[((3,1),'T')]
        self.assertEqual(A.maximal_prefix(S,E,Q),3)
        self.assertEqual(A.maximal_prefix(S,E,E),4)
