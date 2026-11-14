"""Unfiltered windows/printed condition order; no calls or REP catalogs."""
import hashlib
import json
import unittest
from unittest.mock import patch
from _support import ROOT, require_integration_inputs
from sim.mw17 import engine,rep_choice_zo3 as choices,postcut_pairs_zr as report


class PostcutPairs(unittest.TestCase):
    def system(self):
        return engine.System('printed-fields',{'T':['g']*4,'H':['private','g','g','g'],
            'DifferentOut':['g','h','g','g'],'DifferentIn':['g','g','g','h']},
            {(0,0):'T'},20,1,box=(-2,30,-2,21),m=1)

    def cache(self,S,O,indices):
        return {n:report.edge(S,O,n,visibility=True) for n in indices}

    def test_unfiltered_OR_window_and_both_after_are_distinct(self):
        pairs=list(report.candidate_indices(1,4))
        self.assertEqual(len(pairs),sum(range(2,5)))
        self.assertIn((0,4),pairs);self.assertIn((2,4),pairs)
        self.assertNotIn((0,1),pairs)
        self.assertEqual(sum(i>1 for i,j in pairs),3)

    def test_first_failure_order_vertical_edges_and_distance_boundaries(self):
        S=self.system();O=[((x,0),'T') for x in range(12)];cache=self.cache(S,O,range(11));g={'sign':1}
        self.assertEqual(report.first_failure(S,O,0,6,cache,g)[0],1)
        self.assertEqual(report.first_failure(S,O,1,3,cache,g)[0],2)
        self.assertEqual(report.first_failure(S,O,1,4,cache,g)[0],0)
        mixed=[((x,0),'DifferentOut' if x==5 else 'DifferentIn' if x==6 else 'T') for x in range(10)]
        m=self.cache(S,mixed,(1,5));self.assertGreater(m[1]['strength'],0);self.assertGreater(m[5]['strength'],0)
        self.assertEqual(report.first_failure(S,mixed,1,5,m,g)[0],5)
        turn=[((x,0),'T') for x in range(1,6)]+[((5,1),'T')]+[((x,1),'T') for x in range(4,-1,-1)]
        c=self.cache(S,turn,range(len(turn)-1))
        self.assertEqual(report.first_failure(S,turn,4,9,c,g)[0],3)
        with patch.object(engine,'visible',side_effect=AssertionError('vertical edge must not call visible')) as visible:
            vertical=report.edge(S,turn,4,visibility=True)
        self.assertFalse(vertical['whole_path_visible']);visible.assert_not_called()
        upper=[((1,0),'T'),((2,0),'T')]+[((2,y),'T') for y in range(1,5)]+[((x,4),'T') for x in range(3,7)]
        c=self.cache(S,upper,(0,8))
        self.assertEqual(report.first_failure(S,upper,0,8,c,g)[0],6)
        upper3=[((1,0),'T'),((2,0),'T')]+[((2,y),'T') for y in range(1,4)]+[((x,3),'T') for x in range(3,7)]
        c=self.cache(S,upper3,(0,7))
        self.assertEqual(report.first_failure(S,upper3,0,7,c,g)[0],0)

    def test_whole_original_hider_beyond_window_is_retained(self):
        S=self.system();coords=[(x,3) for x in range(1,7)]+[(6,y) for y in (2,1,0,-1)]+[(x,-1) for x in range(5,0,-1)]
        O=[(p,'T') for p in coords];cache=self.cache(S,O,(0,3))
        failed,witness=report.first_failure(S,O,0,3,cache,{'sign':1})
        self.assertEqual(failed,4)
        self.assertIn(13,witness['offending_edges'][0]['whole_path_lower_hiders'])

    def test_cached_first_failure_matches_existing_six_properties_on_actual_host(self):
        S,words,binding=choices.load(ROOT);O=words['O'];g=engine.ell_glue(O,S.ell2)
        pairs=[(0,530),(529,530),(389,519),(437,521),(525,530)]
        cache=self.cache(S,O,{n for pair in pairs for n in pair})
        for i,j in pairs:
            full=choices.six_properties(S,O,{'i':i,'j':j})
            expected=next((n for n,v in enumerate(full['checks'].values(),1) if not v),0)
            self.assertEqual(report.first_failure(S,O,i,j,cache,g)[0],expected)

    def test_tile_geometry_fulltype_and_missing_outgoing_edge_are_separate(self):
        S=self.system();native=[((1,0),'T'),((2,0),'T')];copy=[((1,0),'H'),((2,0),'T')]
        tile=report.tile_comparison(S,copy[0],native[0])
        self.assertTrue(tile['position_equal']);self.assertFalse(tile['fulltype_equal'])
        edge=report.edge_comparison(S,report.edge(S,copy,0),report.edge(S,native,0))
        self.assertTrue(edge['directed_geometry_equal']);self.assertFalse(edge['positioned_fulltype_edge_equal'])
        self.assertTrue(edge['sender_glue_equal'])
        self.assertEqual(report.edge_comparison(S,report.edge(S,copy,1),report.edge(S,native,0))['status'],'UNSUPPLIED_EDGE_NOT_PRESENT')

    def test_input_manifest_and_accepted_zq_receipt_contract(self):
        require_integration_inputs('sim/validation/check-zq/manifest.json',
            'sim/validation/check-zq/direct.json',
            reason='Historical run receipt identity check; run outputs are not distributed')
        data=(ROOT/'sim/validation/check-zq/manifest.json').read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(),report.ZQ_MANIFEST_SHA)
        manifest=json.loads(data);relative='sim/validation/check-zq/direct.json';raw=(ROOT/relative).read_bytes()
        self.assertEqual(len(raw),manifest['files'][relative]['bytes'])
        self.assertEqual(hashlib.sha256(raw).hexdigest(),manifest['files'][relative]['sha256'])


if __name__=='__main__':unittest.main()
