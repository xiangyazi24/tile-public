"""Literal-index whole-path REP visibility; no stage admission fixtures."""
import json
import unittest
from _support import ROOT
from sim.mw17 import hosts,engine,observe,harness


class RepVisibility(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        old=[(0,0),(1,0),(2,0),(3,0),(3,1),(4,1),(5,1),(5,0),(6,0)]+[(6,y) for y in range(1,6)]
        current=old[:9]+[(7,0)]+[(x,-1) for x in range(7,0,-1)]+[(x,-2) for x in range(1,9)]+[(8,y) for y in range(-1,6)]
        coords=list(dict.fromkeys([(0,-1)]+old+current));names={p:'T'+str(n) for n,p in enumerate(coords)}
        rows={t:[None]*4 for t in names.values()};edges={}
        for path in ([(0,-1)]+old,[(0,-1)]+current):
            for a,b in zip(path,path[1:]):
                d='NESW'.index(engine.heading(a,b));key=(a,b)
                label='repeated' if key in (((2,0),(3,0)),((5,0),(6,0))) else edges.setdefault(key,'g'+str(len(edges)))
                rows[names[a]][d]=label;rows[names[b]][(d+2)%4]=label
        cls.S=engine.System('visibility-local',rows,{(0,-1):names[(0,-1)]},5,1,box=(-2,9,-3,5),m=1)
        cls.O=[(p,names[p]) for p in old];cls.P=[(p,names[p]) for p in current]

    def test_later_edge_hides_ray_after_shared_segment(self):
        r=observe.inspect_rep_visibility(self.S,self.O,self.P,{'i':2,'j':7},engine.ell_glue(self.O,1),internal_computation=True)
        self.assertTrue(r['paths']['O']['actual_REP']);self.assertFalse(r['paths']['P']['actual_REP'])
        self.assertTrue(r['visibility_only_failure']);self.assertTrue(r['agreement']['agrees_through_j_plus_one'])
        self.assertEqual(r['first_full_disagreement_index'],9)
        hit=r['first_hiding_edge'];self.assertEqual(hit['edge_index'],11)
        self.assertEqual(hit['which_rays'],['j']);self.assertEqual(hit['relation_to_first_full_disagreement'],'AFTER')
        self.assertEqual(r['paths']['P']['edges']['j']['whole_path_ray_blockers'][0],11)
        low=r['lowest_hiding_edge']
        self.assertEqual((low['edge_index'],low['height']),(18,-2))
        self.assertEqual(low['endpoints'],self.P[18:20])
        self.assertEqual(low['which_rays'],['i']);self.assertTrue(low['whole_current_path_visible'])
        self.assertEqual(r['lowest_hiding_edges_by_ray']['j']['edge_index'],21)
        self.assertEqual(r['lowest_hiding_edges_by_ray']['j']['height'],-2)
        self.assertFalse(low['shared_geometric_edge']);self.assertFalse(low['shared_positioned_fulltype_edge'])
        self.assertEqual(low['geometric_directed_edge_indices_on_O'],[])
        self.assertEqual(low['relation_to_selected_ell'],'AFTER')
        self.assertEqual(low['relation_to_first_full_disagreement'],'AFTER')
        self.assertFalse(low['in_low_band']);self.assertIsNone(low['pre_tower_x'])

    def test_alias_fullrows_and_malformed_indices(self):
        self.assertEqual(observe.inspect_rep_visibility(self.S,self.O,self.P,{'i':-1,'j':7},{},internal_computation=True)['status'],'UNSUPPLIED')
        rows={t:tuple(r[d] for d in 'NESW') for t,r in self.S.types.items()};rows['ALIAS']=rows[self.O[3][1]]
        S=engine.System('alias-local',rows,self.S.seed,5,1,box=self.S.box,m=1)
        P=list(self.O);P[3]=(P[3][0],'ALIAS')
        r=observe.inspect_rep_visibility(S,self.O,P,{'i':2,'j':7},engine.ell_glue(self.O,1),internal_computation=True)
        self.assertTrue(r['agreement']['agrees_through_j_plus_one']);self.assertIsNone(r['first_full_disagreement_index'])
        bad=observe.inspect_rep_visibility(S,self.O,P,{'i':999,'j':1000},engine.ell_glue(self.O,1),internal_computation=True)
        self.assertFalse(bad['paths']['O']['edges']['i']['available']);self.assertFalse(bad['paths']['O']['actual_REP'])
        vertical=observe.inspect_rep_visibility(self.S,self.O,self.P,{'i':3,'j':7},engine.ell_glue(self.O,1),internal_computation=True)
        e=vertical['paths']['O']['edges']['i']
        self.assertEqual(e['direction'],'N');self.assertTrue(e['positive_bond'])
        self.assertEqual(e['sender_glue'],e['receiver_glue']);self.assertGreater(e['bond_strength'],0)
        self.assertIsNone(e['sign']);self.assertIsNone(e['whole_path_visible'])
        self.assertEqual(e['whole_path_ray_blockers'],[]);self.assertFalse(e['direction_matches_selected_sign'])
        self.assertFalse(vertical['paths']['O']['actual_REP'])

    def test_double_hook_literal_inherited_pair(self):
        case=json.loads((ROOT/'sim/fixtures/hosts/double_hook_25_321.json').read_text())
        S=harness.from_json(hosts._description(case));words=case['displayed_first_h_words']
        O=hosts._word(words['old']);P=hosts._word(words['current'])
        r=observe.inspect_rep_visibility(S,O,P,{'i':192,'j':494},engine.ell_glue(O,S.ell2),internal_computation=True)
        self.assertTrue(r['paths']['O']['actual_REP'])
        self.assertEqual(r['first_full_disagreement_index'],183)
        self.assertFalse(r['agreement']['agrees_through_j_plus_one'])
        self.assertEqual(r['agreement']['selected_edge_indices'],{'O':179,'P':179})
        self.assertEqual(r['lowest_hiding_edge']['edge_index'],496)
        self.assertTrue(r['lowest_hiding_edge']['whole_current_path_visible'])
        self.assertTrue(r['lowest_hiding_edge']['shared_geometric_edge'])
        self.assertFalse(r['lowest_hiding_edge']['shared_positioned_fulltype_edge'])
        self.assertIn(494,r['lowest_hiding_edge']['geometric_undirected_edge_indices_on_O'])
        self.assertIsInstance(r['paths']['P']['actual_REP'],bool)
        self.assertEqual(r['index_policy'],'same literal i/j on each path; no realignment')


if __name__=='__main__':unittest.main()
