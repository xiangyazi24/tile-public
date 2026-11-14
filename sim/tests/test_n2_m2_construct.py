"""Small structural tests; no population census."""
import json
import unittest
from _support import ROOT
from sim.mw17 import engine, harness
from sim.mw17.n2_m2_construct import load_base, construct, _left_shortcut, source_preconflict_audit
from sim.core import validate_word


class M2ConstructionTests(unittest.TestCase):
    def test_actual_native_route_and_unchanged_seed(self):
        base=load_base()
        d=construct(base,target_x=132,crossing_y=13)
        S=harness.from_json(d)
        word=[(tuple(p),t) for p,t in d['generator']['intended_third_carrier_word']]
        self.assertEqual(validate_word(S.physical_system,((0,11),'seed'),word)['status'],'MATCH')
        self.assertIn((132,-5),[p for p,t in word])
        self.assertEqual(word[-1][0],(212,120))
        self.assertEqual(d['seed'],base['seed'])
        self.assertEqual(len(d['generator']['repeat_edge_indices']),2)
        self.assertIsNone(base['types']['seed'][0])

    def test_all_six_routes_simple(self):
        base=load_base()
        for x in (127,132,137):
            for y in (13,15):
                d=construct(base,target_x=x,crossing_y=y)
                points=[tuple(p) for p,t in d['generator']['intended_third_carrier_word']]
                self.assertEqual(len(points),len(set(points)))

    def test_checked_source_shortcut_and_nonshortcut_control(self):
        S=harness.from_json(load_base())
        H,*_=S.census(cap=30000,stop_on_zone_exit=False)
        items=engine.order_H(S,H)
        O,Y,target=items[0][1],items[1][1],items[3][1]
        pairs,g=engine.rep_pairs(S,O,S.m)
        cert=engine.lemma_510(S,[h['path'] for h in H],O,pairs[0],g)
        self.assertTrue(_left_shortcut(S,Y,target,cert['E'])['holds'])
        self.assertFalse(_left_shortcut(S,target,Y,cert['E'])['holds'])

    def test_targeted_preconflict_sites_already_agree_with_H3(self):
        audit=source_preconflict_audit()
        self.assertTrue(audit['all_11_preconflict_sites_agree_H3'])
        self.assertEqual([r['position'] for r in audit['rows'][:-1]],[(x,-5) for x in range(127,138)])
        self.assertFalse(audit['rows'][-1]['equal_full_type'])


if __name__=='__main__':
    unittest.main()
