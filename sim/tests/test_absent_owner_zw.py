"""Native fixed geometry and residual compatibility checks, no calls."""
import json
import unittest
from _support import ROOT
from sim.mw17 import absent_owner_zw as zw,receiver_offset_zv as zv,shift4_zs,hosts,observe,engine
from sim.core import seed_audit


class AbsentOwnerAttempts(unittest.TestCase):
    def load(self):
        spec=json.loads((ROOT/'sim/fixtures/hosts/absent_owner_zw.json').read_text());base=json.loads((ROOT/'sim/fixtures/hosts/case3-ledger/zu.UNEQUAL-early-source-delta-10-seed-blocker.json').read_text())
        return spec,base

    def test_all_five_native_models_stable_seed_simple_first_height(self):
        spec,base=self.load();self.assertEqual(len(spec['attempts']),5)
        for recipe in spec['attempts']:
            case=zw.fresh_model(spec['fresh'],recipe) if recipe['mode']=='fresh' else zv.build(base,recipe);S=shift4_zs.system(case)
            self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
            for raw in case['paths'].values():
                A=hosts._word(raw);self.assertEqual(hosts.native_validation(S,A)['status'],'MATCH');self.assertEqual(observe._first_h_membership(S,A)['status'],'MATCH')
                self.assertTrue(all(S.inbox(p) for p,t in A))

    def test_branched_seed_has_two_blockers_but_free_later_native_crossing(self):
        spec,base=self.load();case=zw.fresh_model(spec['fresh'],spec['attempts'][3]);S=shift4_zs.system(case)
        self.assertIn((12,0),S.seed);self.assertIn((16,0),S.seed);self.assertNotIn((14,0),S.seed)
        self.assertIn((12,-1),S.seed);self.assertIn((16,-1),S.seed)
        P=hosts._word(case['paths']['P']);self.assertIn((14,0),[p for p,t in P]);self.assertNotIn((11,-1),[p for p,t in P]);self.assertNotIn((12,-1),[p for p,t in P])
        self.assertTrue(all(S.bonds((tuple(a),S.seed[tuple(a)]),(tuple(b),S.seed[tuple(b)])) for a,b in case['seed_edges']))

    def test_P_chronological_conflict_records_free_growth_owner(self):
        S=engine.System('owner',{'A':[None,'g',None,'g'],'B':['v','g',None,'g']},{(0,0):'A'},20,3,box=(0,9,-1,20))
        P=[((1,0),'A'),((2,0),'B')];r=zw.first_P_conflict(S,P,{(1,0):'A',(2,0):'A'},[],{'events':[{'action':'GROW','position':(2,0),'index':7}]})
        self.assertEqual(r['P_index'],1);self.assertEqual(r['current_GROW_request_indices'],[7]);self.assertEqual(r['old_F_indices'],[])


if __name__=='__main__':unittest.main()
