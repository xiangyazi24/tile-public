"""Fixed compiler/index/owner distinctions, without Lemma5.10 calls."""
import json
import unittest
from _support import ROOT
from sim.mw17 import engine,hosts,shift4_zs,postfork_zt as zt


class PostforkAttempts(unittest.TestCase):
    def load(self):
        folder=ROOT/'sim/fixtures/hosts'
        return json.loads((folder/'shift4_postfork_zs.json').read_text()),json.loads((folder/'postfork_attempts_zt.json').read_text())

    def test_control_exact_and_changed_displacement_is_not_same_delta(self):
        base,spec=self.load();self.assertEqual(zt.build(base,spec['attempts'][0]),base)
        changed=zt.build(base,spec['attempts'][1]);self.assertEqual(changed['designated_pairs']['current']['delta'],[7,1])
        self.assertEqual(changed['paths']['O'],base['paths']['O'])
        S=shift4_zs.system(changed)
        for word in changed['paths'].values():self.assertEqual(hosts.native_validation(S,hosts._word(word))['status'],'MATCH')
        P=hosts._word(changed['paths']['P']);pair=changed['designated_pairs']['current']
        self.assertEqual(P[pair['i']][0],(10,-3));self.assertEqual(P[pair['j']][0],(17,-2))

    def test_geometric_difference_does_not_turn_a_type_fork_into_geometry(self):
        S=engine.System('alignment',{'A':[None,'g',None,'g'],'B':['v','g',None,'g']},{(0,0):'A'},20,3,box=(0,10,-2,20))
        P=[((1,0),'A'),((2,0),'A'),((3,0),'B'),((4,0),'A')]
        F=[((1,0),'A'),((2,0),'A'),((3,0),'A'),((3,1),'B')]
        value=zt.aligned(S,P,F)
        self.assertEqual(value['first_fulltype_difference'],[2,2]);self.assertEqual(value['delta'],3)

    def test_old_owner_cannot_stop_fresh_pump_but_is_reported_separately(self):
        S=engine.System('pump',{'A':[None,'g',None,'g'],'B':['v','g',None,'g']},{(0,0):'A'},20,3,box=(0,5,-1,20))
        P=[((1,0),'A'),((2,0),'A'),((3,0),'A')]
        row=zt.pump_stop(S,P,{'i':0,'j':1},[((3,0),'B'),((6,0),'B')])
        self.assertEqual(row['kind'],'ESCAPE');self.assertEqual(row['proposal'][0],(6,0))
        self.assertEqual(row['old_F_indices'],[1]);self.assertEqual(row['old_F_fulltype_agreements'],[])
        self.assertIn(((3,0),'A'),row['word'])

    def test_actual_cutoff_membership_and_unknown_are_not_tested_j_completion(self):
        P=[((n,0),'A') for n in range(6)]
        self.assertEqual(zt.interval_membership(P,(4,0),3,3)['relations'],[{'index':4,'relation':'AFTER'}])
        self.assertEqual(zt.interval_membership(P,(4,0),3,5)['relations'],[{'index':4,'relation':'INSIDE'}])
        self.assertIsNone(zt.interval_membership(P,(4,0),3,None)['relations'])
        self.assertEqual(zt.aggregate_status([{'status':'UNKNOWN_CURRENT_CALL_CAP'}],1),'UNKNOWN_INCOMPLETE_ATTEMPTS')

    def test_early_source_recipe_keeps_typed_port_constraints_and_native_repeat(self):
        base,spec=self.load();case=zt.build(base,spec['attempts'][4]);S=shift4_zs.system(case)
        O,P=(hosts._word(case['paths'][k]) for k in ('O','P'));pair=case['designated_pairs']['current']
        for current,old in (((7,-1),(1,-1)),((8,-1),(2,-1)),((9,-1),(3,-1)),((12,-1),(6,-1))):
            self.assertEqual(next(t for p,t in P if p==current),next(t for p,t in O if p==old))
        self.assertEqual(pair['delta'],[7,0]);self.assertEqual(sum(p==(7,-2) for p,t in P),2)
        self.assertFalse(hosts.native_validation(S,P)['checks']['simple'])


if __name__=='__main__':unittest.main()
