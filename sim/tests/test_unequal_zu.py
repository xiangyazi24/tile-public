"""Declared target/recurrence scope, with no enclosing-call executions."""
import json
import unittest
from _support import ROOT
from sim.mw17 import unequal_zu as zu,postfork_zt as zt,shift4_zs,hosts,engine
from sim.core import seed_audit


class UnequalAttempts(unittest.TestCase):
    def test_every_recipe_is_unequal_and_its_declared_target_has_period_preimage(self):
        folder=ROOT/'sim/fixtures/hosts';base=json.loads((folder/'shift4_postfork_zs.json').read_text());spec=json.loads((folder/'unequal_attempts_zu.json').read_text())
        self.assertEqual(len(spec['attempts']),5)
        for recipe in spec['attempts']:
            case=zu.build_case(base,recipe,spec['zone']);P=hosts._word(case['paths']['P']);pair=case['designated_pairs']['current']
            self.assertNotEqual(pair['delta'],case['designated_pairs']['old']['delta'])
            source=engine.sub(tuple(recipe['target']),tuple(pair['delta']))
            self.assertTrue(any(p==source for p,t in P[pair['i']+1:pair['j']+1]))
            if recipe['id'] in ('target-portal-delta-7-minus1','early-source-delta-7-revised-exit'):
                self.assertFalse(hosts.native_validation(shift4_zs.system(case),P)['checks']['simple'])
            else:
                self.assertEqual(hosts.native_validation(shift4_zs.system(case),P)['status'],'MATCH')

    def test_recurrence_chain_stops_at_recorded_native_prefix_and_preserves_phase(self):
        S=engine.System('chain',{'A':[None,'g',None,'g']},{(0,0):'A'},20,3,box=(0,10,-1,20))
        Q=[((x,0),'A') for x in range(1,6)];pair={'i':0,'j':2,'delta':(2,0)}
        r=zu.recurrence_chain(S,Q,4,pair)
        self.assertEqual([n['index'] for n in r['nodes']],[4,2]);self.assertEqual(r['status'],'REACHED_NATIVE_PREFIX')
        self.assertEqual(r['nodes'][-1]['phase'],'NATIVE_PREFIX')
        bad=list(Q);bad[2]=((3,1),'A')
        self.assertEqual(zu.recurrence_chain(S,bad,4,pair)['status'],'UNSUPPLIED_RECURRENCE_NOT_VERIFIED')

    def test_memberships_preserve_multiple_roles_without_turning_agreement_into_stop(self):
        S=engine.System('memberships',{'A':[None,'g',None,'g'],'B':['v','g',None,'g']},{(0,0):'A'},20,3,box=(0,10,-1,20))
        P=[((1,0),'A')];F=[((1,0),'A'),((2,0),'B')];Q=[((1,0),'A'),((2,0),'A')]
        row=zu.occupants(S,(2,0),P,F,Q,0)
        self.assertEqual(row['old_F'][0]['type'],'B');self.assertEqual(row['current_word'][0]['phase'],'PUMP_COPY')
        self.assertEqual(row['P'],[]);self.assertEqual(row['current_word'][0]['index'],1)

    def test_seed_blocker_model_keeps_native_paths_clear_and_copy_target_before_seed(self):
        folder=ROOT/'sim/fixtures/hosts';base=json.loads((folder/'shift4_postfork_zs.json').read_text());spec=json.loads((folder/'unequal_attempts_zu.json').read_text())
        case=zu.build_case(base,spec['attempts'][4],spec['zone']);S=shift4_zs.system(case)
        O,P=(hosts._word(case['paths'][k]) for k in ('O','P'));pair=case['designated_pairs']['current']
        self.assertEqual(hosts.native_validation(S,O)['status'],'MATCH');self.assertEqual(hosts.native_validation(S,P)['status'],'MATCH')
        self.assertIn((16,0),S.seed);self.assertEqual(pair['delta'],[10,0])
        self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
        self.assertTrue(all(S.inbox(p) and p[1]<S.h for p in S.seed))
        self.assertEqual(engine.pump_word(P,pair['i'],pair['j'],pair['j']+1)[0],(12,-1))
        self.assertEqual(engine.pump_word(P,pair['i'],pair['j'],pair['j']+6)[0],(16,0))
        self.assertGreater(case['rank_completion']['copy_rank'],case['rank_completion']['native_rank'])


if __name__=='__main__':unittest.main()
