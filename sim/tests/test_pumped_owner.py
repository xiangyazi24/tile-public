"""Declarative pumped-owner type constraints and pre-replay admission gates."""
import json,time,unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import pumped_owner as M,hosts,shift4_zs,engine

class PumpedOwnerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.data=json.loads((ROOT/'sim/fixtures/hosts/pumped_owner.json').read_text())

    def test_fixed_native_support_and_aliases(self):
        for recipe in self.data['variants']:
            case=M.build_owner(self.data,recipe);S=shift4_zs.system(case)
            self.assertEqual(case['K'],len({tuple(v) for v in case['table_NESW'].values()}))
            for A in case['paths'].values():
                w=hosts._word(A);self.assertEqual(len(w),len({p for p,t in w}))
                self.assertEqual(hosts.native_validation(S,w)['status'],'MATCH')
            W=hosts._word(case['paths']['W']);P=hosts._word(case['paths']['P']);pair=case['designated_pairs']['W']
            node=engine.pump_word(W,pair['i'],pair['j'],pair['j']+1)
            self.assertEqual(node[0],(-9,4));self.assertTrue(M.observe._type_equal(S,node[1],dict(P)[node[0]]))
            self.assertFalse(M.observe._type_equal(S,node[1],W[pair['j']+1][1]))

    def test_original_order_is_not_retained_order(self):
        case=M.build_owner(self.data,self.data['variants'][0]);S=shift4_zs.system(case);D={n:hosts._word(w) for n,w in case['paths'].items()}
        labels=list(D);order=[labels[n] for n,A,g in engine.order_H(S,[{'path':w} for w in D.values()])]
        self.assertEqual(order,['W','O','P'])

    def test_empty_supplied_bank_is_not_a_family_exhaustion(self):
        case=M.build_owner(self.data,self.data['variants'][0]);S=shift4_zs.system(case);words={n:hosts._word(A) for n,A in case['paths'].items()}
        with patch.object(M.splice_closure,'pass_outputs',return_value=({}, {}, {})):
            result=M.supplied_family_members(S,words,{'W':{},'O':{}})
        self.assertEqual(result['whole_family_status'],{'W':'UNKNOWN_NO_SUPPLIED_MEMBER','O':'UNKNOWN_NO_SUPPLIED_MEMBER'})

    def test_invalid_predecessor_is_not_installed(self):
        case=M.build_owner(self.data,self.data['variants'][0]);case['paths']['W'].append(case['paths']['W'][0])
        with patch.object(M.choices,'call_with_bounds',side_effect=AssertionError('no calls after invalid native')),patch.object(M,'replay_literal',side_effect=AssertionError('no isolated-owner replay')):
            row=M.attempt(case,deadline=time.process_time()+1)
        self.assertEqual(row['status'],'REJECTED_NATIVE');self.assertEqual(row['calls'],{})

if __name__=='__main__':unittest.main()
