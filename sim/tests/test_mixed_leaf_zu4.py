"""Native model/declared identities only; no Lemma5.10 executions."""
import json
import unittest
from _support import ROOT
from sim.mw17 import mixed_leaf_zu4 as mixed,shift4_zs,hosts,observe,engine
from sim.core import seed_audit


class MixedLeafFixture(unittest.TestCase):
    def load(self):
        spec=json.loads((ROOT/'sim/fixtures/hosts/mixed_p8a_p4_zu4.json').read_text());case=mixed.build(spec)
        return spec,case,shift4_zs.system(case),{k:hosts._word(w) for k,w in case['paths'].items()}

    def test_stable_full_seed_and_positive_simple_firstheight_native_words(self):
        spec,case,S,D=self.load();self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
        self.assertTrue(all(S.inbox(p) and p[1]<S.h for p in S.seed));self.assertIn((16,-1),S.seed)
        for A in D.values():
            self.assertEqual(hosts.native_validation(S,A)['status'],'MATCH');self.assertEqual(observe._first_h_membership(S,A)['status'],'MATCH')
            self.assertTrue(all(S.inbox(p) for p,t in A))

    def test_only_declared_copy_and_source_aliases_bind_types(self):
        spec,case,S,D=self.load();at=lambda k,p:next(t for q,t in D[k] if q==p)
        self.assertEqual(at('O',(1,0)),at('O',(5,0)))
        for x in range(5,9):self.assertEqual(at('C',(x,-1)),at('O',(x-4,-1)))
        self.assertEqual(at('P',(10,-1)),at('C',(14,-1)))
        self.assertNotEqual(at('P',(5,-1)),at('C',(5,-1)));self.assertNotEqual(at('P',(6,-1)),at('C',(14,-1)))

    def test_pair_displacements_and_literal_copy_target_then_seed_obstacle(self):
        spec,case,S,D=self.load()
        for role,name in (('old','O'),('current','P')):
            pair=case['designated_pairs'][role];self.assertEqual(engine.sub(D[name][pair['j']][0],D[name][pair['i']][0]),(4,0))
        pair=case['designated_pairs']['current']
        self.assertEqual(engine.pump_word(D['P'],pair['i'],pair['j'],pair['j']+1)[0],(10,-1))
        self.assertEqual(engine.pump_word(D['P'],pair['i'],pair['j'],pair['j']+7)[0],(16,-1))


if __name__=='__main__':unittest.main()
