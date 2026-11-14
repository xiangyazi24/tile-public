"""Compiler/global aliases and exact literal offsets, no call executions."""
import json
import unittest
from _support import ROOT
from sim.mw17 import receiver_offset_zv as zv,shift4_zs,hosts,observe,engine
from sim.core import seed_audit


class ReceiverOffsets(unittest.TestCase):
    def load(self):
        spec=json.loads((ROOT/'sim/fixtures/hosts/receiver_offset_zv.json').read_text());base=json.loads((ROOT/'sim/fixtures/hosts/case3-ledger/zu.UNEQUAL-early-source-delta-10-seed-blocker.json').read_text())
        return base,spec

    def test_all_native_models_positive_simple_firstheight_fullseed_stable(self):
        base,spec=self.load()
        for recipe in spec['attempts']:
            case=zv.build(base,recipe);S=shift4_zs.system(case);self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
            for A in case['paths'].values():
                word=hosts._word(A);self.assertEqual(hosts.native_validation(S,word)['status'],'MATCH')
                self.assertEqual(observe._first_h_membership(S,word)['status'],'MATCH')

    def test_global_portal_alias_and_distinct_target_types(self):
        base,spec=self.load();case=zv.build(base,spec['attempts'][1]);O,P=[hosts._word(case['paths'][k]) for k in ('O','P')]
        self.assertEqual(next(t for p,t in O if p==(1,-1)),'Portal')
        self.assertNotIn('C047',case['table_NESW']);self.assertNotEqual(case['table_NESW']['C048'],case['table_NESW']['C052'])
        S=shift4_zs.system(case);pair=case['designated_pairs']['current'];i,j=pair['i'],pair['j']
        self.assertEqual(S.port(P[i][1],'E'),S.port(P[j][1],'E'))

    def test_copy_coordinates_and_actual_offset_fields_do_not_use_returned_j_as_k(self):
        base,spec=self.load();A=zv.build(base,spec['attempts'][0]);P=hosts._word(A['paths']['P']);pair=A['designated_pairs']['current'];i,j=pair['i'],pair['j']
        self.assertEqual(engine.pump_word(P,i,j,j+2)[0],(11,-1));self.assertEqual(engine.pump_word(P,i,j,j+3)[0],(12,-1))
        row=zv.enrich(A,{'calls':{'current':{'certificate':{'leaf':'P4'}}},'current_historical_replay':{'stop':{'index':j+2,'action':'WRONG_OWNER','position':(11,-1)}},'all_target_fields':True})
        self.assertEqual(row['actual_first_wrong_copy_offset'],2);self.assertTrue(row['all_zv_target_fields'])
        self.assertIsNone(row['actual_k_vs_tested_j']['actual_k'])
        other=zv.enrich(A,{'calls':{'current':{'certificate':{'leaf':'P8a','k':i}}},'current_historical_replay':{'stop':{'index':j+2,'action':'WRONG_OWNER','position':(11,-1)}},'all_target_fields':True})
        self.assertEqual(other['first_wrong_tested_j_offset'],2);self.assertIsNone(other['actual_first_wrong_copy_offset'])
        self.assertIsNone(other['actual_offset_at_least_two']);self.assertFalse(other['all_zv_target_fields'])


if __name__=='__main__':unittest.main()
