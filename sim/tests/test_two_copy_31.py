"""Literal S54 table/words and fixed two-copy replay; no canonical search."""
import json
import unittest
from _support import ROOT
from sim.mw17 import two_copy_31 as host,hosts,harness,observe,engine


class TwoCopy31(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.case=json.loads((ROOT/'sim/fixtures/hosts/two_copy_31_90x.json').read_text())
        cls.S=harness.from_json(hosts._description(cls.case))
        cls.O,cls.P=(hosts._word(cls.case['displayed_first_h_words'][k]) for k in ('old','current'))

    def test_source_transcription_table_rank_frame_and_ranges(self):
        self.assertEqual(self.case,host.build_fixture())
        self.assertEqual((len(self.S.types),len(set(tuple(r[d] for d in 'NESW') for r in self.S.types.values()))),(31,31))
        self.assertEqual((self.case['N'],self.S.h,self.S.ell2),(640,20,445))
        self.assertEqual((self.S.rank['OldActual'],self.S.rank['CopyC']),(25,9))
        self.assertEqual((len(self.O),len(self.P)),(1316,1318))
        self.assertEqual(self.O[242],((243,0),'G1'));self.assertEqual(self.P[348],((343,0),'G1'))
        self.assertEqual(self.O[558],((543,0),'G1'));self.assertEqual(self.P[560],((543,0),'G1'))

    def test_positive_simple_first_height_and_actual_selected_edges(self):
        for P,index in ((self.O,221),(self.P,223)):
            self.assertEqual(hosts.native_validation(self.S,P)['status'],'MATCH')
            self.assertEqual(observe._first_h_membership(self.S,P)['status'],'MATCH')
            self.assertTrue(all(self.S.inbox(p) for p,t in P))
            self.assertEqual(engine.ell_glue(P,self.S.ell2),{'index':index,'y':0,'sign':1,'col2':445})

    def test_literal_two_copy_replay_and_type_witness_exhaustion(self):
        E0=self.O[:559]+[((544,0),'Target'),((544,1),'CopyC')]
        E1=self.P[:561]+[((544,0),'B1'),((544,1),'U1')]
        owners={p:{'kind':'seed'} for p in self.S.seed}
        old,alpha,owners,F0=observe._scan(self.S,self.S.seed,E0,self.O,owners,'stage_F')
        current,beta,owners,F1=observe._scan(self.S,alpha,E1,self.P,owners,'stage_F')
        self.assertEqual(len(F0),561);self.assertFalse(old['current_compatible_after'])
        self.assertEqual((current['new_placements'],current['stop']['index']),(2,561))
        self.assertEqual(current['stop']['owner_type'],'Target');self.assertTrue(current['current_compatible_after'])
        stage={'O':self.O,'P':self.P,'old_F':F0,'current_F':F1,'alpha':alpha,'p':223,'f':221,'cutoff':558}
        side=observe.side_relation(self.S,stage,internal_computation=True)
        self.assertEqual(side['original']['status'],'TYPE_PRIORITY')
        self.assertEqual((side['original']['older_divergence_index'],side['original']['current_divergence_index']),(560,562))
        self.assertEqual(side['retained']['status'],'EXHAUSTION')
        self.assertIsNone(side['geometric_sides_agree']);self.assertFalse(side['original_witness']['old_F_carries_witness_window'])

    def test_P6_expression_does_not_require_missing_engine_W(self):
        cert={'i':244,'j':560,'delta':(300,0),'A_R':self.P,
              'leaf':'ESCAPE','reason':'P6: backward word completes / leaves zone / reaches h'}
        self.assertNotIn('W',cert)
        W=host.backward_word(self.P,cert)
        self.assertEqual(len(W),1002)
        self.assertEqual(hosts.native_validation(self.S,W)['status'],'MATCH')
        hit=next((n,p,t) for n,(p,t) in enumerate(W) if not self.S.inbox(p))
        self.assertEqual(hit,(985,(980,4),'UpV'))


if __name__=='__main__':unittest.main()
