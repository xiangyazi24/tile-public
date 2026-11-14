"""Small global-terminal/frontier controls, no population experiments."""
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import simhyp_requeue as A,engine


class SimhypRequeue(unittest.TestCase):
    def test_terminal_is_global_and_cap_is_not_terminal(self):
        S=engine.System('grow',{'Seed':[None,'g',None,None],'A':[None,'g',None,'g']},
                        {(0,0):'Seed'},2,1,box=(0,1,0,1))
        r=A.terminal_extensions(S,dict(S.seed),production_trace=[],states_cap=5,edges_cap=10,tiles_cap=3)
        self.assertFalse(r['closure_complete']);self.assertEqual(r['closure_terminal_witnesses'],[])
        self.assertEqual(r['simulation_obligations']['finite_terminal_exists']['status'],'UNKNOWN')

    def test_finite_terminal_reaching_h_still_violates_infinite_target(self):
        S=engine.System('end',{'Seed':['g',None,None,None],'A':[None,None,'g',None]},
                        {(0,0):'Seed'},1,1,box=(0,0,0,0))
        r=A.terminal_extensions(S,dict(S.seed),production_trace=[])
        self.assertTrue(r['closure_complete']);self.assertEqual(len(r['closure_terminal_witnesses']),1)
        self.assertTrue(r['closure_terminal_witnesses'][0]['raw_contains_height_h'])
        self.assertEqual(r['simulation_obligations']['infinite_thin_L_no_finite_terminal']['status'],'FAIL')
        self.assertEqual(r['simulation_obligations']['terminal_reaches_calibrated_h']['status'],'UNSUPPLIED_FRAME_CALIBRATION')

    def test_stage_production_not_stability_only(self):
        S=engine.System('stage',{'Seed':['g',None,None,None],'A':[None,None,'g',None]}, {(0,0):'Seed'},2,1)
        alpha={(0,0):'Seed',(0,1):'A'}
        with self.assertRaises(ValueError):A.terminal_extensions(S,alpha,production_trace=[])
        r=A.terminal_extensions(S,alpha,production_trace=[((0,1),'A')])
        self.assertEqual(r['closure_terminal_witnesses'][0]['extension_trace'],[])

    def test_positive_attachment_with_other_mismatch_is_legal(self):
        from sim.core import PhysicalSystem
        P=PhysicalSystem(2,{'g':1,'s':1,'z':1,'h':1},
            {'L':['s','g',None,None],'C':[None,'s','s',None],
             'U':[None,None,'z','s'],'T':['h',None,None,'g']},
            {(0,0):'L',(0,1):'C',(1,1):'U'},temperature=1)
        self.assertTrue(any(x['position']==(1,0) and x['type']=='T' for x in A.legal_attachments(P,dict(P.seed))))

    def test_missing_stage_trace_is_unsupplied(self):
        S=engine.System('missing',{'S':[None,None,None,None]},{(0,0):'S'},1,1)
        r=A.terminal_extensions(S,dict(S.seed),production_trace=None)
        self.assertEqual(r['status'],'UNSUPPLIED_ORIGINAL_SEED_PRODUCTION_TRACE')

    def test_capped_closure_keeps_positive_terminal_below_height(self):
        S=engine.System('branch',{'Seed':[None,'g',None,None],
            'Dead':[None,None,None,'g'],'Pump':[None,'g',None,'g']},
            {(0,0):'Seed'},3,1,box=(0,1,0,1))
        r=A.terminal_extensions(S,dict(S.seed),production_trace=[],states_cap=6,
                                edges_cap=20,tiles_cap=3,frame_calibrated=True)
        self.assertFalse(r['closure_complete'])
        self.assertTrue(r['closure_terminal_witnesses'])
        self.assertEqual(r['simulation_obligations']['finite_terminal_exists']['value'],True)
        self.assertEqual(r['simulation_obligations']['all_terminal_descendants_raw_y_ge_h']['value'],False)
        self.assertEqual(r['simulation_obligations']['infinite_thin_L_no_finite_terminal']['status'],'FAIL')

    def test_candidate_terminal_checkpoint_precedes_capped_graph(self):
        S=engine.System('choice',{'Seed':[None,'g',None,None],
            'Dead':[None,None,None,'g'],'Pump':[None,'g',None,'g']},{(0,0):'Seed'},3,1)
        checkpoints=[]
        r=A.terminal_extensions(S,dict(S.seed),production_trace=[],candidate_extension_trace=[((1,0),'Dead')],
                                states_cap=1,checkpoint=checkpoints.append)
        self.assertEqual(checkpoints[0]['candidate_extension']['status'],'FINITE_TERMINAL_WITNESS')
        self.assertEqual(checkpoints[0]['simulation_obligations']['infinite_thin_L_no_finite_terminal']['status'],'FAIL')
        self.assertFalse(r['closure_complete'])
        self.assertEqual(r['simulation_obligations']['finite_terminal_exists']['value'],True)

    def test_candidate_nonterminal_has_complete_global_frontier(self):
        S=engine.System('pump',{'Seed':[None,'g',None,None],'Pump':[None,'g',None,'g']},
                        {(0,0):'Seed'},3,1,box=(0,1,0,1))
        r=A.terminal_extensions(S,dict(S.seed),production_trace=[],candidate_extension_trace=[((1,0),'Pump')],
                                states_cap=1)
        c=r['candidate_extension'];self.assertEqual(c['status'],'NOT_TERMINAL')
        self.assertTrue(any(x['position']==(2,0) for x in c['complete_frontier']))
        self.assertEqual(r['simulation_obligations']['infinite_thin_L_no_finite_terminal']['status'],'UNKNOWN')

