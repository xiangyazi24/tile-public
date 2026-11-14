"""Small geometry and missing-stage checks; no catalog generation in this suite."""
import unittest
from types import SimpleNamespace
from _support import ROOT
from sim.mw17 import same_key_audit as A


class SameKeyAudit(unittest.TestCase):
    def test_alignment_off_by_one_and_cutoff_order(self):
        S=SimpleNamespace(ell2=1,types={'T':dict.fromkeys('NESW','g')})
        P=[((-1,0),'T'),((0,0),'T'),((1,0),'T'),((2,0),'T'),((3,0),'T')]
        W=P[1:]
        w=A.align_selected(S,P,W,2)
        self.assertEqual((w['p'],w['f'],w['aligned_P_cutoff']),(1,0,3))
        self.assertTrue(all(r['same_position'] and r['same_fulltype'] for r in w['cutoff_position_fulltype_checks']))
        self.assertFalse(A.cutoff_order(w,{'aligned_P_cutoff':3,'stored_common_run_verified':True}))
        self.assertTrue(A.cutoff_order(w,{'aligned_P_cutoff':2,'stored_common_run_verified':True}))
        self.assertIsNone(A.cutoff_order(w,{}))
        self.assertFalse(A.inside_returned_branch(53,54))
        self.assertTrue(A.inside_returned_branch(53,55))
        self.assertIsNone(A.inside_returned_branch(53,None))

    def test_open_ray_and_absolute_indices(self):
        P=[((0,0),'T'),((1,0),'T'),((1,-1),'T'),((0,-1),'T'),((0,-2),'T'),((1,-2),'T')]
        out=A.ray_tail_hits(P,2,[((0,0),'T'),((1,0),'T')])
        self.assertEqual([h['absolute_edge_index'] for h in out['hits']],[2,4])
        self.assertEqual(out['hits'][0]['midpoint'],[.5,-1])
        self.assertEqual(out['hits'][0]['endpoints'],P[2:4])
        self.assertEqual(A.ray_tail_hits(P,0,[((0,-2),'T'),((1,-2),'T')])['hits'],[])

    def test_missing_stage_is_unsupplied(self):
        r=A.named_stage({'status':'FIRST_MISSING_FIXED_RECORD_NO_REP','first_failed_rank':0,'steps':[]},'P')
        self.assertEqual(r['status'],'UNSUPPLIED_NOT_REACHED')
        self.assertEqual(r['first_failed_rank'],0)
        r=A.named_stage({'steps':[{'named_words':['P'],'action':'SKIPPED_CONFLICT'}]},'P')
        self.assertEqual(r['status'],'REACHED_NOT_REPLAYED')

    def test_stored_receiver_and_broken_common_run(self):
        S=SimpleNamespace(ell2=1,types={'T':dict.fromkeys('NESW','g'),'R':dict.fromkeys('NESW','r')})
        P=[((x,0),'T') for x in range(5)]
        E=list(P);native=list(P);native[3]=((3,0),'R')
        paid=A.align_selected(S,P,E,2)
        self.assertTrue(paid['stored_common_run_verified'])
        self.assertFalse(A.align_selected(S,P,native,2)['stored_common_run_verified'])
        broken=list(E);broken[2]=((2,0),'R')
        unpaid=A.align_selected(S,P,broken,3)
        self.assertEqual(unpaid['aligned_P_cutoff'],3)
        self.assertFalse(unpaid['stored_common_run_verified'])
        self.assertIsNone(A.cutoff_order(unpaid,paid))

    def test_row_C_at_W_owned_site_and_empty_stop(self):
        last={'P_index':8,'older_index':5,'position':(2,2),'same_fulltype':False}
        r=A.old_contact_row(last,[((0,0),'O')]*4,{(2,2):'W'})
        self.assertTrue(r['row_C'])
        self.assertTrue(r['position_occupied_after_O'])
        self.assertFalse(r['installed_in_FO'])
        self.assertEqual(A.stop_owner_indices(None,{'position':(9,9),'action':'NO_LEGAL_ATTACHMENT'},[],{}),[])

    def test_cap_preserves_positive_first_exit(self):
        from sim.mw17.copied_period import compile_host
        from sim.mw17 import shift4_zs,actual_history
        model=compile_host('tiny',{'left':[((-1,0),'L')],
            'right':[((1,0),'R'),((2,0),'RR'),((3,0),'RRR')]},
            {'left':0,'right':0},[((0,0),'Seed')],[],
            {'m':1,'h':10,'ell2':1,'zone':{'kind':'box','box':[0,2,-1,10]}},{},designate=False)
        S=shift4_zs.system(model)
        c=actual_history.local_first_height(S,node_cap=2,seconds=1,max_words=10)
        self.assertEqual(c['status'],'UNKNOWN_CAP')
        self.assertGreater(c['zone_cut_prefixes'],0)
        out=A.validate_first_exit(S,c)
        self.assertEqual(out['status'],'MATCH_POSITIVE_FIRST_OUTSIDE')
        self.assertEqual(out['word'][-1][0],(-1,0))

    def test_guarded_placement_parameters(self):
        sha='a'*40
        self.assertEqual(A.placement_config('local',None)['audit_caps']['call_seconds'],2)
        with self.assertRaises(ValueError):A.placement_config('batch',sha,environ={})
        with self.assertRaises(ValueError):A.placement_config('batch',None,environ={'BATCH_JOB_ID':'1'})
        with self.assertRaises(ValueError):A.placement_config('batch','bad',environ={'BATCH_JOB_ID':'1'})
        with self.assertRaises(ValueError):A.placement_config('batch',sha,True,environ={'BATCH_JOB_ID':'1'})
        c=A.placement_config('batch',sha,environ={'BATCH_JOB_ID':'1'})
        self.assertEqual((c['process_soft_cpu'],c['process_hard_cpu'],c['wall_seconds']),(220,230,400))
        self.assertEqual(c['audit_caps']['call_seconds'],120)

    def test_plan_projection_is_separate_from_box(self):
        from sim.mw17.copied_period import compile_host
        from sim.mw17 import shift4_zs
        m=compile_host('project',{'W':[((1,0),'A'),((1,1),'B'),((1,2),'C')]},
            {'W':0},[((0,0),'Seed')],[],{'m':1,'h':3,'ell2':1,
            'zone':{'kind':'box','box':[-2,5,-2,5]}},{},designate=False)
        S=shift4_zs.system(m);r=A.native_W_true_zone_projection(S,m)
        self.assertEqual(r['status'],'MATCH_NATIVE_W_PROJECTED_ZONE_EXIT')
        self.assertEqual(r['native_W_first_outside_index'],2)
        self.assertTrue(S.inbox(r['first_outside'][0]))
