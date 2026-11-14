"""Context, geometric-priority and actual-admission regression controls; no catalog science."""
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import order_repair_audit as A,engine


class OrderRepairAudit(unittest.TestCase):
    def test_whole_standard_call_context_restored_after_error(self):
        prior=engine.CLAUSE_B['reversed']
        def fail(*args,**kw):
            self.assertTrue(engine.CLAUSE_B['reversed']);raise ValueError('test')
        with patch.object(A.complete_old_rows,'audit_model',side_effect=fail):
            with self.assertRaises(ValueError):A.run_standard({},lambda r:None)
        self.assertEqual(engine.CLAUSE_B['reversed'],prior)

    def test_geometric_priority_does_not_flip(self):
        before=engine.turn_rank('E','S',1)
        with engine.clause_b_reversed(True):self.assertEqual(engine.turn_rank('E','S',1),before)

    def test_current_own_guard_is_target_but_prior_guard_is_not(self):
        old={'rank':0,'named_words':['O'],'action':'REPLAY','compatible_before':True,'word_compatible_after':False}
        cur={'rank':1,'named_words':['P'],'action':'REPLAY','compatible_before':True,'word_compatible_after':True}
        c={'steps':[old,cur],'status':'UNKNOWN_OWN_WORD_REMAINS_COMPATIBLE'}
        self.assertEqual(A.admission(c)['status'],'ACTUAL_LEAST_COMPATIBLE_TARGET_REACHED')
        self.assertTrue(A.admission(c)['P_own_guard_is_target'])
        self.assertEqual(A.admission({'steps':[old],'status':'UNKNOWN_OWN_WORD_REMAINS_COMPATIBLE'})['status'],'UNSUPPLIED_P_NOT_REACHED')
        old=dict(old,word_compatible_after=True)
        self.assertEqual(A.admission(dict(c,steps=[old,cur]))['status'],'NOT_ADMITTED_NAMED_TARGET')

    def test_one_ray_hit_is_not_a_strict_post_q_late_pair(self):
        P=[((0,0),'T'),((1,0),'T'),((1,-1),'T'),((0,-1),'T'),((0,-2),'T'),((1,-2),'T')]
        self.assertTrue(engine.ray_hit(1,0,P[2:]))
        one=A.observe.old_ray_crossings(P[:4],1,0,after=1,eps=1)
        self.assertFalse(one['LATE'])
        pair=A.observe.old_ray_crossings(P,1,0,after=1,eps=1)
        self.assertTrue(pair['LATE'])
        strict=A.observe.old_ray_crossings(P,1,0,after=2,eps=1)
        self.assertFalse(strict['LATE'])
