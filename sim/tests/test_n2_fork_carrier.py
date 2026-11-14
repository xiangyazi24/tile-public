"""Fixed fork-carrier diagnostics: escapes are exclusions, not counterexamples."""
import unittest
from functools import lru_cache
from _support import ROOT
from sim.mw17 import n2_root_meet as R
from sim.mw17 import harness
from sim.core import validate_trace
from sim.mw17.zone_admission import FlippedLZone

@lru_cache(None)
def rec(i):
    name,f,p=R.FORK_DESIGNS[i-1]
    return R.fork_record(f(),p)

class ForkCarrier(unittest.TestCase):
    def test_ten_fixed_designs_no_sweep(self):
        self.assertEqual([x[0] for x in R.FORK_DESIGNS],['FC'+str(i) for i in range(1,11)])
    def test_control_complete_and_all_new_interventions_escape(self):
        self.assertEqual(rec(1)['zone_gate']['status'],'YES')
        self.assertTrue(rec(1)['zone_gate']['certificate']['queue_exhausted'])
        for i in range(2,11):self.assertEqual(rec(i)['zone_gate']['status'],'NO')
    def test_escape_replayed_and_first_exit_exact(self):
        expected={i:(25,6) for i in (2,3,4,5,8,9)}
        expected.update({6:(-1,-1),7:(-1,-1),10:(42,2)})
        for i,pos in expected.items():
            r=rec(i);d=r['row']['description'];S=harness.from_json(d)
            trace=r['zone_gate']['first_exit']['legal_trace'];Z=FlippedLZone(d['m'],d['zone']['N'])
            self.assertEqual(validate_trace(S.physical_system,trace)['status'],'MATCH')
            self.assertTrue(all(Z(p) for p,t in trace[:-1]));self.assertFalse(Z(trace[-1][0]))
            self.assertEqual(trace[-1][0],pos)
    def test_all_intended_forks_are_after_shared_receiver(self):
        for i in range(1,11):
            p=rec(i)['intended']['intended_pair']
            self.assertTrue(p['shared_through_matched_second_receiver'])
            self.assertTrue(p['fork_strictly_after_second_receiver'])
    def test_control_strict_interval_has_wrong_owner_order(self):
        rows=rec(1)['fork_interval']['pairs']
        p=next(p for p in rows if p['O_tags']==('O','Ta') and p['H_tags']==('H','Tb'))
        self.assertEqual((p['mu_O'],p['tau_H']),(69,70))
        self.assertTrue(p['mu_at_O_only_tile']);self.assertFalse(p['O_before_H'])
        self.assertFalse(p['cut_in_interval']);self.assertFalse(p['target_before_premise_gate'])
    def test_southforks_have_intended_order_but_north_fails(self):
        for i in (2,4,5,6,7,8,9,10):
            p=rec(i)['intended'];self.assertTrue(p['intended_pair']['O_before_H_in_two_path_comparison'])
            self.assertEqual(p['paths']['H+Th']['word_validation'],'MATCH')
        self.assertFalse(rec(3)['intended']['intended_pair']['O_before_H_in_two_path_comparison'])
        self.assertEqual(rec(3)['intended']['paths']['H+Th']['word_validation'],'FAILS')
    def test_seed_attempt_is_not_source_frame(self):
        for i in (9,10):self.assertEqual(rec(i)['intended']['seed_check']['status'],'FAILS')
        for i in range(1,9):self.assertEqual(rec(i)['intended']['seed_check']['status'],'HOLDS')
    def test_failed_zone_never_constructs_or_schedules(self):
        for i in range(2,11):
            self.assertNotIn('measurement',rec(i)['row'])
            self.assertEqual(rec(i)['fork_interval']['pairs'],[])
    def test_literal_count_zero_with_no_premise_upgrades(self):
        for i in range(1,11):self.assertEqual(rec(i)['fork_interval']['literal_class_count'],0)
        self.assertEqual(rec(1)['row']['premises']['simulation']['status'],'FAILS')
        self.assertEqual(rec(1)['row']['premises']['ell']['status'],'RELAXED')
        self.assertEqual(rec(1)['row']['premises']['arm']['status'],'RELAXED')




class IntervalPredicateRegression(unittest.TestCase):
    """Synthetic logic fixture only, NOT an eleventh physical design."""
    def test_positive_and_boundary_predicate_without_root_requirement(self):
        # No own-root conflict exists in this fixture; it is not an input
        # to the direct interval predicate and must not invalidate the hit.
        root_conflict = None
        self.assertIsNone(root_conflict)
        args=dict(O_before_H=True,same_class=True,forked=True,exclusive=True,
                  mu=4,retained_length=5,tau=6,E_length=8,H_live=True,
                  supplies=True,b=2,mu_H=3)
        self.assertTrue(R.fork_interval_target(**args))
        for change in [dict(retained_length=4),dict(retained_length=7),
                       dict(H_live=False),dict(supplies=False),dict(b=4),
                       dict(O_before_H=False)]:
            self.assertFalse(R.fork_interval_target(**dict(args,**change)))

if __name__ == "__main__":
    unittest.main()
