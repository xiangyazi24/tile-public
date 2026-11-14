"""Tiny nonframe fixtures validate coverage and measurement, not Case3 existence."""
import unittest
from _support import ROOT
from sim.mw17 import engine
from sim.mw17.n2_population import (evaluate_description, evaluate_population,
                                      first_fork, saving_hybrids)


def tiny():
    return {'name':'tiny-local-control','types':{'S':[None,'a',None,None],
            'A':[None,'b',None,'a'],'B':['c',None,None,'b'],
            'C':[None,None,'c',None]},'seed':{'0,0':'S'},'h':1,'ell2':3,'m':1,
            'zone':{'kind':'box','box':[-1,1,-1,1]},
            'generator':{'family':'tiny-nonframe'}}


class N2Population(unittest.TestCase):
    def test_physical_H_continues_after_zone_exit(self):
        result = evaluate_description(tiny(), census_cap=20)
        self.assertEqual(result['H']['status'],'COMPLETE')
        self.assertFalse(result['H']['stop_on_zone_exit'])
        self.assertEqual(result['H']['count'],1)
        self.assertEqual(result['H']['members'][0]['path'][-1], [[2,1],'C'])
        self.assertEqual(result['confinement'],'ESCAPE')
        self.assertEqual(result['literal_frame'],'OUTSIDE_LITERAL_CLASS')
        self.assertEqual(result['counts']['literal_class_activated'],0)
        self.assertEqual(result['full_GB4_status'],'UNKNOWN')
        self.assertFalse(result['histories'][0]['schedule_complete'])
        self.assertIsNone(result['histories'][0]['GB4'])
        self.assertEqual(result['selector']['status'],'DOMAIN_EMPTY')

    def test_census_cap_does_not_turn_pruned_H_into_complete(self):
        result = evaluate_description(tiny(),census_cap=1)
        self.assertFalse(result['H']['complete'])
        self.assertEqual(result['literal_class_status'],'UNKNOWN')
        self.assertEqual(result['histories'],[])
        self.assertEqual(result['raw_calls'],[])

    def test_empty_H_is_explicit_no_activation(self):
        d=tiny(); d['types']={'S':[None]*4}; d['seed']={'0,0':'S'}
        result=evaluate_description(d)
        self.assertEqual(result['literal_class_status'],'NOT_ACTIVATED')
        self.assertEqual(result['selector']['status'],'NOT_APPLICABLE')
        self.assertEqual(result['assignments']['tested'],0)

    def test_inward_is_opposite_side_fp(self):
        S=engine.System('fork',{'T':[None]*4},{(9,9):'T'},9,1,box=(-20,20,-20,20))
        P=[((0,0),'T'),((1,0),'T'),((2,0),'T')]
        inward=first_fork(S,P,[((0,0),'T'),((1,0),'T'),((1,-1),'T')],0,0,1)
        outward=first_fork(S,P,[((0,0),'T'),((1,0),'T'),((1,1),'T')],0,0,1)
        self.assertTrue(inward['inward']); self.assertFalse(inward['SIDE_FP'])
        self.assertFalse(outward['inward']); self.assertTrue(outward['SIDE_FP'])
        self.assertEqual(first_fork(S,P,P[:2],0,0,1)['status'],'EXHAUSTION')

    def test_saving_hybrid_requires_actual_membership_and_earlier_order(self):
        S=engine.System('hybrid',{'T':[None]*4},{(9,9):'T'},9,1,box=(-20,20,-20,20))
        A=[((0,0),'T'),((1,0),'T'),((1,1),'T')]
        P=[((0,-1),'T'),((1,-1),'T'),((1,0),'T'),((1,1),'T')]
        ctx={'H':[{'seed_parent':(9,9)},{'seed_parent':(8,9)}],
             'items':[(0,A,{}),(1,P,{})]}
        run={'retained_records':[{'stage':0,'item_pos':0,'record_id':['ORD2',0,0],'F':A[:2]}],
             'stages':[{'stage':1,'item_pos':1,'action':'REPLAY','current_compatible_after':True,
                        'alpha_before':[]}]}
        diag=saving_hybrids(S,ctx,run)
        self.assertGreater(diag['earlier_member_count'],0)
        run['stages'][0]['action']='SKIP'
        skipped=saving_hybrids(S,ctx,run)
        self.assertGreater(skipped['earlier_member_count'],0)
        self.assertTrue(all(r['current_stage_action']=='SKIP' for r in skipped['rows']))
        ctx['items'][0]=(0,A[:-1],{})
        self.assertEqual(saving_hybrids(S,ctx,run)['earlier_member_count'],0)

    def test_family_aggregation_retains_capped_rows(self):
        result=evaluate_population([tiny(),tiny()],census_cap=1)
        self.assertEqual(len(result['rows']),2)
        self.assertEqual(result['families']['tiny-nonframe']['unknown'],2)
        self.assertEqual(result['families']['tiny-nonframe']['literal_class_activated'],0)

    def test_unbounded_source_zone_keeps_exact_adapter_semantics(self):
        d=tiny(); d['zone']={'kind':'unbounded-box','box':[-1,3,-1,None]}
        d['rank']={t:i for i,t in enumerate(d['types'])}
        result=evaluate_description(d,census_cap=20)
        self.assertEqual(result['H']['status'],'COMPLETE')
        self.assertEqual(result['H']['count'],1)
        self.assertEqual(result['first_h_prefix_confinement'],'HOLDS')
        self.assertEqual(result['confinement'],'UNKNOWN')
        self.assertEqual(result['literal_frame'],'OUTSIDE_LITERAL_CLASS')
        self.assertIn('exact source unbounded box',result['frame']['adapter'])

    def test_caps_validate(self):
        with self.assertRaises(ValueError):
            evaluate_description(tiny(),assignment_cap=0)

if __name__=='__main__':
    unittest.main()
