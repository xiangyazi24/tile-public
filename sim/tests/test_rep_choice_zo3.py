"""Tiny choice-policy checks; no 91b catalogs, calls or scientific stage runs."""
import unittest
from types import SimpleNamespace
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import engine,ord2,rep_choice_zo3 as audit


class RepChoiceAudit(unittest.TestCase):
    def cert(self,**changes):
        c={'leaf':'P4','i':0,'j':1,'delta':(1,0),'E':[((0,0),'T'),((1,0),'T')],
            'D':[((1,0),'T')],'k':1,'z':((2,0),'T')}
        c.update({key:True for key in ord2.GOOD_FIELDS});c.update(changes);return c

    def test_group_identity_keeps_explicit_member_choices_and_cap_is_not_coverage(self):
        groups={};a=self.cert();b=self.cert(i=1,j=2,delta=(3,0))
        self.assertEqual(audit.response_key(a),audit.response_key(b))
        self.assertEqual(audit.add_good(groups,a,{'i':0,'j':1,'delta':(1,0)}),(True,None))
        self.assertEqual(audit.add_good(groups,b,{'i':1,'j':2,'delta':(3,0)}),(True,None))
        group=next(iter(groups.values()));self.assertEqual(group['multiplicity'],2)
        self.assertEqual([(m['i'],m['j'],m['delta']) for m in group['members']],[(0,1,(1,0)),(1,2,(3,0))])
        self.assertEqual(audit.add_good(groups,self.cert(k=0),{'i':2,'j':3,'delta':(1,0)},group_cap=1),(False,'GOOD_GROUP_CAP'))
        self.assertEqual(len(groups),1)
        self.assertEqual(audit.add_good(groups,a,{'i':3,'j':4,'delta':(1,0)},member_cap=2),(False,'GOOD_MEMBER_CAP'))
        self.assertEqual(group['multiplicity'],2)
        empty={};self.assertEqual(audit.add_good(empty,a,{'i':0,'j':1,'delta':(1,0)},member_cap=0),(False,'GOOD_MEMBER_CAP'))
        self.assertEqual(empty,{})

    def test_period_guard_is_unknown_then_retried_not_escape(self):
        capped={'leaf':'ESCAPE','reason':'P1: pump exceeds declared period bound','at':((20,0),'T')}
        final=self.cert()
        with patch.object(engine,'ell_glue',return_value={'sign':1}),patch.object(engine,'lemma_510',side_effect=[capped,final]) as call:
            c,bound=audit.call_with_bounds(SimpleNamespace(ell2=1),[],[],{'i':0,'j':1})
        self.assertIs(c,final);self.assertEqual(bound,600)
        self.assertEqual([row.kwargs['box_periods'] for row in call.call_args_list],[60,600])
        self.assertEqual(audit.paid_escape(None,[],capped)['status'],'UNSUPPLIED')

    def test_six_catalog_does_not_inherit_OURS_selected_index_guard(self):
        # A geometry-only word deliberately not admitted as an original. It
        # separates the six predicates from the additional chronology guard.
        points=[(x,3) for x in range(5)]+[(4,y) for y in (2,1,0)]+[(x,0) for x in range(5,13)]
        points += [(12,y) for y in range(1,11)]+[(x,10) for x in range(11,-1,-1)]
        points += [(0,y) for y in range(9,-2,-1)]+[(x,-1) for x in range(1,4)]+[(3,y) for y in range(21)]
        S=engine.System('six-fields-only',{'T':['g']*4},{(-1,3):'T'},20,5,box=(-2,20,-2,22),m=1)
        W=[(p,'T') for p in points];pair={'i':7,'j':10}
        fields=audit.six_properties(S,W,pair)
        self.assertTrue(fields['legal']);self.assertFalse(fields['OURS_both_after_selected_ell'])
        self.assertTrue(any((p['i'],p['j'])==(7,10) for p in audit.six_catalog(S,W)))
        # DB61 pair row / MW17 L1196-1205: chronology is an explicit extra, not condition 7.
        self.assertTrue(any((p['i'],p['j'])==(7,10) for p in engine.rep_pairs(S,W,1)[0]))
        self.assertFalse(any((p['i'],p['j'])==(7,10) for p in engine.rep_pairs(S,W,1,require_after_ell=True)[0]))

    def test_stage_predicates_are_not_the_priority_reversal_or_hider(self):
        side={'retained':{'status':'GEOMETRIC_TURN','epsilon_priority_side':'PRIORITY'}}
        self.assertTrue(audit.corridor_scope(True,side,True,dual_P4=True,exit_path=True)['finite_corridor_features_survive'])
        self.assertFalse(audit.corridor_scope(True,side,False)['finite_corridor_features_survive'])
        self.assertIsNone(audit.corridor_scope(True,{'retained':{'status':'EXHAUSTION'}},True)['finite_corridor_features_survive'])

    def test_serialized_group_hash_order_cannot_delay_baseline_control(self):
        baseline=self.cert(i=389,j=519,delta=(64,0));other=self.cert(i=400,j=520,k=0)
        # Synthetic digest keys exercise ordering only, not source authenticity.
        groups={'0'*64:{'representative_certificate':other,'members':[{'i':400,'j':520,'delta':(1,0)}],'multiplicity':1},
                'f'*64:{'representative_certificate':baseline,'members':[{'i':389,'j':519,'delta':(64,0)}],'multiplicity':1}}
        row={'mode':'old','groups':groups,'separate_fresh_baseline':{'certificate':baseline,
            'pair':{'i':389,'j':519,'delta':(64,0)},'good':True,'six_properties':{'legal':True}}}
        ordered=audit.group_choices(row)
        self.assertEqual(list(ordered),['f'*64,'0'*64])
        self.assertEqual(sum(len(g['members']) for g in ordered.values()),2)
        self.assertEqual(sum(g['multiplicity'] for g in ordered.values()),2)

    def test_clause6_shortcut_cannot_certify_untested_compatible_or_unvalidated_group(self):
        audits={'blocked':{'validated':True,'current_P_compatible':False},
                'compatible':{'validated':True,'current_P_compatible':True},
                'unvalidated':{'validated':False,'current_P_compatible':False}}
        rows=audit.pending_clause6(audits,['c0','c1'],{('blocked','c0'):0},audits)
        self.assertEqual(len(rows),5)
        excluded=[r for r in rows if r['status']=='EXCLUDED_CLAUSE_6']
        self.assertEqual([(r['old_group'],r['current_group']) for r in excluded],[('blocked','c1')])
        self.assertTrue(all(r['status']=='UNKNOWN' for r in rows if r['old_group']!='blocked'))
        self.assertTrue(all(r['other_stage_clauses']=='NOT_EVALUATED' for r in rows))

    def test_uniform_east_tail_requires_clear_prefix_and_seed_not_just_equal_glues(self):
        S=engine.System('east-proof',{'T':['g']*4},{(-1,0):'T'},3,1,box=(-1,8,-1,3))
        A=[((x,0),'T') for x in range(7)];pair={'i':1,'j':4}
        bad,maximum=audit.east_prefix_tables(A)
        self.assertTrue(audit.straight_tail_checks(S,A,pair,bad,maximum,-1)['certified'])
        self.assertFalse(audit.straight_tail_checks(S,A,pair,bad,maximum,5)['certified'])
        maximum[4]=6
        self.assertFalse(audit.straight_tail_checks(S,A,pair,bad,maximum,-1)['certified'])
        turned=[((0,0),'T'),((1,0),'T'),((1,1),'T'),((2,1),'T'),((3,1),'T'),((4,1),'T')]
        b,m=audit.east_prefix_tables(turned)
        self.assertFalse(audit.straight_tail_checks(S,turned,{'i':1,'j':4},b,m,-1)['certified'])


if __name__=='__main__':unittest.main()
