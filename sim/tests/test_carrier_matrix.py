"""Stop-carrier membership differs from birth and whole-E conflict minima."""
import unittest
from _support import ROOT
from sim.mw17 import carrier_matrix as A,engine
from sim.core import replay_literal

class CarrierMatrixTests(unittest.TestCase):
    def record(self,index,name,E,replay,rank=None):
        return {'literal_index':index,'id':name,'E':E,'replay':replay,'original_rank':index if rank is None else rank,'leaf':None}

    def test_shared_installed_fulltile_minimum_precedes_named_AGREE_carrier(self):
        S=engine.System('shared',{'A':['g']*4,'A_ALIAS':['g']*4,'B':[None,'g',None,None]},{(-1,1):'A',(-1,0):'A'},2,1,box=(-2,5,-1,3));W=[((0,1),'A')];O=[((0,1),'A'),((0,0),'A'),((1,0),'A')];wr=replay_literal(S.physical_system,W);old=replay_literal(S.physical_system,O,initial=wr['assembly']);P=[((x,0),'A') for x in range(4)]+[((3,1),'A'),((3,2),'A')];E=P[:3]+[((2,1),'A'),((1,1),'A'),((0,1),'B')];cur=replay_literal(S.physical_system,E,initial=old['assembly']);records=[self.record(0,'W',W,wr),self.record(1,'O',O,old)]
        # Present the later membership with an equal-full-row alias; birth stays W.
        old['retained_word'][0]=(old['retained_word'][0][0],'A_ALIAS')
        out=A.carrier_query(S,P,E,len(cur['retained_word']),old['assembly'],records,current_rank=2)
        self.assertEqual([r['literal_index'] for r in out['carriers']],[0,1]);self.assertEqual(out['least_literal_carrier'],0);self.assertTrue(out['named_old_is_carrier']);self.assertTrue(out['selected_differs_named_old']);self.assertEqual(out['birth']['history_id'],'W')
        self.assertEqual(out['selected_pair_case']['case'],'CASE2');self.assertEqual(out['named_old_pair_case']['case'],'CASE3');self.assertEqual(out['selected']['first_E_conflict']['E_index'],5)

    def test_minimum_whole_conflict_can_precede_minimum_actual_stop_carrier(self):
        S=engine.System('two-minima',{'A':['g']*4,'B':['h','g','g','g']},{(0,-1):'A',(1,-1):'A',(2,-1):'A',(3,-1):'A',(3,0):'A'},2,1,box=(-1,4,-1,2));F0=[((2,0),'B')];F1=[((1,0),'B')];r0=replay_literal(S.physical_system,F0);r1=replay_literal(S.physical_system,F1,initial=r0['assembly']);E=[((0,0),'A'),((1,0),'A'),((2,0),'A')];cur=replay_literal(S.physical_system,E,initial=r1['assembly']);P=E+[((2,1),'A'),((2,2),'A')]
        out=A.carrier_query(S,P,E,len(cur['retained_word']),r1['assembly'],[self.record(0,'W',F0,r0),self.record(1,'O',F1,r1)],current_rank=2)
        self.assertEqual(out['u'],1);self.assertEqual(out['least_literal_carrier'],1);self.assertEqual(out['least_literal_whole_conflict'],0);self.assertFalse(out['minimum_whole_conflict_equals_stop_carrier'])
        self.assertEqual(out['earlier_whole_E_conflicts_after_u'][0]['E_index'],2);self.assertFalse(out['literal_E_compatible_before_selected'])

    def test_geometric_cases_are_separate_from_actual_activation(self):
        S=engine.System('cases',{'A':['g']*4},{(-1,0):'A'},2,1,box=(-2,3,-1,2));P=[((0,0),'A'),((1,0),'A')]
        self.assertEqual(A.geometric_case(S,P,list(reversed(P)))['case'],'CASE1')
        self.assertEqual(A.geometric_case(S,P,[((0,1),'A'),((1,1),'A')])['case'],'CASE2')
        self.assertEqual(A.geometric_case(S,P,P[:1])['case'],'CASE2')
        self.assertEqual(A.geometric_case(S,P,P)['case'],'CASE3')
        self.assertEqual(A.geometric_case(S,P[:1],P)['case'],'UNSUPPLIED_CURRENT_KEY')

    def test_complete_replay_has_no_stop_carrier(self):
        S=engine.System('complete',{'A':['g']*4},{(-1,0):'A'},2,1,box=(-2,3,-1,2));E=[((0,0),'A'),((1,0),'A')]
        r=A.carrier_query(S,E,E,len(E),S.seed,[],current_rank=0)
        self.assertEqual(r['status'],'COMPLETE_NO_STOP_CARRIER');self.assertIsNone(r['least_literal_carrier'])

    def test_seed_wrong_owner_is_not_fabricated_as_history_member(self):
        S=engine.System('seed',{'A':['g']*4,'B':[None,'g',None,None]},{(0,0):'A'},2,1,box=(-1,3,-1,2));E=[((0,0),'B')]
        r=A.carrier_query(S,[((1,0),'A'),((1,1),'A')],E,0,S.seed,[],current_rank=0)
        self.assertTrue(r['seed_membership']);self.assertEqual(r['status'],'UNSUPPLIED_SEED_OR_MISSING_CARRIER')

    def test_literal_ordinal_cannot_silently_replace_printed_rank(self):
        S=engine.System('ranks',{'A':['g']*4,'B':[None,'g',None,None]},{(-1,0):'A'},2,1,box=(-1,3,-1,2));F=[((0,0),'A')];replay=replay_literal(S.physical_system,F);E=[((0,0),'B')]
        out=A.carrier_query(S,[((0,0),'A'),((1,0),'A')],E,0,replay['assembly'],[self.record(0,'O',F,replay,rank=71)],current_rank=3)
        self.assertTrue(out['selected_literal_index_is_prior']);self.assertFalse(out['selected_original_precedes_current']);self.assertIn('UNSUPPLIED',out['actual_case_activation'])

if __name__=='__main__':unittest.main()
