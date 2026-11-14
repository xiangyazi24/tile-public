"""Stored endpoint exclusion, positional P7 endpoint, and owner membership."""
import unittest
from _support import ROOT
from sim.mw17 import sidefp_chain as A,engine,ord2
from sim.core import replay_literal
from sim.results import digest

class SidefpChainTests(unittest.TestCase):
    def system(self):
        return engine.System('geometry',{'A':['g']*4,'B':[None,'g',None,None]}, {(-1,1):'A',(-1,0):'A'},2,1,box=(-2,5,-1,3))

    def test_endpoint_contact_at_u_repeats_native_prefix_and_is_not_admitted(self):
        S=self.system();P=[((x,0),'A') for x in range(4)]+[((3,1),'A'),((3,2),'A')];old=P[:2];E=P[:3]+[((2,1),'A'),((1,1),'A'),((1,0),'B')]
        r=A.endpoint_exclusion_geometry(S,P,old,E,2,5)
        self.assertTrue(r['alignment']['e_lt_k']);self.assertEqual(r['postselected_old_contacts'][0]['b'],5)
        self.assertEqual(r['native_prefix_repetitions'][0]['E_prefix_indices'],[1]);self.assertFalse(r['stored_E_simple'])
        self.assertEqual(r['status'],'NOT_ADMITTED_STORED_WORD_PREMISE')

    def test_simple_stored_branch_has_no_postselected_old_contact(self):
        S=self.system();P=[((x,0),'A') for x in range(4)]+[((3,1),'A'),((3,2),'A')];E=P[:3]+[((2,1),'A'),((3,1),'A'),((4,1),'A')]
        r=A.endpoint_exclusion_geometry(S,P,P[:2],E,2,5)
        self.assertEqual(r['status'],'HOLDS_FOR_SUPPLIED_GEOMETRY');self.assertEqual(r['postselected_old_contacts'],[])

    def test_wrong_owner_at_u_is_positional_and_A_membership_overrides_birth(self):
        S=self.system();old=[((0,1),'A'),((0,0),'A'),((1,0),'A')];wr=replay_literal(S.physical_system,old[:1]);oc=replay_literal(S.physical_system,old,initial=wr['assembly']);P=[((x,0),'A') for x in range(4)]+[((3,1),'A'),((3,2),'A')];E=P[:3]+[((2,1),'A'),((1,1),'A'),((0,1),'B')]
        r=A.analyze_stage(S,P,old,{'leaf':'P4','k':2,'E':E},oc['assembly'],old_k=1,records=[{'id':'W','replay':wr},{'id':'O','replay':oc}])
        self.assertEqual(r['u'],5);self.assertEqual(r['first_branch_old_meeting']['b'],5);self.assertEqual(r['first_branch_old_meeting']['s'],0)
        self.assertTrue(r['first_old_meeting_at_u_positional_only']);self.assertEqual(r['wrong_owner_dispatch']['class'],'OLD_A');self.assertEqual(r['wrong_owner_dispatch']['birth']['history'],'W')
        self.assertEqual([m['history'] for m in r['wrong_owner_dispatch']['all_retained_memberships']],['W','O']);self.assertIsNone(r['P7_owner_A_conditional'])

    def test_complete_record_terminal_requires_good_record_and_physical_conflict(self):
        S=engine.System('complete',{'A':['g']*4,'A_ALIAS':['g']*4,'B':[None,None,None,'g']},{(-1,0):'A'},2,1,box=(-2,4,-1,2));P=[((0,0),'A'),((1,0),'A'),((2,0),'A'),((2,1),'A'),((2,2),'A')];cert={'leaf':'P4','k':0,'E':[((0,0),'A'),((1,0),'B')],**{k:True for k in ord2.GOOD_FIELDS}}
        r=A.analyze_stage(S,P,[],cert,S.seed,old_k=0);self.assertFalse(r['strict']);self.assertTrue(r['complete_good_record_T3']);self.assertFalse(r['P_compatible_after'])
        cert['EC']=False;r=A.analyze_stage(S,P,[],cert,S.seed,old_k=0);self.assertIsNone(r['complete_good_record_T3'])
        cert['EC']=True;cert['E']=[((0,0),'A'),((1,0),'A_ALIAS')];r=A.analyze_stage(S,P,[],cert,S.seed,old_k=0)
        self.assertIsNone(r['complete_good_record_T3']);self.assertEqual(r['status'],'UNSUPPLIED_PHYSICAL_RECORD_CONFLICT')

    def test_excluded_seed_proposal_is_not_a_stored_wrong_owner(self):
        S=self.system();P=[((0,0),'A'),((1,0),'A'),((1,1),'A'),((1,2),'A')]
        r=A.analyze_stage(S,P,[],{'leaf':'P4','k':0,'E':P[:1],'z':((-1,0),'A')},S.seed,old_k=0)
        self.assertFalse(r['strict']);self.assertIsNone(r['wrong_owner_dispatch']);self.assertTrue(r['closing_suffix']['proposal_is_not_stored_replay_request'])
        bad=A.analyze_stage(S,P,[],{'leaf':'P4','k':0,'E':P[:1]+[((-1,0),'B')]},S.seed,old_k=0)
        self.assertEqual(bad['status'],'UNSUPPLIED_INVALID_STORED_WORD')

    def test_P7_guard_requires_receiver_and_both_compatibilities(self):
        goodfields={name:{'status':'MATCH'} for name in ['P_native','P_first_h','old_A_native','stored_E_native']}
        goodfields.update(E_wrong_P_indices=[5],old_A_installed_fulltype=True,E_native_prefix_fulltype_equal=True,first_receiver_position_equals_P=True,P_compatible_before=True,P_compatible_after=True)
        fork={'common_selected_edge':True,'SIDE_FP':True};guards={'q_minus_one_le_k':True,'no_P_position_contact_at_or_after_q':True}
        self.assertTrue(A.p7_local_guard(goodfields,fork,guards,True))
        for missing in ['first_receiver_position_equals_P','P_compatible_before','P_compatible_after']:
            bad=dict(goodfields);bad[missing]=False;self.assertFalse(A.p7_local_guard(bad,fork,guards,True))

    def test_C9_first_turn_is_observation_not_barrier_validation(self):
        S=self.system();old=[((0,0),'A'),((1,0),'A'),((1,1),'A')];G=[((0,0),'A'),((1,0),'A'),((2,0),'A')]
        measured=A.finite_C9_observation(S,G,old,True);self.assertTrue(measured['eligible_local_observation']);self.assertTrue(measured['A_nonpriority_of_G'])
        withheld=A.finite_C9_observation(S,G,old,False);self.assertIsNone(withheld['A_nonpriority_of_G']);self.assertIn('UNSUPPLIED',withheld['scope'])

    def test_p4_reconstruction_requires_exact_existing_E_digest(self):
        original=[((x,0),'A') for x in range(4)];summary={'leaf':'P4','i':0,'j':1,'k':1,'E_sha256':digest(original[:3])}
        cert,status=A.reconstruct_p4(original,summary,3);self.assertEqual(status,'MATCH_PINNED_E');self.assertEqual(cert['E'],original[:3])
        summary['E_sha256']='0'*64;self.assertIsNone(A.reconstruct_p4(original,summary,3)[0])

if __name__=='__main__':unittest.main()
