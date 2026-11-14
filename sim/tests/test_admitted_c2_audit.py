"""Small word checks for saved-witness classification; no saved catalog audit."""
import unittest
from _support import ROOT
from sim.mw17 import admitted_c2_audit as A,shift4_zs
from sim.mw17.copied_period import compile_host


class AdmittedC2Audit(unittest.TestCase):
    def system(self):
        m=compile_host('tiny',{'P':[((1,0),'T'),((2,0),'P'),((2,1),'H')],
            'W':[((1,0),'T'),((1,1),'H2')]},{'P':0,'W':0},[((0,0),'Seed')],[],
            {'m':1,'h':1,'ell2':1,'zone':{'kind':'box','box':[-1,3,-1,2]}},{},designate=False)
        return shift4_zs.system(m),{n:A.hosts._word(w) for n,w in m['paths'].items()}

    def test_literal_piece_indices(self):
        named={'P':list(range(6)),'O':list(range(10,16))}
        self.assertEqual(A.assemble([['P',0,2],['O',3,4],['P',4,5]],named),[0,1,2,13,14,4,5])

    def test_alpha_and_installed_history_predicates(self):
        S,n=self.system();W=n['W'];r=A.classify(S,W,n['P'],dict(S.seed),{'W':W},{'W':W})
        self.assertTrue(r['predicates']['seed_rooted']);self.assertTrue(r['predicates']['core_positive_path'])
        self.assertTrue(r['predicates']['first_height']);self.assertFalse(r['predicates']['not_retained_output_FW_or_FO'])
        alpha=dict(S.seed);alpha[W[-1][0]]='P'
        self.assertFalse(A.classify(S,W,n['P'],alpha,{}, {})['predicates']['compatible_hypothetical_alpha'])

    def test_proposed_tail_uses_E_not_native_O_transplant(self):
        S,n=self.system();P=n['P'];EO=P[:2]+[((3,0),'P')]
        x=A.proposed_stored_tail(S,P,EO,P)
        self.assertEqual(x['last_fulltype_contact']['P_index'],1)
        self.assertEqual(x['word'],P[:2]+EO[2:])
        self.assertFalse(x['C8_equals_proposed_P_prefix_plus_stored_EO_tail'])

    def test_actual_printed_orientation_uses_retained_prefix(self):
        S,n=self.system();P=n['P'];FO=P[:2]
        x=A.printed_retained_prefix(S,P,FO,P)
        self.assertEqual(x['pieces'],[['F_O',0,1],['P',2,2]])
        self.assertEqual(x['word'],FO+P[2:])
        self.assertTrue(x['C8_equals_actual_printed_orientation'])

    def test_selected_original_is_not_its_retained_prefix(self):
        S,n=self.system();W=n['W'];r=A.classify(S,W,n['P'],dict(S.seed),{'F_W':W[:1]},{'W':W})
        self.assertFalse(r['predicates']['not_selected_original_W_or_O'])
        self.assertTrue(r['predicates']['not_retained_output_FW_or_FO'])
        self.assertFalse(r['full_typed_containment_in_alpha'])

    def test_stage_compatibility_does_not_pay_own_history_induction(self):
        S,n=self.system();named={'W':n['W'],'O':n['P'],'P':n['P']}
        alphaW=dict(S.seed);alphaW[n['P'][0][0]]=n['P'][0][1]
        alphaO=dict(alphaW);alphaO[n['P'][1][0]]=n['P'][1][1]
        r=A.compare_stages(S,n['P'],named,{'after_W':alphaW,'after_O':alphaO},
                           {'W':n['W'][:1],'O':n['P'][:2]})
        self.assertTrue(r['stages']['after_W']['compatible'])
        self.assertTrue(r['stages']['after_O']['compatible'])
        self.assertEqual(r['stages']['after_O']['conflict_count'],0)
        self.assertTrue(r['equals_selected_originals']['O'])
        self.assertFalse(r['equals_retained_outputs']['O'])
        self.assertFalse(r['ORD2_against_originals']['O']['strictly_precedes'])
