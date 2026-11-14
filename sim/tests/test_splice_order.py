"""Two distinct order-only failures, with real positive full-port paths."""
import copy,json,unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import splice_order as A,hosts,shift4_zs
from sim.core import seed_audit

class SpliceOrderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.models=json.loads((ROOT/'sim/fixtures/hosts/splice-order/audit.json').read_text())['order_only']

    def audit(self,n):
        model=self.models[n];S=shift4_zs.system(model);D={k:hosts._word(w) for k,w in model['paths'].items()};info,splice=A.contact_splice(S,D['F'],D['P']);fields,_=A.comparison_fields(S,D['W'],D['O'],D['F'],D['P'],info,splice)
        return S,D,info,fields

    def test_full_ports_native_first_height_seed_and_common_edges(self):
        for n in range(2):
            S,D,info,r=self.audit(n);self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
            for name in ['W','O','P']:
                self.assertEqual(hosts.native_validation(S,D[name])['status'],'MATCH');self.assertEqual(A.observe._first_h_membership(S,D[name])['status'],'MATCH')
            self.assertEqual(hosts.native_validation(S,D['F'])['status'],'MATCH');self.assertTrue(r['ROOT_positive_simple_first_h_in_zone']);self.assertTrue(r['selected_positioned_fulltile_edges_equal']);self.assertTrue(r['splice_same_positioned_fulltile_selected_edge'])

    def test_fallback_flip_even_native_prefix_retained_through_fork(self):
        S,D,info,r=self.audit(0)
        self.assertEqual(info['last_geometric_contact'],(5,5));self.assertEqual(r['W_O_root_difference']['A_index'],2)
        self.assertEqual(r['W_O_selected_difference']['kind'],'IDENTICAL_SUFFIX')
        self.assertEqual(r['W_O_order_clause'],'EQUAL_POSTELL_SUFFIX_FALLBACK');self.assertEqual(r['S_O_order_clause'],'POSTSELECTED_SUFFIX')
        self.assertTrue(r['root_index_condition']['F_preserves_native_W_through_d']);self.assertTrue(r['bare_root_antecedent'])
        self.assertEqual(r['W_O_relation'],'EARLIER');self.assertEqual(r['S_O_relation'],'LATER')

    def test_numeric_retained_index_does_not_preserve_native_fork(self):
        S,D,info,r=self.audit(1)
        self.assertEqual(info['last_geometric_contact'],(6,6));self.assertEqual(r['W_O_root_difference']['A_index'],4)
        self.assertEqual(r['W_O_selected_difference']['A_index'],4);self.assertEqual(r['F_W_first_difference']['A_index'],3)
        self.assertTrue(r['bare_selected_antecedent']);self.assertFalse(r['protected_selected_antecedent'])
        self.assertEqual(r['W_O_relation'],'EARLIER');self.assertEqual(r['S_O_relation'],'LATER')

    def test_positive_protected_selected_comparison(self):
        S,D,_,_=self.audit(0);F=D['W'][:-1];info,splice=A.contact_splice(S,F,D['W'])
        r,_=A.comparison_fields(S,D['W'],D['P'],F,D['W'],info,splice)
        self.assertEqual(info['retained_index'],7);self.assertEqual(r['W_O_selected_difference']['A_index'],6)
        self.assertTrue(r['selected_index_condition']['F_preserves_native_W_through_d']);self.assertTrue(r['protected_selected_antecedent'])
        self.assertEqual(r['S_O_relation'],'EARLIER')

    def test_global_last_wrong_type_is_not_replaced_by_earlier_typed_contact(self):
        S,D,_,_=self.audit(0);P=list(D['P']);P[5]=(P[5][0],D['W'][7][1]);info,splice=A.contact_splice(S,D['F'],P)
        self.assertEqual(info['last_geometric_contact'],(5,5));self.assertEqual(info['last_typed_contact'],(4,4));self.assertFalse(info['fulltype_seam'])
        r,_=A.comparison_fields(S,D['W'],D['O'],D['F'],P,info,splice);self.assertFalse(r['bare_root_antecedent'])

    def test_catalog_contact_indices_and_typed_ROOT_filter_are_distinct(self):
        S,D,_,_=self.audit(0);model=self.models[0]
        audit=A.audit_words(model,D['F'],[D['W']],broader=True);r=audit['native_O_rows'][0]
        self.assertEqual(audit['broader_O_rows'][0]['catalog_donor_index'],0);self.assertEqual(audit['broader_O_rows'][0]['donor_contact_index'],5)
        self.assertEqual(r['catalog_donor_index'],0);self.assertEqual(r['donor_contact_index'],5);self.assertNotIn('donor_index',r)
        P=list(D['P']);P[5]=(P[5][0],D['W'][7][1]);info,splice=A.contact_splice(S,D['F'],P,contact_rule='typed')
        self.assertEqual(info['selected_contact'],(4,4));self.assertEqual(info['last_geometric_contact'],(5,5));self.assertTrue(info['fulltype_seam'])
        fields,_=A.comparison_fields(S,D['W'],D['O'],D['F'],P,info,splice);self.assertFalse(fields['ROOT_positive_simple_first_h_in_zone'])

    def test_physical_equality_checked_before_sorting_even_with_aliases(self):
        model=copy.deepcopy(self.models[0]);typ=model['paths']['P'][0][2];model['table_NESW']['ALIAS']=model['table_NESW'][typ];model['rank']['ALIAS']=len(model['rank']);S=shift4_zs.system(model);P=hosts._word(model['paths']['P']);Q=list(P);Q[0]=(Q[0][0],'ALIAS')
        with patch.object(A.engine,'order_H',side_effect=AssertionError('sort must not determine equality')):self.assertEqual(A.relation(S,P,Q),'EQUAL')

    def test_unknown_comparison_is_counted_separately_from_counterexamples(self):
        out=A.summarize_rows({'native_O_rows':[{'catalog_donor_index':0,'bare_root_antecedent':True,'S_O_relation':'UNKNOWN_ORDER_ADAPTER'}],'broader_O_rows':[]})
        self.assertEqual(out['native_O_rows_counts']['bare_root_antecedent:UNKNOWN_ORDER_ADAPTER'],1);self.assertEqual(len(out['native_O_rows_unknown']),1);self.assertEqual(out['native_O_rows_exceptions'],[])

if __name__=='__main__':unittest.main()
