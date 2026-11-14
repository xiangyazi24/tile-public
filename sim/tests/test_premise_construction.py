"""Small source-formula controls; no population or H-completeness claim."""
import unittest
from unittest.mock import patch

from _support import ROOT
from sim.mw17 import engine, harness
from sim.mw17.premise_construction import check_e_construction, check_order


def fixture():
    d={'name':'E-formula-control','types':{'T':['g']*4,'U':['g','g','x','g']},
       'seed':{'0,0':'T'},'m':1,'h':10,'ell2':3,
       'zone':{'kind':'flippedL','m':1,'N':16}}
    S=harness.from_json(d)
    A=[((1,0),'T'),((2,0),'T'),((3,0),'T'),((4,0),'T')]
    A += [((4,y),'T') for y in range(1,11)]
    E=[((1,0),'T'),((2,0),'T'),((3,0),'U'),((3,1),'T'),((2,1),'T')]
    z=((2,0),'T');g=engine.ell_glue(A,3)
    pair={'i':1,'j':2,'delta':(1,0),'label':'g'}
    c={'leaf':'P4','i':1,'j':2,'k':1,'E':E,'z':z,'z_Q':z,'D':E[2:]+[z]}
    H={'complete':True,'members':[{'seed_parent':(0,0),'path':A}]}
    return S,H,[(0,A,g)],{0:{'pair':pair,'certificate':c}},c


class PremiseConstructionTests(unittest.TestCase):
    def test_direct_conclusions_ignore_missing_good_flags(self):
        S,H,items,calls,c=fixture()
        with patch.object(engine,'lemma_510',return_value=c):
            result=check_e_construction(S,H,items,calls)
        self.assertEqual(result['status'],'HOLDS',result)

    def test_literal_2ii_witness_is_not_hidden_by_good_flags(self):
        S,H,items,calls,c=fixture()
        # Remove the blocking type conflict: native now turns right away from
        # E's north turn while preserving cutoff visibility and no lower ell.
        c['E'][2]=((3,0),'T');c['D']=c['E'][2:]+[c['z']]
        c.update({f:True for f in ('EC','E_same_ell_glue','E_nowhere_h')})
        with patch.object(engine,'lemma_510',return_value=c):
            result=check_e_construction(S,H,items,calls)
        self.assertEqual(result['status'],'FAILS')
        witness=result['evidence']['witness']
        self.assertEqual((witness['conclusion'],witness['native_H_id']),('2ii',0))

    def test_unavailable_complete_H_fails(self):
        S,H,items,calls,c=fixture();H['complete']=False
        self.assertEqual(check_e_construction(S,H,items,calls)['status'],'FAILS')

    def test_omitted_native_and_wrong_delta_fail(self):
        S,H,items,calls,c=fixture()
        self.assertEqual(check_e_construction(S,H,[],{})['status'],'FAILS')
        calls[0]['pair']['delta']=(2,0)
        result=check_e_construction(S,H,items,calls)
        self.assertEqual(result['status'],'FAILS')
        self.assertIn('delta',result['reason'])

    def test_installed_word_must_match_original_construction(self):
        S,H,items,calls,c=fixture()
        regenerated=dict(c,E=c['E'][:-1])
        with patch.object(engine,'lemma_510',return_value=regenerated):
            result=check_e_construction(S,H,items,calls)
        self.assertEqual(result['status'],'FAILS')
        self.assertEqual(result['evidence']['evidence_kind'],'VIOLATION')

    def test_endpoint_departure_is_a_2ii_witness(self):
        # MW17 L1324: Conclusion 2(ii) ranges over a <= |D|-2, so a native that leaves at E's last
        # tile and turns from E+z is a candidate R; this one is not hidden and has no lower ell glue.
        S,H,items,calls,c=fixture()
        A=c['E']+[((2,y),'T') for y in range(2,11)]
        H['members'][0]['path']=A
        items=[(0,A,engine.ell_glue(A,S.ell2))]
        with patch.object(engine,'lemma_510',return_value=c) as original:
            result=check_e_construction(S,H,items,calls)
        self.assertEqual(result['status'],'FAILS',result)
        self.assertEqual((result['evidence']['witness']['conclusion'],result['evidence']['witness']['departure_index']),('2ii',4))
        self.assertEqual(original.call_args.kwargs['box_periods'],float('inf'))

    def test_order_checks_actual_stages(self):
        S,H,items,_,_=fixture()
        self.assertEqual(check_order(S,H,items,{'status':'COMPLETE','stages':[{'item_pos':0}]})['status'],'HOLDS')
        self.assertEqual(check_order(S,H,items,{'status':'COMPLETE','stages':[]})['status'],'FAILS')

    def test_reversed_clause_b_is_rejected_in_actual_replay(self):
        S,_,_,_,_=fixture()
        P=[((1,0),'T'),((2,0),'T'),((3,0),'T'),((3,1),'T')]
        Q=[((1,0),'T'),((2,0),'T'),((2,1),'T'),((3,1),'T')]
        H={'complete':True,'members':[{'path':P},{'path':Q}]}
        with engine.clause_b_reversed():
            actual=engine.order_H(S,H['members'])
            result=check_order(S,H,actual,{'status':'COMPLETE','stages':[{'item_pos':0},{'item_pos':1}]})
        self.assertEqual(result['status'],'FAILS')
        formal=engine.order_H(S,H['members'])
        self.assertEqual(check_order(S,H,formal,{'status':'COMPLETE','stages':[{'item_pos':0},{'item_pos':1}]})['status'],'HOLDS')


if __name__=='__main__':unittest.main()
