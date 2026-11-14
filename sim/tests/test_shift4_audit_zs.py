"""Fixed selector/cap behavior only; no closure or enclosing-call science."""
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import engine,ord2,shift4_audit_zs as audit


class Shift4Audit(unittest.TestCase):
    def good(self,i,j,k):
        return {'pair':{'i':i,'j':j},'certificate':dict(leaf='P4',k=k,**{f:True for f in ord2.GOOD_FIELDS})}

    def test_first_and_latest_only_choose_good_not_raw_escape(self):
        rows=[{'pair':{'i':0,'j':1},'certificate':{'leaf':'ESCAPE','reason':'P1: pump leaves the zone'}},
              self.good(2,8,8),self.good(3,9,9),self.good(1,9,9)]
        self.assertEqual(audit.choose_good(rows,'first_complete')['pair'],{'i':2,'j':8})
        self.assertEqual(audit.choose_good(rows,'latest_cutoff')['pair'],{'i':1,'j':9})
        self.assertIsNone(audit.choose_good(rows[:1],'first_complete'))

    def test_no_good_call_never_becomes_a_current_retained_reference(self):
        S=engine.System('no-current-record',{'T':[None,'g',None,'g']},{(0,0):'T'},1,3,box=(0,5,0,1))
        P=[((1,0),'T'),((2,0),'T')];classified={'P':{'complete':True,'calls':[
            {'pair':{'i':0,'j':1},'certificate':{'leaf':'ESCAPE','reason':'P1: pump leaves the zone'}}]}}
        r=audit.schedule(S,{'P':P},classified,'latest_cutoff')
        self.assertEqual(r['status'],'NO_CONCLUSION2_RECORD_FOR_UNBLOCKED_WORD')
        self.assertEqual(r['stages'],[])
        self.assertFalse(r['finite_postfork_survivor'])

    def test_unsettled_catalog_stays_unknown_before_any_call(self):
        S=engine.System('cap',{'T':[None,'g',None,'g']},{(0,0):'T'},1,3,box=(0,5,0,1))
        P=[((1,0),'T'),((2,0),'T')]
        with patch.object(engine,'rep_pairs',return_value=([{'i':0,'j':1}],{'sign':1})),\
             patch.object(audit.choices,'compare_catalogs',return_value={'status':'MATCH'}),\
             patch.object(audit.choices,'call_with_bounds',side_effect=AssertionError('cap must prevent call')):
            r=audit.classify(S,{'P':P},deadline=float('inf'),pair_cap=0)
        self.assertFalse(r['P']['complete']);self.assertEqual(r['P']['calls'],[])


if __name__=='__main__':unittest.main()
