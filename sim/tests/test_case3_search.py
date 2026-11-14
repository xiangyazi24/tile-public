"""Search gates/preset metadata only; no scientific population in unit discovery."""
import copy
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import search,ord2


class Case3Search(unittest.TestCase):
    def candidate(self):
        return {'slot':0,'input_hash':'unit','description':{'name':'unit','types':{
            'seed':['a',None,None,None],'A':[None,'b','a',None],
            'B':['c',None,None,'b'],'C':[None,None,'c',None]},
            'seed':{'0,0':'seed'},'h':2,'ell2':1,'m':1,'zone':{'kind':'box','box':[0,2,0,2]}},
            'words':{'native':[[0,1,'A'],[1,1,'B'],[1,2,'C']]}}

    def test_presets_have_fixed_denominators_and_deterministic_proposals(self):
        for preset,count in ((1,1),(2,3),(3,15)):
            a=search.case3_candidates(ROOT,preset);b=search.case3_candidates(ROOT,preset)
            self.assertEqual(len(a),count);self.assertEqual(a,b)
            self.assertEqual([r['slot'] for r in a],list(range(count)))
        self.assertEqual([r['family'] for r in search.case3_candidates(ROOT,3)[:5]],['338','340','346-old','H0','H1-short'])

    def test_relaxed_does_not_require_frozen_frame_but_path_failure_is_first(self):
        c=self.candidate();r=search.evaluate_case3(c,seconds=1)
        self.assertFalse(r['frame_checks']['holds'])
        self.assertEqual(r['first_failure'],'REP_AND_FIRST_COMPLETE')
        c['words']['native'].append([0,1,'A'])
        r=search.evaluate_case3(c,seconds=1)
        self.assertEqual(r['first_failure'],'ORIGINALS_POSITIVE_SIMPLE_SEED_CLEAR_FIRST_H')

    def test_capped_call_and_observer_error_are_unknown(self):
        from sim.mw17 import hosts,engine
        with patch.object(engine,'rep_pairs',return_value=([{'i':0,'j':1}],{'index':0,'y':1,'sign':1,'col2':1})), \
             patch.object(hosts,'select_first_complete',return_value=(None,None,{'status':'UNKNOWN_CAPPED_BOUND'})):
            r=search.evaluate_case3(self.candidate(),seconds=1)
        self.assertEqual(r['status'],'UNKNOWN');self.assertEqual(r['first_failure'],'REP_AND_FIRST_COMPLETE_UNKNOWN')
        with patch.object(engine,'rep_pairs',side_effect=RuntimeError('unit bug')):
            r=search.evaluate_case3(self.candidate(),seconds=1)
        self.assertEqual(r['status'],'UNKNOWN');self.assertEqual(r['first_failure'],'MODEL_OR_OBSERVER_ERROR')

    def test_every_local_observer_premise_is_required(self):
        from sim.mw17 import hosts,engine,observe
        c=self.candidate();P=[(tuple(v[:2]),v[2]) for v in c['words']['native']]
        cert=dict(leaf='P4',E=P,**{k:True for k in ord2.GOOD_FIELDS})
        for field in ('prefix_reduction','older_cutoff_retained','inv_predecessors_blocked'):
            result={'stages':[{'stage':0,'item_pos':0,'action':'REPLAY','legal_prefix':True,'current_compatible_after':True}],
                'retained_records':[],'case3_observations':[{'stage':0,'item_pos':0,'older_item_pos':0,
                    'premises':{'complete_H':None,field:False}}]}
            with patch.object(engine,'rep_pairs',return_value=([{'i':0,'j':1}],{'index':0,'y':1,'sign':1,'col2':1})), \
                 patch.object(hosts,'select_first_complete',return_value=(0,cert,{'status':'FIRST_GOOD_PREFIX_COMPLETE','selected_bound':60})), \
                 patch.object(observe,'observe_history',return_value=result),patch.object(observe,'side_relation') as side:
                r=search.evaluate_case3(c,seconds=1)
            self.assertEqual(r['first_failure'],'STRICT_CASE3_PREMISE:'+field);side.assert_not_called()

    def test_witness_boundary_type_side_and_package_unknown(self):
        side={'original_witness':{'older_successor_index':10,'old_F_carries_full_prefix_through_witness':True},
              'retained':{'status':'TYPE_PRIORITY','epsilon_priority_side':'NON_PRIORITY'}}
        self.assertEqual(search._case3_local_verdicts(side,{'agreement_exists':True,'all_Q_fields':None},False,20),('LATE',None,None))
        side['retained']['status']='GEOMETRIC_TURN'
        self.assertEqual(search._case3_local_verdicts(side,{'agreement_exists':False},True,20),('EARLY',True,False))


if __name__=='__main__':unittest.main()
