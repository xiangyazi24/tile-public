"""Synthetic summaries test formulas; they are not physical class examples."""
import copy
import json
import tempfile
from pathlib import Path
from unittest.mock import patch
import unittest
from _support import ROOT
from sim.mw17 import harness
from sim.mw17.zone_schedule import pumped_departure,summarize_population,run_diagnostic
from sim.mw17.n2_population import evaluate_description


def fixture():
    d={'name':'formula-only','types':{'T':[None,'a',None,'a']},'seed':{'-2,0':'T'},
       'm':8,'h':80,'ell2':1,'zone':{'kind':'flippedL','m':8,'N':16}}
    O=[((0,0),'T'),((1,0),'T'),((2,0),'T'),((2,1),'T'),((3,1),'T'),((3,0),'T')]
    Q=[((x,0),'T') for x in range(6)]
    H=Q[:4]+[((3,1),'T'),((4,1),'T')]
    cert={'i':0,'j':2,'k':2,'leaf':'P4','Q':Q,'E':Q}
    hc={'i':0,'j':2,'k':2,'leaf':'P4','E':H}
    run={'assignment':[0,0],'stages':[{'stage':1,'item_pos':1,'action':'REPLAY'}],
         'retained_records':[{'stage':0,'item_pos':0,'record_id':['ORD2',0,0],'F':Q}],
         'final_alpha':Q,'schedule_complete':False}
    row={'description':d,'H':{'complete':True,'count':2},
         'actual_order':[{'original_H_id':10,'word':O},{'original_H_id':11,'word':H}],
         'raw_calls':[{'item_pos':0,'pair_index':0,'certificate':cert},
                      {'item_pos':1,'pair_index':0,'certificate':hc}], 'histories':[run]}
    return row


class ZoneSchedule(unittest.TestCase):
    def test_raw_population_default_export_is_unchanged(self):
        d={'name':'raw-export-control','types':{'S':[None,'a',None,None],
           'T':[None,'b',None,'a'],'V':['c',None,None,'b'],'U':[None,None,'c',None]},
           'seed':{'0,0':'S'},'m':1,'h':1,'ell2':3,
           'zone':{'kind':'box','box':[-2,2,-2,2]}}
        default=evaluate_description(d,census_cap=20,run_selector=False)
        raw=evaluate_description(d,census_cap=20,run_selector=False,json_safe=False)
        self.assertEqual(default,json.loads(json.dumps(raw,default=list)))
        self.assertIsInstance(default['H']['members'][0]['path'][0][0],list)
        self.assertIsInstance(raw['H']['members'][0]['path'][0][0],tuple)

    def test_population_memory_error_keeps_census_checkpoint(self):
        d={'name':'checkpoint','types':{'S':[None,'a',None,None],
           'T':[None,None,None,'a']},'seed':{'0,0':'S'},'m':1,'h':10,
           'ell2':1,'zone':{'kind':'box','box':[-2,2,-2,2]}}
        with tempfile.TemporaryDirectory() as directory:
            checkpoint=Path(directory)/'census.json'
            with patch('sim.mw17.zone_schedule.evaluate_description',side_effect=MemoryError('synthetic')) as evaluate:
                out=run_diagnostic(d,seconds=3,census_cap=20,checkpoint_path=checkpoint)
            self.assertEqual(out['status'],'UNKNOWN')
            self.assertEqual(out['census']['status'],'COMPLETE')
            self.assertEqual(out['census']['prefixes'],1)
            self.assertEqual(json.loads(checkpoint.read_text())['census'],out['census'])
            self.assertFalse(evaluate.call_args.kwargs['json_safe'])
            self.assertEqual(evaluate.call_args.kwargs['pair_cap'],1)
            self.assertEqual(evaluate.call_args.kwargs['assignment_cap'],1)

    def test_exact_Q_and_formula_are_both_required(self):
        row=fixture();S=harness.from_json(row['description'])
        O=row['actual_order'][0]['word'];c=row['raw_calls'][0]['certificate'];E=c['E']
        self.assertTrue(pumped_departure(S,O,E,c,3)['holds'])
        self.assertFalse(pumped_departure(S,O,E,c,2)['holds'])
        modified=copy.deepcopy(c);modified['Q'][3]=((9,0),'T')
        self.assertFalse(pumped_departure(S,O,E,modified,3)['holds'])
        modified=copy.deepcopy(c);modified['E'][3]=((9,0),'T');modified['Q']=modified['E']
        check=pumped_departure(S,O,modified['E'],modified,3)
        self.assertTrue(check['Q_prefix_matches'])
        self.assertFalse(check['direct_pump_node_matches'])
        self.assertFalse(check['holds'])
        for leaf in ['P8a','P9']:
            modified=copy.deepcopy(c);modified['leaf']=leaf;modified.pop('Q')
            self.assertFalse(pumped_departure(S,O,E,modified,3)['holds'])

    def test_inward_observations_are_not_system_counts(self):
        row=fixture();row['histories']*=2
        out=summarize_population(row)
        self.assertEqual(out['inward_pumped_observation_count'],2)
        self.assertIs(out['system_has_inward_pumped_witness'],True)
        self.assertEqual(out['observation_count'],2)
        witness=out['candidates'][0]
        self.assertTrue(witness['pumped_departure_retained'])
        self.assertTrue(witness['fork_on_retained_pumped_branch'])
        self.assertTrue(witness['H_live'])
        self.assertIsNone(witness['every_native_blocked_final'])

    def test_actual_carrier_visible_index_and_class(self):
        row=fixture();c=row['raw_calls'][0]['certificate']
        F=[((-1,1),'T'),((-1,0),'T')]+c['E']
        c['E']=F;row['histories'][0]['retained_records'][0]['F']=F
        witness=summarize_population(row)['candidates'][0]
        self.assertEqual(witness['native_O_visible_edge']['index'],0)
        self.assertEqual(witness['carrier_visible_edge']['index'],2)
        self.assertEqual(witness['H_first_typed_fork']['f'],2)
        self.assertTrue(witness['inward'])
        self.assertFalse(witness['pumped_departure_retained'])
        # A carrier crossing at a different height cannot enter this class.
        shifted=[((p[0],p[1]+2),t) for p,t in F]
        row['histories'][0]['retained_records'][0]['F']=shifted
        self.assertEqual(summarize_population(row)['observation_count'],0)

    def test_mu_zero_based_first_conflicting_E_node(self):
        row=fixture();hc=row['raw_calls'][1]['certificate']
        row['description']['types']['U']=['b',None,None,None]
        hc['E']=hc['E'][:3]+[(hc['E'][3][0],'U')]+hc['E'][4:]
        witness=summarize_population(row)['candidates'][0]
        self.assertEqual(witness['mu_H'],3)
        self.assertEqual(witness['b'],3)
        self.assertTrue(witness['b_le_mu'])
        self.assertFalse(witness['b_lt_mu'])


if __name__=='__main__':unittest.main()
