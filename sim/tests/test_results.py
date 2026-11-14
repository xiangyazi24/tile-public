"""Public evidence boundary and required-component failure propagation.

The D8 test replays its saved literal records, then injects failures into the
requested diagnostics. It is not a new census or full-frame certification.
"""
import copy
import hashlib
import json
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.core import validate_trace
from sim.results import run_context, digest, validate_outcome
from sim.mw17 import engine, fixtures, harness, history, observe, ssselect, connectors
from sim.mw17.provenance import record_result, publish_result, component_failures
from sim.mw17.closure import enumerate_productions


class RunOutcomes(unittest.TestCase):
    def certified(self):
        # Placeholder words are legal glue labels; only evidence metadata treats
        # them as missing. This fixture also exercises sorted-JSON roundtrips.
        d={'name':'two-tiles','types':{'S':[None,'UNKNOWN',None,None],'T':[None,None,None,'UNKNOWN']},
           'seed':{'0,0':'S'},'rank':{'S':0,'T':1},'m':1,'h':10,'ell2':3,
           'zone':{'kind':'box','box':[-2,2,-2,2]}}
        S=harness.from_json(d);word=[((1,0),'T')]
        checked=validate_trace(S.physical_system,word)
        self.assertEqual(checked['actions'],['GROW'])
        self.assertEqual(checked['assembly'],{(0,0):'S',(1,0):'T'})
        scope='one literal two-tile trace, not production closure'
        sha=digest(checked)
        source=hashlib.sha256((ROOT/'sim/core/physical.py').read_bytes()).hexdigest()
        fixture={'status':'PASS','identity':'test_results.two-tile.expected',
                 'scope':scope,'evidence_sha256':sha}
        evidence={'claim':'MATCH','scope':scope,
          'witness_validation':dict(fixture,status='MATCH',identity='sim.core.validate_trace',validator_source_sha256=source,
                                   artifact={'container':'computation','path':[]}),
          'coverage':{'complete':True,'counts':{'checked_literal_births':1},'omitted_branches':[],
                      'stop_reasons':[],'required_components':[{'id':'literal_trace','required':True,'status':'MATCH'}]}}
        context=run_context({'description':d,'word':word},system=S,model_id='mw17-fixture',
            policy_id='literal-trace',parameters={'allow_agree':False},domain=scope,caps={'word_length':1})
        return publish_result(checked,context=context,fixture_test=fixture,evidence=evidence)

    def test_positive_complete_schema(self):
        result=self.certified()
        self.assertEqual(result['claim']['status'],'MATCH')
        self.assertIs(record_result(result),result)
        self.assertTrue(result['reproduction']['executable'])
        self.assertTrue(result['reproduction']['interpreter_version'])
        self.assertEqual(result['closure_status'],'NOT_COMPUTED')
        self.assertEqual(json.loads(json.dumps(result,sort_keys=True)),record_result(json.loads(json.dumps(result,sort_keys=True))))

    def test_nested_domain_placeholders_and_artifact_rejected(self):
        good=self.certified()
        for field in ('interpreter_version','executable','platform','compiler'):
            bad=copy.deepcopy(good);bad['reproduction'][field]='UNSUPPLIED'
            with self.assertRaises(ValueError,msg=field):record_result(bad)
        for field in ('full_seed','full_seed_sha256','types','aliases','dimension','temperature','rank','frame_and_allocation'):
            bad=copy.deepcopy(good);del bad['domain']['systems']['system'][field]
            with self.assertRaises(ValueError,msg=field):record_result(bad)
        for field in ('scope',):
            bad=copy.deepcopy(good);bad[field]='NOT_RUN'
            with self.assertRaises(ValueError):record_result(bad)
        bad=copy.deepcopy(good);bad['computation']['actions']=['not the checked trace']
        with self.assertRaises(ValueError):record_result(bad)
        bad=copy.deepcopy(good);bad['production_verdict']='CONFINED';bad['closure_status']='UNKNOWN'
        with self.assertRaises(ValueError):record_result(bad)

    def test_unsupported_input_has_no_partial_input_hash(self):
        S=engine.System('seed-only',{'S':(None,)*4},{(0,0):'S'},10,3,box=(-2,2,-2,2))
        got=observe.inspect_producers(S,dict(S.seed),[],[],admission_validator=object())
        self.assertEqual(got['claim']['status'],'UNKNOWN')
        self.assertIsNone(got['identity']['input_sha256'])
        self.assertEqual(got['computation']['status'],'ERROR')

    def test_reject_raw_claims_and_each_missing_field(self):
        for status in ('FOUND','COMPLETE','CONFINED','MATCH'):
            with self.assertRaises(ValueError):record_result({'status':status})
        good=self.certified()
        for field in ('versions','identity','reproduction','domain','caps','coverage',
                      'witness_validation','fixture_test','scope'):
            bad=copy.deepcopy(good);del bad[field]
            with self.assertRaises(ValueError,msg=field):record_result(bad)
        for field in ('input_sha256','semantic_system_sha256','policy_sha256','code_sha256'):
            bad=copy.deepcopy(good);bad['identity'][field]=None
            with self.assertRaises(ValueError,msg=field):record_result(bad)

    def test_not_run_unknown_version_and_required_failure_rejected(self):
        good=self.certified()
        for status in ('NOT_RUN','UNSUPPLIED'):
            bad=copy.deepcopy(good);bad['fixture_test']['status']=status
            bad['_provenance']['fixture_test']=bad['fixture_test']
            with self.assertRaises(ValueError):record_result(bad)
        bad=copy.deepcopy(good);bad['versions']['physical_semantics_version']='atam-global-strength/99.0.0'
        with self.assertRaises(ValueError):record_result(bad)
        for status in ('ERROR','UNKNOWN','UNSUPPLIED'):
            bad=copy.deepcopy(good);bad['coverage']['required_components'][0]['status']=status
            with self.assertRaises(ValueError):record_result(bad)
        bad=copy.deepcopy(good);bad['coverage']['complete']=False;bad['production_verdict']='CONFINED'
        with self.assertRaises(ValueError):record_result(bad)
        bad=copy.deepcopy(good);bad['fixture_test']['status']='NOT_RUN';bad['claim']['status']='UNKNOWN';bad['accepted_migration']=True
        with self.assertRaises(ValueError):record_result(bad)

    def test_default_public_has_no_unqualified_legacy_status(self):
        S=engine.System('seed-only',{'S':(None,)*4},{(0,0):'S'},10,3,box=(-2,2,-2,2))
        got=observe.inspect_replay(S,dict(S.seed),[],[],kind='other_aux')
        self.assertEqual(got['claim']['status'],'UNKNOWN')
        self.assertEqual(got['fixture_test']['status'],'NOT_RUN')
        self.assertNotIn('new_placements',got)
        self.assertEqual(got['computation']['new_placements'],0)
        validate_outcome(got)

    def test_escape_survives_incomplete_closure_with_actual_validation(self):
        d={'name':'east-ray','types':{'S':[None,'a',None,None],'T':[None,'a',None,'a']},
           'seed':{'0,0':'S'},'rank':{'S':0,'T':1},'m':1,'h':10,'ell2':3,
           'zone':{'kind':'box','box':[0,0,0,0]}}
        caps={'states_cap':2,'edges_cap':4,'tiles_cap':4,'seconds':.2,
              'validation_seconds':.2,'require_frame':False}
        raw=enumerate_productions(d,**caps,internal_computation=True)
        self.assertEqual(raw['closure_status'],'UNKNOWN')
        self.assertEqual(raw['production_verdict'],'ESCAPE')
        self.assertEqual(raw['raw']['summary']['first_outside']['placement'],((1,0),'T'))
        self.assertEqual(raw['validation']['status'],'MATCH')
        fixture={'status':'PASS','identity':'test_results.east-ray.expected-first-outside',
                 'evidence_sha256':digest(raw),'scope':'two-state cap and literal first outside (1,0)'}
        got=enumerate_productions(d,**caps,fixture_test=fixture)
        self.assertEqual((got['closure_status'],got['production_verdict']),('UNKNOWN','ESCAPE'))
        self.assertEqual(got['claim']['status'],'ESCAPE')
        self.assertEqual(got['caps']['states_cap'],2)

    def test_checked_escape_survives_only_optional_graph_validation_timeout(self):
        d={'name':'east-ray','types':{'S':[None,'a',None,None],'T':[None,'a',None,'a']},
           'seed':{'0,0':'S'},'rank':{'S':0,'T':1},'m':1,'h':10,'ell2':3,
           'zone':{'kind':'box','box':[0,0,0,0]}}
        caps={'states_cap':2,'edges_cap':4,'tiles_cap':4,'seconds':.2,
              'validation_seconds':0,'require_frame':False}
        raw=enumerate_productions(d,**caps,internal_computation=True)
        self.assertEqual(raw['validation'],{'status':'UNKNOWN','reason':'validation_time_cap',
                                           'outside_witness_checked':True})
        self.assertEqual(raw['raw']['summary']['first_outside']['placement'],((1,0),'T'))
        fixture={'status':'PASS','identity':'test_results.checked-escape-before-graph-timeout',
                 'evidence_sha256':digest(raw),'scope':'literal first outside (1,0) checked before graph timeout'}
        got=enumerate_productions(d,**caps,fixture_test=fixture)
        self.assertEqual((got['claim']['status'],got['closure_status'],got['production_verdict']),
                         ('ESCAPE','UNKNOWN','ESCAPE'))
        rows={row['id']:row for row in got['coverage']['required_components']}
        self.assertFalse(rows['closure_graph_validation']['required'])
        self.assertFalse(rows['computation.validation']['required'])
        self.assertEqual((rows['outside_witness']['required'],rows['outside_witness']['status']),(True,'MATCH'))
        # With no checked outside witness the same zero budget remains required.
        d['zone']['box']=[-2,2,-2,2]
        unknown=enumerate_productions(d,**caps)
        self.assertEqual(unknown['claim']['status'],'UNKNOWN')
        rows={row['id']:row for row in unknown['coverage']['required_components']}
        self.assertTrue(rows['closure_graph_validation']['required'])
        self.assertTrue(rows['computation.validation']['required'])

    def test_nested_errors_and_unknown_are_not_negative_predicates(self):
        values={'a':{'call_error':'bad raw call'},'b':{'status':'UNKNOWN(budget)'},
                'c':{'admission':{'status':'UNSUPPLIED'}},'d':{'status':'FAIL'},
                'e':{'status':'DOMAIN_EMPTY'},'f':{'complete':False}}
        rows=component_failures(values)
        self.assertEqual([x['status'] for x in rows],['ERROR','UNKNOWN','UNSUPPLIED'])
        self.assertEqual(harness.status3(True,['required error'],'first'),'UNKNOWN')

    def test_required_selector_connector_fail_on_existing_D8_residual(self):
        saved=fixtures.read('d8/certificate.json');S=fixtures.system('d8')
        H=[[(tuple(p),t) for p,t in word] for word in saved['complete_ordered_H']]
        alpha=dict(S.seed)
        for row in saved['history']:
            domain=saved['all_calls'][row['H_index']]
            call=next(c for c in domain if [c['i'],c['j']]==row['pair'])
            _,alpha=engine.replay(S,alpha,[(tuple(p),t) for p,t in call['E']])
        self.assertFalse(engine.conflicts(alpha,H[saved['residual']['P_H_index']]))
        residual={'SCFPE_1_protected_departures':[], 'SCFPE_2_exchanges_superset':[],
                  'SCFPE_2_exchanges_kernel':[], 'SCFPE_3_escape_in_alpha':False,
                  'saved_literal_residual':saved['residual']}
        rep={'census':{'H_count':6},'outcome':'saved D8 literal surviving stage',
             'paths':[{'lemma_5_10':{'leaf':'P4'}}], 'history':[{'f_s':59},{'f_s':54}],
             'residual':residual,'local_residuals':[], '_ctx':{'items':[],'certs':[]}}
        context={'S':S,'escapes':[],'escape_last':[]}
        with patch.object(history,'run_policy',return_value=([rep],{'truncated':False,'assignments':1},context)), \
             patch.object(connectors,'run_all',side_effect=RuntimeError('forced connector failure')), \
             patch.object(ssselect,'run_select',side_effect=RuntimeError('forced selector failure')):
            got=harness.evaluate(fixtures.description('d8'),with_ss=False,wall=1)
        self.assertEqual(got['computation']['level'],'L5')
        self.assertEqual(got['computation']['status3'],'UNKNOWN')
        self.assertEqual(got['claim']['status'],'UNKNOWN')
        statuses={r['id']:r['status'] for r in got['coverage']['required_components']}
        self.assertEqual(statuses['connectors'],'ERROR')
        self.assertEqual(statuses['ssselect'],'ERROR')
        self.assertIn('selector_max_pairs',got['caps'])
        self.assertIn('lemma_510_box_periods',got['caps'])


if __name__=='__main__':unittest.main()
