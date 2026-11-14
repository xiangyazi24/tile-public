"""Fixed-call freezing, chronological failure and carrier membership guards."""
import unittest
import subprocess
import copy
import hashlib
from unittest.mock import patch
from _support import ROOT, require_integration_inputs
from sim.mw17 import actual_history as ah,complete_old_rows as rows,endpoint_p8a_rows,hosts,shift4_zs


class FrozenDomain(unittest.TestCase):
    def setUp(self):
        self.model=endpoint_p8a_rows.endpoint_host(13);self.S=shift4_zs.system(self.model)
        self.O=hosts._word(self.model['paths']['O']);self.P=hosts._word(self.model['paths']['P'])

    def test_every_call_is_settled_before_either_chronology(self):
        words=[{'path':self.O},{'path':self.P}];events=[]
        def call(S,D,index,word):
            self.assertEqual(D,tuple(r['path'] for r in words));events.append(('call',index))
            return {'catalog_index':index,'pair':None,'REP_count':0,'certificate':None}
        def chron(S,catalog,skip,model):
            self.assertEqual(len(catalog['fixed_calls']),2);events.append(('chronology',skip))
            return {'status':'FIRST_MISSING_FIXED_RECORD_NO_REP','steps':[]}
        with patch.object(ah,'local_first_height',return_value={'status':'COMPLETE_LOCAL_H','words':words}),patch.object(ah,'ordered_catalog',return_value=({'status':'COMPLETE_LOCAL_ORDER','indices':[0,1]},[(0,self.O,None),(1,self.P,None)])),patch.object(ah,'one_fixed_call',side_effect=call),patch.object(rows,'chronology',side_effect=chron),patch.object(rows.c3_ledger,'evaluate',return_value={'fields':{'R_prefork':{'fires':True},'T3_conflict':{'fires':True}}}):
            out=rows.audit_model(self.model)
        self.assertEqual(events,[('call',0),('call',1),('chronology',True),('chronology',False)])
        self.assertEqual(out['fixed_call_counts'],{'NO_REP':2})
        self.assertEqual(out['independent_ledger_fires'],['T3_conflict'])
        self.assertFalse(out['frame_checks']['holds'])
        self.assertIsNotNone(out['first_seed_cross_violation'])

    def test_missing_record_never_skips_to_later_word(self):
        catalog={'census':{'words':[{'path':self.O},{'path':self.P}]},'order':{'indices':[0,1]},'fixed_calls':[{'catalog_index':n,'certificate':None,'pair':None,'REP_count':0} for n in (0,1)]}
        with patch.object(rows,'replay_literal') as replay:
            out=rows.chronology(self.S,catalog,skip=True,model=self.model)
        self.assertEqual(out['first_failed_rank'],0);self.assertEqual(len(out['steps']),1);replay.assert_not_called()

    def test_incomplete_catalog_does_not_claim_frozen_calls(self):
        with patch.object(ah,'local_first_height',return_value={'status':'UNKNOWN_CAP','words':[]}),patch.object(rows.c3_ledger,'evaluate',return_value={'fields':{}}),patch.object(ah,'one_fixed_call') as call:
            out=rows.audit_model(self.model)
        self.assertEqual(out['status'],'UNKNOWN_PARTIAL');self.assertFalse(out.get('all_calls_frozen_before_replay',False));call.assert_not_called()

    def test_phase_cap_stays_unknown_even_with_ledger_flags(self):
        with patch.object(ah,'local_first_height',side_effect=TimeoutError('UNKNOWN_PHASE_CPU_CAP')),patch.object(rows.c3_ledger,'evaluate',return_value={'fields':{'R_prefork':{'fires':True}}}):
            out=rows.audit_model(self.model)
        self.assertEqual(out['status'],'UNKNOWN_PARTIAL');self.assertEqual(out['independent_ledger_fires'],[])

    def test_target_conjunction_does_not_count_partial_shape(self):
        target=rows.conjunction({'requested_inequality':True,'complete_old':False,'SIDE_FP':None})
        self.assertFalse(target['active']);self.assertEqual(target['missing'],['complete_old','SIDE_FP'])
        self.assertEqual(target['unsupplied'],['SIDE_FP'])

    def test_inapplicable_geometry_does_not_make_settled_RT_unknown(self):
        words=[{'path':self.O}]
        fields={n:{'fires':False,'status':'MEASURED'} for n,g,_ in rows.c3_ledger.FIELDS if g in rows.c3_ledger.KILL_GROUPS}
        fields['G_truncation_side']={'fires':None,'status':'UNSUPPLIED'}
        with patch.object(ah,'local_first_height',return_value={'status':'COMPLETE_LOCAL_H','words':words}),patch.object(ah,'ordered_catalog',return_value=({'status':'COMPLETE_LOCAL_ORDER','indices':[0]},[(0,self.O,None)])),patch.object(ah,'one_fixed_call',return_value={'catalog_index':0,'pair':None,'REP_count':0,'certificate':None}),patch.object(rows,'chronology',return_value={'status':'FIRST_MISSING_FIXED_RECORD_NO_REP','steps':[]}),patch.object(rows.c3_ledger,'evaluate',return_value={'fields':fields}):
            out=rows.audit_model(self.model)
        self.assertEqual(out['status'],'MEASURED_LOCAL_FIELDS')
        self.assertEqual(out['local_ledger_unknown_fields'],[])
        self.assertEqual(out['raw_geometry_missing_fields'],['G_truncation_side'])

    def test_batch_contract_has_single_bounded_sequential_allocation(self):
        require_integration_inputs('sim/tools/run_complete_old_rows.sbatch',
            reason='Private batch deployment script is not part of the simulator distribution')
        script=ROOT/'sim/tools/run_complete_old_rows.sbatch'
        subprocess.run(['bash','-n',str(script)],check=True)
        text=script.read_text()
        self.assertIn('#SBATCH --mem=4G',text)
        self.assertIn('460-E1 460-E2 460-E3 460-E4 460-P12 460-P13 460-P14',text)
        self.assertIn('--source-commit "$commit"',text)
        self.assertIn('--wall-seconds 110',text)
        self.assertIn('findmnt -n -o FSTYPE',text)
        self.assertIn('export TMPDIR=',text)
        self.assertIn("bash -c 'time -p python3",text)
        self.assertNotIn('/usr/bin/time',text)
        self.assertIn('runtime_missing=%s',text)
        self.assertIn('runtime/bin/rg',text)
        self.assertIn("manifest['files']['bin/rg']",text)
        self.assertIn('mode == ledger-resume',text)
        self.assertIn('--resume-sha256',text)
        self.assertIn('single_host == 460-P14-only',text)
        self.assertNotIn('rm -',text)

    def test_named_O_maps_to_reached_history_ID_or_remains_unsupplied(self):
        for prior,expected in (([{'id':'H9','named_words':['O']}],'H9'),([],None)):
            with patch.object(rows.carrier_matrix,'carrier_query',return_value={'selected_differs_named_old':False if expected else True}) as query:
                result=rows.carrier_minimum(self.S,self.P,[],0,dict(self.S.seed),prior,10)
            self.assertEqual(query.call_args.kwargs['named_old'],expected)
            self.assertEqual(result['named_old_mapping']['history_id'],expected)
            if expected is None:
                self.assertIsNone(result['selected_differs_named_old'])
                self.assertEqual(result['named_old_mapping']['status'],'UNSUPPLIED_O_NOT_REACHED')
            else:self.assertFalse(result['selected_differs_named_old'])

    def resume_fixture(self):
        fixed=b'caps = {**CAPS, **EXTENDED_CAPS, **(caps or {})}'
        legacy=b'caps = dict(CAPS, **EXTENDED_CAPS, **(caps or {}))'
        code=(ROOT/'sim/mw17/c3_ledger.py').read_bytes()
        manifest={'sim/mw17/engine.py':'unchanged',
                  'sim/mw17/c3_ledger.py':hashlib.sha256(code.replace(fixed,legacy,1).replace(b"out[lab] = cert if cert is None or 'E' not in cert else dict(cert, E=_w(cert['E']))",b"out[lab] = None if cert is None else dict(cert, E=_w(cert['E']))",1)).hexdigest()}
        pinned={'source_commit':rows.HISTORICAL_SOURCE,'source_stable':True,
                'source_before_import':manifest,'source_before':manifest,'source_after':manifest,
                'input_sha256':'fixture-pin','result':{'model_sha256':rows.digest(self.model),
                'caps':dict(rows.DEFAULT_CAPS),'all_calls_frozen_before_replay':True,
                'catalog':{'census':{'status':'COMPLETE_LOCAL_H','words':[{'path':self.O}]},
                  'order':{'status':'COMPLETE_LOCAL_ORDER','indices':[0]},
                  'fixed_calls':[{'catalog_index':0,'certificate':None}]},
                'chronologies':{'ledger_SKIP':{},'source_every_E':{}}}}
        return pinned,manifest

    def test_real_ledger_cap_API_reaches_system_after_override_merge(self):
        class AfterMerge(Exception):pass
        with patch.object(rows.c3_ledger.shift4_zs,'system',side_effect=AfterMerge):
            with self.assertRaises(AfterMerge):
                rows.c3_ledger.evaluate(self.model,caps={'catalog_nodes':10,'catalog_seconds':1,'catalog_words':5},extended=True)

    def test_resume_rejects_unpaid_or_changed_inputs_and_physics(self):
        pinned,manifest=self.resume_fixture()
        self.assertEqual(rows.validate_resume(self.model,pinned,'fixture-pin',current_sources=manifest)['status'],'MATCH_PAID_PREFIX')
        for mutation in ('source','input','catalog','calls','physics'):
            bad=copy.deepcopy(pinned);current=dict(manifest)
            if mutation=='source':bad['source_stable']=False
            if mutation=='input':bad['input_sha256']='changed'
            if mutation=='catalog':bad['result']['catalog']['census']['status']='UNKNOWN_CAP'
            if mutation=='calls':bad['result']['catalog']['fixed_calls']=[]
            if mutation=='physics':current['sim/mw17/engine.py']='changed'
            with self.subTest(mutation=mutation),self.assertRaises(ValueError):
                rows.validate_resume(self.model,bad,'fixture-pin',current_sources=current)

    def test_resume_does_not_repeat_settled_census_calls_or_chronologies(self):
        pinned,manifest=self.resume_fixture();before=copy.deepcopy(pinned)
        def finish(model,out,caps):out.update(ledger={'fields':{}},status='UNKNOWN_PARTIAL')
        with patch.object(rows,'source_manifest',return_value=manifest),patch.object(rows,'finish_ledger',side_effect=finish),patch.object(ah,'local_first_height') as census,patch.object(ah,'one_fixed_call') as call,patch.object(rows,'chronology') as chronology:
            result=rows.resume_ledger(self.model,pinned,'fixture-pin')
        self.assertEqual(pinned,before)
        self.assertEqual(result['catalog'],before['result']['catalog'])
        self.assertEqual(result['chronologies'],before['result']['chronologies'])
        census.assert_not_called();call.assert_not_called();chronology.assert_not_called()

    def test_ledger_TypeError_becomes_unknown_checkpoint(self):
        out={}
        with patch.object(rows.c3_ledger,'evaluate',side_effect=TypeError('API boundary')):
            rows.finish_ledger(self.model,out,rows.DEFAULT_CAPS)
        self.assertEqual(out['ledger']['status'],'UNKNOWN')
        self.assertIn('TypeError',out['ledger']['error'])

    def test_stage_certificates_preserves_ESCAPE_without_E(self):
        cert={'leaf':'ESCAPE','reason':'P6: backward word completes'}
        catalog={'census':{'words':[{'path':self.O}]},'fixed_calls':[{'catalog_index':0,'certificate':cert}]}
        result=rows.c3_ledger.stage_certificates(self.S,catalog,{'O':self.O})
        self.assertIs(result['O'],cert)
        self.assertNotIn('E',result['O'])


if __name__=='__main__':unittest.main()
