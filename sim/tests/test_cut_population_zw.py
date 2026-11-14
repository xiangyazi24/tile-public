import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import cut_population_zw as P


class PopulationAccounting(unittest.TestCase):
    def test_constructor_storage_preserves_policy(self):
        entries=[{'index':0,'certificate':{'leaf':'P4','k':7}}]
        standard=P.bundle({'id':'std'},{'words':[]},entries)
        raw=P.bundle({'id':'raw'},{'words':[]},entries,'CROSS_LEAF_497')
        self.assertIn('result',standard)
        self.assertNotIn('calls',standard)
        self.assertEqual(P.normalize(standard)['constructor_provenance'],'STANDARD')
        self.assertEqual(P.normalize(raw)['constructor_provenance'],'CROSS_LEAF_497')

    def test_unfinished_descriptor_keeps_class_and_denominator(self):
        task={'uid':'486:R0-0-1','cohort':'486_new_canonical_vector',
              'source_metadata':{'geometry':{'cross_support':True}},'RNG':{'trial':1}}
        row=P.descriptor_row(task);row['status']='UNKNOWN_UNPROCESSED_JOB_BUDGET'
        self.assertEqual(row['input']['RNG'],{'trial':1})
        counts=P.aggregate([row])
        self.assertEqual(counts['C_m']['rows'],1)
        self.assertEqual(counts['C_m']['WIN_FULL_to_CUT']['UNKNOWN->UNKNOWN'],1)
        self.assertIn('cohort=486_new_canonical_vector;C_m',counts)

    def test_static_edges_retain_relation_witness_and_occurrences(self):
        H=[[((9,9),'native0')],[((8,8),'native1')]]
        calls={0:{'E':[[[0,0],'A'],[[1,0],'B']]},1:{'E':[[[0,0],'X'],[[1,0],'Y']]}}
        with patch.object(P.W,'full',side_effect=lambda s,t:t):
            graph=P.static_cut_counts(None,H,calls,{0:1,1:1},[2,3])
        self.assertEqual(graph['kW_lt_kP']['edges'],[[0,1]])
        self.assertEqual(graph['kW_ge_kP']['edges'],[[1,0]])
        self.assertEqual(graph['kW_lt_kP']['position_witnesses'],2)
        self.assertEqual(graph['kW_lt_kP']['first_witnesses'][0]['a'],0)
        row={'uid':'test','cohort':'test','status':'ADMITTED','static_cut_graph':graph}
        self.assertEqual(P.aggregate([row])['UNCLASSIFIED']['static_cut']['kW_lt_kP;ordered_edges'],1)

    def test_nested_cpu_budget_never_expands_outer(self):
        import signal
        with P.cpu_limit(.5):
            before=signal.getitimer(signal.ITIMER_PROF)[0]
            with P.cpu_limit(5):
                self.assertLessEqual(signal.getitimer(signal.ITIMER_PROF)[0],before+.01)
            self.assertLessEqual(signal.getitimer(signal.ITIMER_PROF)[0],before+.01)

    def test_partial_git_objects_are_original_and_readable(self):
        import tempfile
        import subprocess
        from pathlib import Path
        from sim.tools import package_cut_population_zw as package
        if not (ROOT / '.git').exists():
            self.skipTest('Historical Git object integration requires the source repository; exports have no Git history')
        historical=subprocess.run(['git','-C',str(ROOT),'cat-file','-e',
            'aa76105ac9cbf0f764fcb80e5da537549fcce576:sim/mw17/c3_ledger.py'],
            capture_output=True)
        if historical.returncode:
            self.skipTest('Historical Git evidence revision is unavailable in this clone')
        commit=subprocess.check_output(['git','-C',str(ROOT),'rev-parse','HEAD'],text=True).strip()
        files,manifest=package.git_evidence(ROOT,commit)
        with tempfile.TemporaryDirectory() as directory:
            for name,data in files.items():
                p=Path(directory)/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
            for rev,r in manifest['revisions'].items():
                data=subprocess.check_output(['git','-C',directory,'cat-file','-p',rev+':'+r['path']])
                self.assertEqual(package.sha(data),r['blob_sha256'])
            self.assertEqual(subprocess.check_output(['git','-C',directory,'rev-parse','HEAD'],text=True).strip(),commit)

    def test_input_manifest_root_alias_and_member_guard(self):
        import json
        from sim.tools import package_cut_population_zw as package
        support='plans/conj14/case3/505-support/'
        data=b'example saved data';inventory=b'{}'
        manifest={'entries':[{'archive_relative_path':'saved.json','bytes':len(data),'sha256':package.sha(data)}],
                  'inventory_sha256':package.sha(inventory)}
        raw=json.dumps(manifest).encode()
        files={support+'input-pack-manifest.json':raw,support+'input-inventory.json':inventory,'saved.json':data}
        package.validate_input_layout(files)
        self.assertEqual(files['input-pack-manifest.json'],raw)
        files['saved.json']=b'changed'
        with self.assertRaisesRegex(ValueError,'saved input member mismatch'):
            package.validate_input_layout(files)

    def test_packaged_I3_wrapper_boundary(self):
        import json
        import tempfile
        from pathlib import Path
        raw=P.normalize(json.loads((ROOT/'sim/fixtures/hosts/win-seed-zW-I3.json').read_text()))
        row={'uid':'test:I3','cohort':'test'}
        with tempfile.TemporaryDirectory() as directory:
            out=Path(directory)
            P.measure(raw,out/'vector.json.gz',row,{},out/'DAGs.json.gz')
        for mode,edges,every in [('FULL',5,False),('CUT',6,True)]:
            self.assertEqual((row['modes'][mode]['state_count'],row['modes'][mode]['edge_count'],
                              row['modes'][mode]['every_maximal_branch_wins']),(4,edges,every))
        self.assertFalse(row['nontrivial_FULL']);self.assertTrue(row['nontrivial_CUT'])
        for name in ('K-ORDER','C-ORDER/K'):
            self.assertTrue(row['orders'][name]['blocks_H_and_nonseed_nowhere_h'])
        self.assertEqual(sum(g['ordered_edges'] for g in row['static_cut_graph'].values()),0)
        self.assertEqual(P.aggregate([row])['C_m']['ALL_FULL_to_CUT']['FALSE->TRUE'],1)

    def test_trusted_integer_serialization_roundtrip(self):
        import json
        import sys
        previous=P.trusted_integer_json()
        try:
            value=10**5000+17
            self.assertEqual(json.loads(json.dumps({'code':value}))['code'],value)
        finally:
            if previous is not None:sys.set_int_max_str_digits(previous)

    def test_recovery_selects_only_failed_uids_and_preserves_prior_rows(self):
        import copy
        prior=[{'uid':'bad','status':'REJECTED_OR_SCHEMA_UNKNOWN','reason':'ValueError: Exceeds the limit (4300 digits)'},
               {'uid':'green','status':'ADMITTED','modes':{'FULL':{'status':'UNKNOWN_CAP'}}}]
        before=copy.deepcopy(prior)
        tasks=[{'uid':'green'},{'uid':'bad'}]
        selected,reused=P.select_recovery(tasks,['bad'],prior)
        self.assertEqual(selected,[{'uid':'bad'}]);self.assertEqual(reused,[prior[1]])
        self.assertEqual(prior,before)
        with self.assertRaisesRegex(ValueError,'restricted'):
            P.select_recovery(tasks,['green'],prior)
        with self.assertRaisesRegex(ValueError,'duplicate recovery'):
            P.select_recovery(tasks,['bad','bad'],prior)

    def test_reference_receipt_marks_missing_modes_and_keeps_inherited_I3(self):
        i3={'uid':'I3','input':{'file':'x/500-support/realization/473-I3.json'},'status':'ADMITTED','modes':{
            mode:{'status':'COMPLETE_EXACT_OWN_WORD_DAG','state_count':4,'edge_count':edges,'every_maximal_branch_wins':every}
            for mode,edges,every in [('FULL',5,False),('CUT',6,True)]}}
        bad={'uid':'deep','input':{'file':'x/497-support/fixtures/final-deep-S.json.gz'},'status':'REJECTED_OR_SCHEMA_UNKNOWN'}
        receipt=P.reference_receipt([i3,bad])
        self.assertTrue(receipt['I3_exact_pass'])
        self.assertEqual(len(receipt['references']),6)
        self.assertIn('deep',receipt['missing_or_nonadmitted'])
        self.assertEqual(receipt['references'][3]['status'],'MISSING_OR_NONADMITTED')

    def test_rank_view_restores_hashable_paths_without_mutating_storage(self):
        import copy
        census={'words':[{'path':[[[1,2],'A'],[[2,2],'B']],'metadata':'kept'}],'status':'COMPLETE_LOCAL_H'}
        before=copy.deepcopy(census);H=[[((1,2),'A'),((2,2),'B')]]
        view=P.rank_census_view(census,H)
        self.assertEqual(view['words'][0]['metadata'],'kept')
        self.assertEqual(tuple(view['words'][0]['path']),tuple(H[0]))
        self.assertIsInstance(hash(tuple(view['words'][0]['path'])),int)
        self.assertEqual(census,before)
        failed={'uid':'bad','status':'REJECTED_OR_SCHEMA_UNKNOWN','reason':"TypeError: unhashable type: 'list'"}
        selected,reused=P.select_recovery([{'uid':'bad'}],['bad'],[failed])
        self.assertEqual(selected,[{'uid':'bad'}]);self.assertEqual(reused,[])
        failed['modes']={'FULL':{'status':'UNKNOWN_CAP'}}
        with self.assertRaisesRegex(ValueError,'restricted'):
            P.select_recovery([{'uid':'bad'}],['bad'],[failed])
