"""Finite-D RELAXED observation helpers: leaf classes, complete-coverage selection, bound raising, split passes."""
import json
import copy
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import hosts,harness,engine

H2_LEGACY=json.loads((ROOT/'sim/fixtures/hosts/h2_long_hook.json').read_text())
# Preserve historical fixture bytes. Guard/scheduling controls use an explicit
# derived input with the repaired printed line K(3m+1)+m+3/2; no fixture rewrite.
H2=copy.deepcopy(H2_LEGACY)
H2['ell2']=2*H2['K']*(3*H2['m']+1)+2*H2['m']+3



class FiniteD(unittest.TestCase):
    def test_legacy_frame_is_rejected_without_rewriting_fixture(self):
        self.assertEqual((H2_LEGACY['ell2'], H2['ell2']), (193, 189))
        self.assertEqual(json.loads((ROOT/'sim/fixtures/hosts/h2_long_hook.json').read_text()), H2_LEGACY)
        result=hosts.run_finite_d(H2_LEGACY, discover=False,
            supplied_words={'native':H2_LEGACY['native_word']}, word_range=(0,0))
        self.assertEqual(result['first_missing'], 'FRAME_VALIDATION_FAILURE')
        self.assertFalse(result['frame']['holds'])

    def test_classify_call_leaf_classes(self):
        self.assertEqual(hosts.classify_call({'leaf':'ESCAPE','reason':'P1: pump leaves the zone'}),'ESCAPE_P1')
        self.assertEqual(hosts.classify_call({'leaf':'ESCAPE','reason':'P2: pump reaches height h'}),'ESCAPE_P2')
        self.assertEqual(hosts.classify_call({'leaf':'ESCAPE','reason':'P1: pump exceeds declared period bound'}),'CAPPED_UNKNOWN')
        self.assertEqual(hosts.classify_call({'leaf':'ESCAPE','reason':'P6: backward word completes / leaves zone / reaches h'}),'ESCAPE_P7_COMPLETE')
        self.assertEqual(hosts.classify_call({'leaf':'ESCAPE','reason':'P9: forward word completes / leaves zone / reaches h'}),'ESCAPE_P9_COMPLETE')
        self.assertEqual(hosts.classify_call({'leaf':'P4'}),'ENCLOSING_P4_NOT_GOOD')

    def test_bound_raised_only_for_capped_call(self):
        pairs=[{'i':0,'j':1,'delta':(1,0)},{'i':0,'j':2,'delta':(1,0)}]
        seen=[]
        def fake(S,H,A,pair,g,box_periods=60):
            seen.append((pair['j'],box_periods))
            if pair['j']==1 and box_periods<600:return {'leaf':'ESCAPE','reason':'P1: pump exceeds declared period bound'}
            return {'leaf':'ESCAPE','reason':'P1: pump leaves the zone'}
        with patch.object(engine,'lemma_510',fake):
            chosen,cert,s=hosts.select_first_complete(None,[],[],None,pairs)
        self.assertIsNone(chosen);self.assertEqual(s['status'],'COMPLETE_PAIR_COVERAGE')
        self.assertEqual(seen,[(1,60),(1,600),(2,60)])
        self.assertEqual(s['bound_raised_calls'][0]['bound_used'],600)
        self.assertEqual(s['class_counts'],{'ESCAPE_P1':2});self.assertEqual(s['pairs_examined'],2)

    def test_still_capped_is_unknown_not_escape(self):
        pairs=[{'i':0,'j':1,'delta':(1,0)},{'i':0,'j':2,'delta':(1,0)}]
        cap={'leaf':'ESCAPE','reason':'P1: pump exceeds declared period bound'}
        with patch.object(engine,'lemma_510',lambda *a,**k:cap):
            chosen,cert,s=hosts.select_first_complete(None,[],[],None,pairs,bounds=(60,600))
        self.assertIsNone(chosen);self.assertEqual(s['status'],'UNKNOWN_CAPPED_BOUND')
        self.assertEqual(s['pairs_examined'],1)

    def test_first_good_is_least_j_i_prefix_not_full_coverage(self):
        pairs=[{'i':0,'j':9},{'i':2,'j':5},{'i':1,'j':5},{'i':0,'j':5}]
        seen=[]
        good=dict(leaf='P4',**{field:True for field in hosts.ord2.GOOD_FIELDS})
        def call(S,H,P,pair,g,**kw):
            seen.append((pair['j'],pair['i']))
            return good if pair['i']==1 else {'leaf':'ESCAPE','reason':'P1: outside'}
        with patch.object(engine,'lemma_510',call):
            chosen,cert,summary=hosts.select_first_complete(None,[],[],None,pairs)
        self.assertEqual(chosen,2)
        self.assertEqual(seen,[(5,0),(5,1)])
        self.assertEqual(summary['status'],'FIRST_GOOD_PREFIX_COMPLETE')
        self.assertEqual((summary['pairs_examined'],summary['pairs_total']),(2,4))

    def test_deadline_gives_unknown(self):
        pairs=[{'i':0,'j':1,'delta':(1,0)}]
        with patch.object(engine,'lemma_510',lambda *a,**k:{'leaf':'ESCAPE','reason':'P1: x'}):
            chosen,cert,s=hosts.select_first_complete(None,[],[],None,pairs,deadline=-1)
        self.assertEqual(s['status'],'UNKNOWN_CPU_DEADLINE');self.assertEqual(s['pairs_examined'],0)

    def test_raised_selected_bound_reaches_fresh_observer_call(self):
        S=harness.from_json(hosts._description(H2));P=hosts._word(H2['native_word'])
        H=[{'path':P}];items=engine.order_H(S,H);pair=H2['designated_pair']
        pairs=[[next(p for p in engine.rep_pairs(S,P,S.m)[0] if (p['i'],p['j'])==(pair['i'],pair['j']))]]
        good=dict(pairs[0][0],leaf='P4',**{field:True for field in hosts.ord2.GOOD_FIELDS})
        seen=[]
        def fake(S,H,A,pair,g,box_periods=60):
            seen.append(box_periods)
            return good if box_periods>=600 else {'leaf':'ESCAPE','reason':'P1: pump exceeds declared period bound'}
        ctx={'S':S,'m':S.m,'Hpaths':[P],'items':items,'pairs':pairs,'cache':{}}
        # Use the actual complete REP catalog for fresh context authentication.
        ctx['pairs']=[engine.rep_pairs(S,P,S.m)[0]]
        with patch.object(engine,'lemma_510',fake):
            chosen,cert,summary=hosts.select_first_complete(S,[P],P,items[0][2],pairs[0],bounds=(60,600))
            full_pi=ctx['pairs'][0].index(pairs[0][0])
            calls=hosts.observe._selected_calls(ctx,[full_pi],{},catalog_pair_cap=100000,
                                               selected_call_bounds=[summary['selected_bound']])
            default=hosts.observe._selected_calls(ctx,[full_pi],{},catalog_pair_cap=100000)
        self.assertEqual(seen,[60,600,600,60])
        self.assertEqual(summary['status'],'FIRST_GOOD_PREFIX_COMPLETE')
        self.assertTrue(hosts.ord2.good(calls[0][0]));self.assertIsNone(calls[0][1])
        self.assertEqual(calls[0][2]['selected_call_bound'],600)
        self.assertEqual(hosts.classify_call(default[0][0]),'CAPPED_UNKNOWN')
        for invalid in ([],[0],[60001],[True],[None]):
            with self.subTest(bounds=invalid),self.assertRaises(ValueError):
                hosts.observe._selected_calls(ctx,[full_pi],{},selected_call_bounds=invalid)

    def _restricted(self):
        real=hosts.select_first_complete
        def restricted(S,paths,P,g,pairs,**kw):
            keep=[p for p in pairs if (p['i'],p['j'])==(98,204) or p['j']<=108]
            return real(S,paths,P,g,keep,**kw)
        return restricted

    def test_run_finite_d_two_words_and_split_passes(self):
        with patch.object(hosts,'select_first_complete',self._restricted()):
            full=hosts.run_finite_d(H2,word_cap=2)
            part=hosts.run_finite_d(H2,word_cap=2,word_range=(0,1))
            rest=hosts.run_finite_d(H2,word_cap=2,word_range=(1,2),prior=[part])
            merged=hosts.run_finite_d(H2,word_cap=2,prior=[part,rest])
        self.assertEqual(full['H_scope'],'DISCOVERED_SUBSET');self.assertFalse(full['complete_actual_H'])
        self.assertEqual(full['D']['size'],2);self.assertEqual(len(full['D']['sha256']),64)
        self.assertEqual(full['words_admitted'],2);self.assertEqual(full['stages_executed'],2)
        self.assertEqual([s['action'] for s in full['history']['stages']],['REPLAY','SKIP'])
        self.assertEqual(full['Case3_stages'],0);self.assertEqual(full['Case3_stage_summary'],[])
        self.assertEqual(full['words'][0]['selected_pair']['j'],204)
        self.assertEqual(part['first_missing'],'PARTIAL_PASS_NO_STAGES');self.assertIsNone(part['Case3_stages'])
        self.assertEqual(part['words'][1]['disposition'],'NOT_RUN_THIS_PASS')
        for key in ('admitted_item_positions','selection_vector','stages_executed','Case3_stages'):
            self.assertEqual(merged[key],full[key])
        for r in full['scope_evaluations']:
            self.assertEqual(r['gates']['requested_scope']['H_scope'],'DISCOVERED_SUBSET')
            self.assertEqual(r['gates']['verified_scope']['H_scope'],'ENUMERATED_ONLY')

    def test_prior_for_other_D_refused(self):
        with patch.object(hosts,'select_first_complete',self._restricted()):
            a=hosts.run_finite_d(H2,word_cap=2,word_range=(0,1))
            with self.assertRaises(ValueError):hosts.run_finite_d(H2,word_cap=3,prior=[a])

    def test_case3_summary_row(self):
        out={'Case3_comparisons':[{'gates':[{'status':'PASS'},{'status':'FAIL'}],'scope_level':'R1','labels':['L'],
             'primary_disposition':'P','eastward_seed_hit_deletions':[{'f':1}],'eastward_seed_hit_coverage':'c'}]}
        obs={'stage':3,'item_pos':2,'activation':'ADMITTED','literal_G_b':{'gb_postcut':False,'cutoff_c':494,'b_min':495,
             'first_conflict':{'a':497,'b':495,'position':[488,0],'current_type':'T','old_type':'O','alpha_type':'T','delta_cut':1,'x':9}},
             'hybrid_owner':{'status':'COMPUTED','stop':{'owner_class':'AGREES_WITH_P'},'candidate_branch':{'scfpe1_local':True},
                             'kernel_branch':{'scfpe2_local':True}}}
        row=hosts._case3_summary(obs,out,0)
        self.assertEqual((row['stage'],row['scope_level'],row['gate_status']),(3,'R1',['PASS','FAIL']))
        self.assertFalse(row['G_b']['gb_postcut']);self.assertEqual(row['G_b']['first_conflict']['position'],[488,0])
        self.assertEqual((row['owner_class'],row['scfpe1_local'],row['scfpe2_local']),('AGREES_WITH_P',True,True))
        self.assertEqual(row['eastward_seed_hit_deletions'],[{'f':1}])

    def test_compact_result_truncates_and_counts(self):
        out=hosts.compact_result({'a':list(range(100)),'b':'x'*3000,'c':[{'k':[1,2]}]},limit=5,text=10)
        self.assertEqual(out['a'][:5],[0,1,2,3,4]);self.assertEqual(out['a'][5],{'_truncated_items':95})
        self.assertTrue(out['b'].endswith('...[cut]'));self.assertEqual(out['c'],[{'k':[1,2]}])

    def test_supplied_only_domain_and_provenance(self):
        with patch.object(hosts,'select_first_complete',self._restricted()), \
             patch.object(hosts,'zone_first_h',side_effect=AssertionError('DFS forbidden in supplied-only mode')):
            r=hosts.run_finite_d(H2,discover=False,supplied_words={'native':H2['native_word']},word_range=(0,1))
        self.assertEqual(r['D']['size'],1);self.assertEqual(r['D']['cap_reason'],'DISCOVERY_NOT_RUN_SUPPLIED_WORDS_ONLY')
        self.assertEqual(r['D_provenance'],[{'label':'native','status':'SUPPLIED','discovery_index':0}])
        with patch.object(hosts,'select_first_complete',self._restricted()):
            r2=hosts.run_finite_d(H2,word_cap=1,supplied_words={'native':H2['native_word']},word_range=(0,1))
        self.assertEqual(r2['D_provenance'][0]['status'],'DISCOVERED')

    def test_prior_requires_matching_semantic_system_even_for_identical_D(self):
        # No raw call or DFS needed: an empty partial range creates source-bound
        # metadata, then changing an unused face leaves the supplied word intact.
        options=dict(discover=False,supplied_words={'native':H2['native_word']},word_range=(0,0))
        original=hosts.run_finite_d(H2,**options)
        changed=copy.deepcopy(H2)
        t=next(t for t,row in changed['table_NESW'].items() if None in row)
        row=changed['table_NESW'][t];row[row.index(None)]='unused-prior-binding-probe'
        with self.assertRaisesRegex(ValueError,'different semantic system'):
            hosts.run_finite_d(changed,prior=[original],**options)
        legacy=dict(original);legacy.pop('system_hash')
        with self.assertRaisesRegex(ValueError,'missing semantic system identity'):
            hosts.run_finite_d(H2,prior=[legacy],**options)
        missing_context=dict(original);missing_context.pop('call_context_sha256')
        with self.assertRaisesRegex(ValueError,'missing call-context identity'):
            hosts.run_finite_d(H2,prior=[missing_context],**options)
        desc=hosts._description(H2);names=list(desc['rank']);desc['rank']=dict(desc['rank'])
        desc['rank'][names[0]],desc['rank'][names[1]]=desc['rank'][names[1]],desc['rank'][names[0]]
        with patch.object(hosts,'_description',return_value=desc):
            with self.assertRaisesRegex(ValueError,'different call context'):
                hosts.run_finite_d(H2,prior=[original],**options)


if __name__=='__main__':
    unittest.main()
