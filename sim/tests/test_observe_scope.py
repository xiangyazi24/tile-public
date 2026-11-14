"""319 finite predicate scope and 320 literal diagnostics, never full instances."""
import json
import unittest
from _support import ROOT
from sim.mw17 import engine, observe, fixtures, harness, producer


def finite_fixture(failing):
    # Distinct full rows are necessary: Y and Z cannot be symbolic aliases.
    L=4
    rows={'S':[None,'root',None,None]}
    rows.update({t:['private-'+t,None,None,None] for t in ('A','B','C','X','Y','Z','R','D')})
    S=engine.System('finite-G',rows,{(0,0):'S'},10,2*L+1,box=(-2,15,-2,12),m=1)
    prefix=[((L,0),'A'),((L+1,0),'B'),((L+2,0),'C')]
    O=prefix+([((L+2,1),'X'),((L+1,1),'Y')] if failing else [((L+3,0),'D')])
    P=prefix[:2]+[((L+1,1),'Z')]
    alpha=dict(S.seed);alpha.update(prefix)
    stage={'P':P,'O':O,'old_E':O,'old_F':prefix,'alpha':alpha,
           'p':0,'f':0,'cutoff':2,'comparison_cutoff_origin':'explicit_finite_predicate',
           'current_E':prefix[:2]+[((L+2,0),'R')], 'current_F':prefix[:2]}
    return S,stage,L


class OrderedStageScope(unittest.TestCase):
    def evaluate(self,S,stage,**kwargs):
        return observe.evaluate_stage_scope(S,stage,internal_computation=True,**kwargs)

    def test_g_hold_r0_without_frame_or_call_admission(self):
        S,stage,L=finite_fixture(False)
        row=self.evaluate(S,stage)
        self.assertEqual([g['gate'] for g in row['gates']],list(range(9)))
        self.assertEqual(row['scope_level'],'R0')
        self.assertTrue(row['gb_postcut'])
        self.assertEqual(row['comparison']['postcut_counts']['common'],0)
        self.assertIn('RELAXED_GB_HOLDS',row['labels'])
        self.assertNotIn('FULL_RELEVANCE_CANDIDATE',row['labels'])
        self.assertIsNone(row['gates'][4]['checks']['EC_cutoff_bound'])

    def test_g_fail_exact_old_index_and_vacant_owner(self):
        S,stage,L=finite_fixture(True)
        row=self.evaluate(S,stage)
        hit=row['comparison']['first_conflict']
        self.assertEqual(row['scope_level'],'R0')
        self.assertFalse(row['gb_postcut'])
        self.assertEqual(row['comparison']['postcut_counts']['conflict'],1)
        self.assertEqual((hit['b'],hit['delta_cut'],hit['position']),(4,2,[L+1,1]))
        self.assertEqual((hit['old_type'],hit['current_type']),('Y','Z'))
        self.assertIsNone(hit['alpha_type'])
        self.assertIn('RELAXED_GB_FAILS',row['labels'])
        self.assertEqual(row['comparison']['prefix_shadow_conflict_count'],0)

    def test_bare_scope_enums_and_fixture_tags_do_not_upgrade(self):
        S,stage,_=finite_fixture(True)
        scope={'H_scope':'ACTUAL_COMPLETE','INV_scope':'ACTUAL_H','EC_scope':'ACTUAL_H',
               'all_production_confinement':'PROVED','fixture':'G-FAIL',
               'coverage':{k:{'status':'MATCH','complete':True,'artifact':'unbound'}
                           for k in ('H','INV','EC','confinement')}}
        row=self.evaluate(S,stage,scope=scope)
        self.assertEqual(row['scope_level'],'R0')
        self.assertEqual(row['verified_scope']['H_scope'],'UNKNOWN')
        self.assertEqual(row['verified_scope']['all_production_confinement'],'UNKNOWN')
        self.assertFalse(row['gates'][7]['full_scope_ready'])

    def test_support_is_individual_not_inferred_from_alpha(self):
        S,stage,_=finite_fixture(True)
        stage['source_words']={'outside':[ ((16,0),'A') ]}
        row=self.evaluate(S,stage)
        self.assertTrue(row['gates'][3]['checks']['alpha_in_Z'])
        self.assertFalse(row['individual_supports']['source:outside']['in_Z'])
        self.assertFalse(row['gates'][2]['checks']['all_individual_supports_in_Z'])
        self.assertIn('PATH_SUPPORT_SCOPE_MISSING',row['labels'])

    def test_missing_inputs_do_not_vacuously_pass(self):
        S,_,_=finite_fixture(False)
        row=self.evaluate(S,{})
        self.assertEqual(row['scope_level'],'UNKNOWN')
        self.assertIsNone(row['gb_postcut'])
        self.assertIsNone(row['gates'][2]['checks']['selected_enclosing_leaves'])
        self.assertIsNone(row['gates'][3]['checks']['exact_retained_record_union'])

    def test_raw_escape_is_not_stage_success(self):
        S=engine.System('ray',{'S':[None,'g',None,None],'R':[None,'g',None,'g']},
                        {(0,0):'S'},10,1,box=(0,1,0,0),m=1)
        row=self.evaluate(S,{'escape_words':[{'id':'ray','base':'seed',
                              'word':[((1,0),'R'),((2,0),'R')]}]},scope={'mode':'RELAXED'})
        self.assertEqual(row['primary_disposition'],'ESCAPE_RAW_RELAXED')
        self.assertIn('RELAXED_ESCAPE_RAW',row['labels'])
        self.assertEqual(row['verified_scope']['all_production_confinement'],'REFUTED')
        self.assertFalse(row['gates'][7]['stage_local_success'])
        self.assertFalse(row['gates'][7]['full_premise_excluded_by_escape'])

    def test_unbound_producer_success_count_not_admission(self):
        S,stage,_=finite_fixture(True)
        row=self.evaluate(S,stage,producers={'p_relevant_blocker_count':1,
            'scfpe_counts':[1,1,1],'candidates':[{'admission':{'status':'VERIFIED'}}]})
        self.assertIsNone(row['gates'][6]['BLOCK_ADMITTED'])
        self.assertIsNone(row['gates'][6]['SCFPE1_LOCAL'])
        self.assertFalse(row['gates'][7]['stage_local_success'])

    def test_unfinished_schedule_is_not_a_gb4_conclusion(self):
        S,stage,_=finite_fixture(True)
        row=self.evaluate(S,stage,schedules={'ORD2':{'schedule_complete':False,
            'GB4_at_observed_assembly':False,'GB4':False}})
        g=row['gates'][8]['schedules']['ORD2']
        self.assertFalse(g['GB4_at_observed_assembly'])
        self.assertIsNone(g['gb4'])
        self.assertEqual(g['gb4_scope'],'UNKNOWN')

    def test_complete_finite_schedule_gb4_and_incomplete_separation(self):
        S=engine.System('finite-domain',{'S':[None,'a',None,None],
            'A':['b',None,None,'a'],'T':[None,None,'b',None],
            'B':['different',None,None,'a']},{(0,0):'S'},1,1,box=(-2,3,-2,3),m=1)
        domain=[[((1,0),'A'),((1,1),'T')]]
        data={'order':[0],'schedule_complete':True,'final_alpha':[[[0,0],'S'],[[1,0],'B']],
              'stages':[{'action':'REPLAY','replay_kind':'stage_F',
                         'trace':[{'action':'GROW','position':[1,0],'type':'B'}]}]}
        row=self.evaluate(S,{'H_domain':domain},schedules={'ORD2':data})
        got=row['gates'][8]['schedules']['ORD2']
        self.assertTrue(got['GB4_D']);self.assertIsNone(got['schedule_conclusion'])
        self.assertFalse(got['selected_calls_bound'])
        self.assertEqual(got['gb4_scope'],'ENUMERATED_ONLY')
        self.assertEqual(row['verified_scope']['H_scope'],'ENUMERATED_ONLY')
        data['schedule_complete']=False
        got=self.evaluate(S,{'H_domain':domain},schedules={'ORD2':data})['gates'][8]['schedules']['ORD2']
        self.assertTrue(got['GB4_D']);self.assertIsNone(got['schedule_conclusion'])

    def test_seed_owner_without_copy_provenance_not_applicable(self):
        S,_,_=finite_fixture(False)
        got=observe.inspect_backward_deletion(S,[],{'leaf':'P9','delta':[3,0]},sign='VP+',
                    seed_hit={'owner_class':'seed'},internal_computation=True)
        self.assertIsNone(got['eastward_seed_hit_applicability'])
        self.assertEqual(got['candidate_source'],'UNSUPPLIED')

    def test_p4_full_deletion_and_first_outside_truncation(self):
        model=json.loads((ROOT/'sim/fixtures/mw17/w2-201/model.json').read_text())
        S=harness.from_json(fixtures.full_table_to_mw17(model))
        A=[((x,y),t) for x,y,t in model['A']]
        result=observe.inspect_backward_deletion(S,A,dict(model['REP'],leaf='P4'),sign='VP+',
                                                internal_computation=True)
        self.assertEqual(result['whole_word_tiles'],711)
        self.assertTrue(result['whole_word_position_simple'])
        self.assertTrue(result['seed_disjoint'])
        self.assertTrue(result['grows_from_seed'])
        self.assertEqual(result['first_outside_new_placements'],694)
        self.assertEqual(result['first_outside']['position'],[690,4])
        self.assertEqual(result['first_outside_prefix'],[[list(p),t] for p,t in producer.registered_202_candidate()['word']])
        self.assertEqual(result['actual_leaf_admission'],'UNSUPPLIED')
        self.assertIsNone(result['eastward_seed_hit_applicability'])

    def test_no_p9_automatic_source_formula(self):
        S,_,_=finite_fixture(False)
        row=observe.inspect_backward_deletion(S,[],{'leaf':'P9','delta':[3,0]},sign='VP+',
                                             internal_computation=True)
        self.assertIsNone(row['candidate_word'])
        self.assertEqual(row['candidate_source'],'UNSUPPLIED')


if __name__=='__main__':
    unittest.main()
