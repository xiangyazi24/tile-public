"""Observer contract regressions; synthetic stages are not actual REP instances."""
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import engine, observe, ord2, fixtures, harness


def system(rows):
    return engine.System('observer-fixture',rows,{(0,0):'S'},9,1,box=(-20,20,-20,20),m=1)


class ObserverContract(unittest.TestCase):
    def test_non_aligned_common_positions(self):
        S=system({'S':[None,'a',None,None],'A':[None]*4,'B':['b',None,None,None]})
        P=[((1,0),'A'),((2,0),'A'),((2,1),'B')]
        O=[((1,0),'A'),((1,1),'A'),((2,1),'A'),((2,0),'A')]
        F=O[:1]
        result=observe.compare_originals(S,P,O,O,F,0,0,0,{(0,0):'S',(1,0):'A'})
        self.assertEqual(result['postcut_counts'],{'common':2,'agreement':1,'conflict':1,'compatible':False})
        self.assertEqual((result['first_conflict']['a'],result['first_conflict']['b']),(2,2))
        self.assertTrue(result['reduction_matches'])
        self.assertEqual(len(result['whole_P_postcut_common_positions']),2)
        self.assertEqual(result['whole_P_postcut_counts'],result['postcut_counts'])
        self.assertEqual(result['provenance']['status'],'UNSUPPLIED')
        self.assertIn('current_exhausted',result['source_comparison'])

    def test_full_row_alias_agreement_is_not_name_equality(self):
        S=system({'S':[None,'a',None,None],'A':[None]*4,'Alias':[None]*4})
        row=observe.common_positions([((1,0),'A')],[((1,0),'Alias')],system=S)[0]
        self.assertTrue(row['agreement'])
        self.assertFalse(row['legacy_id_agreement'])

    def test_wrong_owner_agrees_with_live_P(self):
        S=system({'S':[None,'a',None,None],'A':[None,'b',None,'a'],
                  'B':[None,None,None,'b'],'C':[None,None,'c','b']})
        alpha={(0,0):'S',(1,0):'A',(2,0):'B'}
        result=observe.inspect_replay(S,alpha,[((1,0),'A'),((2,0),'C')],
                                      [((2,0),'B')],kind='bridge_302',internal_computation=True)
        self.assertEqual(result['new_placements'],0)
        self.assertTrue(result['stop']['owner_agrees_live_P'])
        self.assertFalse(result['stop']['owner_vs_live_P'])
        self.assertIsNone(result['first_new_P_conflict'])
        self.assertFalse(result['retained_by_default'])
        self.assertEqual(alpha[(2,0)],'B')
        self.assertTrue(result['stop']['owner_vs_request'])
        self.assertEqual(result['stop']['owner_membership']['roles'],['base','current_P_prefix'])
        self.assertEqual(result['stop']['owner_membership']['birth_provenance_status'],'UNSUPPLIED')

    def test_fresh_blocker_needs_admission(self):
        S=system({'S':[None,'a',None,None],'A':[None,None,None,'a'],'B':['b',None,None,'a']})
        alpha=dict(S.seed)
        result=observe.inspect_producers(S,alpha,[((1,0),'B')],
                 [{'id':'new','word':[((1,0),'A')]}],family_complete=True,internal_computation=True)
        self.assertTrue(result['candidates'][0]['physical_P_blocking_prefix'])
        self.assertEqual(result['p_relevant_blocker_count'],0)
        self.assertEqual(result['absence_status'],'UNKNOWN')
        self.assertEqual(alpha,S.seed)

    def test_stage_prefix_retained_before_unresolved_stop(self):
        rows={'S':[None,'a',None,None], 'A':['n','b','s','a'],
              'B':['q',None,None,'b'], 'X':['q','x',None,'b'],
              'D':[None,'p','n',None], 'E':[None,None,'q','p'],
              'T':['s',None,None,None]}
        S=system(rows)
        P0=[((1,0),'A'),((2,0),'X')]
        P1=[((1,0),'A'),((1,-1),'T')]
        E0=[((1,0),'A'),((2,0),'B')]
        E1=[((1,0),'A'),((1,1),'D'),((2,1),'E'),((2,0),'X')]
        def cert(E):
            return dict(E=E,k=0,i=0,j=0,delta=(3,0),leaf='P4',
                        **{flag:True for flag in ord2.GOOD_FIELDS})
        ctx={'S':S,'items':[(0,P0,None),(1,P1,None)],'cache':{(0,0):cert(E0),(1,0):cert(E1)}}
        got=observe.observe_history(ctx,[0,0],coverage={'H_complete':False},internal_computation=True)
        self.assertEqual(got['stop_reason'],'UNRESOLVED_STAGE')
        self.assertIn([[1,1],'D'],got['final_alpha'])
        self.assertIn([[2,1],'E'],got['final_alpha'])
        self.assertTrue(got['stages'][1]['retained_by_default'])
        self.assertEqual(len(got['retained_records']),2)
        self.assertFalse(got['retained_records'][1]['resolved'])
        self.assertEqual(got['retained_records'][1]['F'],got['stages'][1]['retained_word'])
        self.assertIsNone(got['GB4_at_observed_assembly'])  # synthetic paths are not H witnesses
        self.assertTrue(got['GB4_observed_witness']['compatible_paths'])
        self.assertIsNone(got['GB4'])
        self.assertEqual(got['case3_observations'],[])

    def test_no_forced_order_or_partial_vector(self):
        S=system({'S':[None]*4})
        ctx={'S':S,'items':[(0,[],None),(1,[],None)],'cache':{}}
        with self.assertRaises(ValueError):observe.observe_history(ctx,[None],internal_computation=True)
        with self.assertRaises(ValueError):observe.observe_history(ctx,[None,None],order=[1,0],internal_computation=True)

    def test_declared_true_zone_cannot_replace_actual_zone(self):
        d=fixtures.description('type-split')
        d['true_zone']=dict(d['zone'])
        d['zone']=dict(d['zone'],N=d['zone']['N']+1)
        got=observe.frame_checks(d)
        self.assertTrue(got['checks']['zone_ok'])
        self.assertFalse(got['checks']['actual_zone_matches_true_zone'])
        self.assertFalse(got['holds'])

    def test_ss_uses_actual_predecessors_and_truncation_is_unknown(self):
        S=system({'S':[None,'a',None,None],'A':[None,None,None,'a'],
                  'B':['inert',None,None,'a']})
        P=[((1,0),'B')]
        cert=dict(E=[((1,0),'A')],k=0,i=0,j=0,delta=(0,0),leaf='P4',
                  **{flag:True for flag in ord2.GOOD_FIELDS})
        ctx={'S':S,'items':[(0,P,None),(1,P,None)],'cache':{(0,0):cert,(1,0):cert}}
        got=observe.observe_history(ctx,[0,0],order=[1,0],order_kind='SS_ORDER',internal_computation=True)
        self.assertTrue(got['stages'][0]['INV_before'])
        self.assertFalse(got['stages'][0]['INV_original_ORD2_predecessors'])
        self.assertEqual(got['stages'][0]['actual_predecessors'],[])
        both=observe.observe_both_orders(ctx,[0,0],{'status':'SUCCESS','choice':{0:0,1:0},
                    'order':[1,0],'truncated_calls':True},internal_computation=True)
        self.assertEqual(both['SS_ORDER']['status'],'UNKNOWN')
        self.assertIsNone(both['both_orders_fail'])
        bad=dict(cert,EC=False);ctx['cache'][0,1]=bad
        invalid=observe.observe_both_orders(ctx,[0,0],{'status':'SUCCESS','choice':{0:1,1:0},
                    'order':[1,0],'truncated_calls':False},internal_computation=True)
        self.assertEqual(invalid['SS_ORDER']['reason'],'invalid selected record')
        self.assertEqual(invalid['SS_ORDER']['selected_record_errors'][0]['item_pos'],0)

    def test_bare_callbacks_cannot_admit_or_certify_escape(self):
        S=system({'S':[None,'a',None,None],'A':[None,None,None,'a'],
                  'B':['b',None,None,'a']})
        got=observe.inspect_producers(S,dict(S.seed),[((1,0),'B')],
                [{'id':'bare','word':[((1,0),'A')]}],family_complete=True,
                admission_validator=lambda *args:{'status':'VERIFIED'},
                scfpe_validator=lambda *args:{'status':'VERIFIED','output':3},internal_computation=True)
        self.assertEqual(got['p_relevant_blocker_count'],0)
        self.assertEqual(got['scfpe_counts'],[0,0,0])
        self.assertEqual(got['absence_status'],'UNKNOWN')

    def test_alias_owner_diagnostic_uses_full_rows(self):
        S=system({'S':[None,'a',None,None],'A':[None,None,None,'a'],
                  'Alias':[None,None,None,'a']})
        row=observe.inspect_replay(S,{(0,0):'S',(1,0):'A'},[((1,0),'Alias')],
                     [((1,0),'Alias')],kind='bridge_302',internal_computation=True)
        self.assertIsNone(row['stop'])  # aliases are physical agreement, not wrong owner
        self.assertEqual(row['trace'][0]['action'], 'AGREE')

    def test_invalid_birth_retains_valid_mandatory_prefix(self):
        S=system({'S':[None,'a',None,None],'A':[None,None,None,'a']})
        c=dict(E=[((1,0),'A'),((99,99),'A')],k=0,i=0,j=0,delta=(0,0),leaf='P4',
               **{flag:True for flag in ord2.GOOD_FIELDS})
        ctx={'S':S,'items':[(0,[((1,0),'A')],None)],'cache':{(0,0):c}}
        got=observe.observe_history(ctx,[0],internal_computation=True)
        self.assertEqual(got['stop_reason'],'REPLAY_VALIDATION_ERROR')
        self.assertEqual(got['retained_records'][0]['F'],[[[1,0],'A']])
        self.assertIn([[1,0],'A'],got['final_alpha'])
        self.assertNotIn([[99,99],'A'],got['final_alpha'])
        self.assertIsNone(got['GB4'])

    def test_actual_compatible_H_is_observed_false_but_unfinished_schedule_unknown(self):
        S=engine.System('first-h-control',{'S':['a',None,None,None],
                'A':['b',None,'a',None],'B':[None,None,'b',None]},
                {(0,0):'S'},2,1,box=(-1,1,-1,2))
        P=[((0,1),'A'),((0,2),'B')]
        got=observe.observe_history({'S':S,'items':[(0,P,None)],'cache':{}},[None],internal_computation=True)
        self.assertFalse(got['GB4_at_observed_assembly'])
        self.assertEqual(got['GB4_observed_witness']['compatible_paths'][0]['H_membership']['status'],'MATCH')
        self.assertIsNone(got['GB4'])

    def test_302_owner_memberships_overlap_without_installing_auxiliary(self):
        S=fixtures.system('w2-201');data=fixtures.read('w2-201/model.json')
        Q=fixtures.word(data['Q']);P=fixtures.word(data['P']);v=(150,-1)
        U=[((x-v[0],y-v[1]),t) for (x,y),t in P[304:]]
        bridge=U[148::-1]+Q[148:304]+P[304:453]
        shifted=[((x+v[0],y+v[1]),t) for (x,y),t in bridge]
        alpha=dict(S.seed);alpha.update(Q);alpha.update(P[:453])
        owners={p:{'kind':'stage_F','reference_index':i,'source_index':i,'copy_round':0}
                for i,(p,t) in enumerate(Q)}
        row=observe.inspect_replay(S,alpha,shifted,P,kind='bridge_302',owners=owners,
                owner_context={'records':[{'F':Q,'record_id':'local-Q','stage':0,'item_pos':0}]},
                internal_computation=True)
        self.assertEqual((row['stop']['requested_type'],row['stop']['owner_type']),('C','DownLeft'))
        self.assertEqual(row['stop']['position'],[298,1]);self.assertEqual(row['new_placements'],0)
        member=row['stop']['owner_membership']
        self.assertIn('base',member['roles']);self.assertIn('donor_F',member['roles'])
        self.assertEqual(member['birth_location'],'BASE_RETAINED')
        self.assertFalse(row['retained_by_default'])
        self.assertEqual(alpha[(298,1)],'DownLeft')

    def test_bound_202_literal_is_escape_not_unknown_family_absence(self):
        from sim.mw17 import producer
        candidate=producer.registered_202_candidate()
        S=fixtures.system('w2-201')
        got=observe.inspect_producers(S,dict(S.seed),[],[candidate],internal_computation=True)
        row=got['candidates'][0]
        self.assertEqual(row['new_placements'],694)
        self.assertEqual(row['first_outside']['position'],[690,4])
        self.assertEqual(got['scfpe_counts'],[0,0,1])
        self.assertEqual(got['absence_status'],'UNKNOWN')
        self.assertEqual(got['universal_producer_absence'],'UNSUPPLIED')

    def test_saved_d8_actual_local_history_is_not_complete_activation(self):
        data=fixtures.read('d8/certificate.json');S=fixtures.system('d8')
        H=[[(tuple(p),t) for p,t in w] for w in data['complete_ordered_H']]
        names={'cutoff_visible_in_E':'cutoff_visible_E','E_nowhere_h':'nowhere_h',
               'E_same_ell_glue':'same_lowest_typed_edge','E_conflicts_A':'conflicts_own_original',
               'EC':'EC_empty','REP_VIS':'REP_VIS','NRTC':'NRTC'}
        cache={};pairs=[]
        for n,domain in enumerate(data['all_calls']):
            pairs.append([])
            for pi,raw in enumerate(domain):
                c=dict(raw,E=[(tuple(p),t) for p,t in raw['E']],delta=tuple(raw['delta']))
                c.update({k:raw['checks'][v] for k,v in names.items()})
                cache[n,pi]=c;pairs[-1].append({k:c[k] for k in ('i','j','delta')})
        ctx={'S':S,'items':[(n,P,engine.ell_glue(P,S.ell2)) for n,P in enumerate(H)],
             'cache':cache,'pairs':pairs}
        empty={'candidates':[],'coverage':{'complete':False},'provenance':{'status':'UNSUPPLIED'}}
        with patch('sim.mw17.producer.build_producer_family',return_value=empty):
            got=observe.observe_history(ctx,[1,0,0,0,0,0],coverage={'H_complete':True},internal_computation=True)
        self.assertEqual(got['stop_reason'],'UNRESOLVED_STAGE')
        self.assertTrue(got['retained_records'])
        self.assertTrue(all(r['call_binding']['selected_pair_bound'] for r in got['retained_records']))
        self.assertTrue(all(not r['call_binding']['original_call_recomputed'] for r in got['retained_records']))
        self.assertIsNone(got['GB4'])
        self.assertTrue(all(o['activation']!='ADMITTED' for o in got['case3_observations']))

    def test_real_d8_recomputes_original_calls_despite_selector_cache(self):
        data=fixtures.read('d8/certificate.json');S=fixtures.system('d8')
        H=[[(tuple(p),t) for p,t in w] for w in data['complete_ordered_H']]
        items=[(n,P,engine.ell_glue(P,S.ell2)) for n,P in enumerate(H)]
        catalogs=[engine.rep_pairs(S,P,S.m)[0] for P in H]
        # Arbitrary prepopulation is never authority, even if it looks record-like.
        forged={(n,pi):{'leaf':'FORGED','E':[]} for n,d in enumerate(catalogs) for pi in range(len(d))}
        ctx={'S':S,'m':S.m,'items':items,'pairs':catalogs,'Hpaths':H,'cache':forged}
        vector=[1,0,0,0,0,0]
        empty={'candidates':[],'coverage':{'complete':False},'provenance':{'status':'UNSUPPLIED'}}
        with patch('sim.mw17.producer.build_producer_family',return_value=empty):
            first=observe.observe_history(ctx,vector,internal_computation=True)
            both=observe.observe_both_orders(ctx,vector,{'status':'SUCCESS','order':list(range(6)),
                     'choice':dict(enumerate(vector)),'truncated_calls':False},internal_computation=True)
        self.assertEqual(first['stop_reason'],'UNRESOLVED_STAGE')
        self.assertEqual(both['ORD2']['stop_reason'],'UNRESOLVED_STAGE')
        self.assertTrue(both['SS_ORDER']['schedule_complete'])
        origins=[]
        for result in (first,both['ORD2'],both['SS_ORDER']):
            self.assertTrue(result['retained_records'])
            self.assertTrue(all(r['call_binding']['original_call_recomputed'] for r in result['retained_records']))
            self.assertTrue(result['case3_observations'])
            self.assertTrue(all(o['premises']['actual_raw_calls'] for o in result['case3_observations']))
            origins.extend(r['call_binding']['certificate_source']['Hpaths_order_sha256'] for r in result['retained_records'])
        self.assertEqual(len(set(origins)),1)
        self.assertTrue(all(c['leaf']=='FORGED' for c in forged.values()))
        # A counterfeit catalog is rejected, rather than authenticating its cache.
        bad=dict(ctx,pairs=[list(d) for d in catalogs])
        bad['pairs'][0]=[dict(catalogs[0][0],i=-1)]+catalogs[0][1:]
        rejected=observe.observe_history(bad,vector,internal_computation=True)
        self.assertEqual(rejected['stop_reason'],'CALL_DOMAIN_INCOMPLETE')
        self.assertEqual(rejected['stages'][0]['call_origin']['status'],'UNKNOWN')
        self.assertEqual(rejected['retained_records'],[])
        swapped=dict(ctx,items=[items[1],items[0]]+items[2:],
                     pairs=[catalogs[1],catalogs[0]]+catalogs[2:])
        rejected_order=observe.observe_history(swapped,vector,internal_computation=True)
        self.assertEqual(rejected_order['stop_reason'],'CALL_DOMAIN_INCOMPLETE')
        self.assertEqual(rejected_order['stages'][0]['call_origin']['status'],'UNKNOWN')
        self.assertIn('actual original ORD2',rejected_order['stages'][0]['call_error'])
        self.assertEqual(rejected_order['retained_records'],[])


if __name__=='__main__':unittest.main()
