"""Tiny literal column control; uniqueness does not certify confinement."""
import unittest
import json
import hashlib
import copy
from unittest.mock import patch
from _support import ROOT,oracle
from sim.mw17 import hosts,harness
from sim.mw17 import fixtures,history


class HostControls(unittest.TestCase):
    def test_zone_DFS_resume_exact_and_zone_exit_excluded(self):
        S=harness.from_json(hosts._description(hosts.vertical_column()))
        whole=hosts.zone_first_h(S,node_cap=100,seconds=1)
        cut=hosts.zone_first_h(S,node_cap=2,seconds=1)
        self.assertEqual(cut['status'],'UNKNOWN')
        self.assertEqual(cut['pending_prefix_count'],1)
        resumed=hosts.zone_first_h(S,node_cap=100,seconds=1,resume=cut)
        self.assertTrue(resumed['complete'])
        self.assertEqual(resumed['H'],whole['H'])
        self.assertEqual(resumed['prefix_count'],whole['prefix_count'])
        self.assertEqual(whole['completed_words'],0)
        self.assertEqual(whole['H_scope'],'ZONE_RESTRICTED')
        # Give this unit control its literal column domain, without changing
        # the production host's true-zone definition.
        S.inbox=lambda p: p[0]==0 and 0<=p[1]<=S.h
        positive=hosts.zone_first_h(S,node_cap=100,seconds=1)
        self.assertTrue(positive['complete']);self.assertEqual(positive['completed_words'],1)
        self.assertEqual(len(positive['H'][0]['path']),20)
        with self.assertRaises(ValueError):
            hosts.zone_first_h(S,resume=dict(cut,system_hash='wrong'))
        fork=hosts.engine.System('DFS-fork',{'seed':('a',None,None,None),
            'parent':('c','b','a',None),'east':(None,None,None,'b'),
            'north':(None,None,'c',None)}, {(0,0):'seed'},2,1,box=(0,1,0,2))
        expected=hosts.zone_first_h(fork,node_cap=20,seconds=1)
        first=hosts.zone_first_h(fork,node_cap=20,word_cap=1,seconds=1,
            priority_word=[[[0,1],'parent'],[[0,2],'north']])
        self.assertEqual(first['completed_words'],1)
        self.assertEqual(first['pending_prefix_count'],1)
        final=hosts.zone_first_h(fork,node_cap=20,word_cap=10,seconds=1,resume=first,
            priority_word=[[[0,1],'parent'],[[0,2],'north']])
        self.assertTrue(final['complete']);self.assertEqual(final['H'],expected['H'])
        self.assertEqual(final['prefix_count'],expected['prefix_count'])

    def test_201_copied_tuple_uses_last_contact_and_all_records_not_P3_role(self):
        model=fixtures.read('w2-201/model.json');S=fixtures.system('w2-201')
        A=fixtures.word(model['A']);Q=fixtures.word(model['Q']);P=fixtures.word(model['P'])
        cert=dict(model['REP'],delta=tuple(model['REP']['delta']),leaf='P4',k=model['REP']['j'],Q=Q,E=Q,A=A)
        rec={'record_id':'LOCAL_Q_1','stage':0,'original':A,'cert':cert,'E':Q,'F':Q}
        alpha=dict(S.seed);alpha.update(Q)
        measured=hosts.copied_contact_seed_hits(S,P,alpha,[rec,dict(rec,record_id='LOCAL_Q_2',stage=1)])
        self.assertEqual(measured['context'],'residual_after_own_replay')
        self.assertEqual(measured['scope'],'LOCAL_TUPLE')
        self.assertEqual(measured['last_contact']['index'],303)
        self.assertEqual(measured['coverage']['records_scanned'],2)
        self.assertEqual(measured['coverage']['status'],'COMPLETE_FINITE_SCAN')
        self.assertEqual(len(measured['deletion_requests']),2)
        for row in measured['contacts']:
            self.assertEqual((row['e'],row['c'],row['u']),(303,303,148))
            self.assertEqual(row['last_seed_hit']['r'],148)
            self.assertEqual(row['last_seed_hit']['position'],(0,0))
            self.assertEqual(row['actual_call_admission'],'UNSUPPLIED')
            self.assertFalse(row['last_seed_hit']['fulltype_agreement'])
            self.assertFalse(row['one_seam_diagnostic']['bond_positive'])
        request=measured['deletion_requests'][0]
        self.assertEqual(hosts.digest(request['original']),hosts.digest(A))
        self.assertNotEqual(hosts.digest(request['original']),hosts.digest(P))
        deletion=hosts.observe.inspect_backward_deletion(S,**request,internal_computation=True)
        self.assertTrue(deletion['eastward_seed_hit_applicability'])
        self.assertEqual(deletion['whole_word_tiles'],711)
        self.assertEqual(len(deletion['first_outside_prefix']),694)
        self.assertEqual(deletion['first_outside']['position'],[690,4])
        self.assertEqual(deletion['actual_leaf_admission'],'UNSUPPLIED')
        p3=dict(rec,record_id='initial-P3-only',F=[],owner_roles=['seed'],replay_kind='INITIAL_PUMP_P3')
        self.assertEqual(hosts.copied_contact_seed_hits(S,P,alpha,[p3])['deletion_requests'],[])
        later=next(n for n in range(304,len(P)) if P[n][0] not in alpha)
        attached=hosts.replay_literal(S.physical_system,[P[later]],initial=alpha)
        self.assertIsNone(attached['stop'])
        changed=hosts.copied_contact_seed_hits(S,P,attached['assembly'],[rec])
        self.assertEqual(changed['last_contact']['index'],later)
        self.assertEqual(changed['contacts'],[])
        self.assertEqual(changed['deletion_requests'],[])

    def test_history_seed_scan_after_own_and_tampered_certificate_fail_closed(self):
        data=fixtures.read('d8/certificate.json');S=fixtures.system('d8')
        H=[[(tuple(p),t) for p,t in w] for w in data['complete_ordered_H']]
        items=hosts.engine.order_H(S,[{'path':P} for P in H]);vector=[1,0,0,0,0,0]
        ctx={'S':S,'m':S.m,'Hpaths':H,'H':[{'path':P} for P in H],'items':items,'cache':{},
             'pairs':[hosts.engine.rep_pairs(S,P,S.m)[0] for n,P,g in items]}
        for pos,pi in enumerate(vector):history._cert(ctx,pos,pi)
        empty={'candidates':[],'coverage':{'complete':False},'provenance':{'status':'UNSUPPLIED'}}
        with patch('sim.mw17.producer.build_producer_family',return_value=empty):
            result=hosts.observe.observe_history(ctx,vector,internal_computation=True)
            subset=hosts.observe.observe_history(ctx,vector,schedule_positions=[0],internal_computation=True)
        self.assertEqual(subset['order'],[0])
        self.assertEqual(len(subset['stages']),1)
        self.assertEqual(subset['stages'][0]['alpha_after'],result['stages'][0]['alpha_after'])
        origin=subset['stages'][0]['call_binding']['certificate_source']
        self.assertEqual(origin['Hpaths_order_sha256'],hosts.hashlib.sha256(hosts.json.dumps(H,separators=(',',':')).encode()).hexdigest())
        self.assertTrue(subset['stages'][0]['call_binding']['original_call_recomputed'])
        with self.assertRaises(ValueError):
            hosts.observe.observe_history(ctx,vector,schedule_positions=[0,0],internal_computation=True)
        with self.assertRaises(ValueError):
            hosts.observe.observe_history(ctx,vector,catalog_pair_cap=1000001,internal_computation=True)
        capped=hosts.observe.observe_history(ctx,vector,catalog_pair_cap=1,internal_computation=True)
        self.assertEqual(capped['stop_reason'],'CALL_DOMAIN_INCOMPLETE')
        expanded=hosts.observe.observe_history(ctx,vector,schedule_positions=[0],catalog_pair_cap=100000,internal_computation=True)
        self.assertEqual(expanded['stages'][0]['alpha_after'],subset['stages'][0]['alpha_after'])
        self.assertEqual(expanded['stages'][0]['call_binding']['certificate_source']['caps']['catalog_pairs'],100000)
        self.assertEqual(result['stop_reason'],'UNRESOLVED_STAGE')
        measured=hosts._history_seed_hits(S,ctx,result)
        after=next(r for r in measured['stages'] if r['stage']==1)
        self.assertEqual(after['context'],'residual_after_own_replay')
        self.assertEqual(after['coverage']['records_scanned'],2)  # earlier plus current own F
        self.assertEqual(after['coverage']['records_verified'],2)
        self.assertIsNotNone(after['last_contact'])
        self.assertEqual(len(after['backward_deletions']),len(after['deletion_requests']))
        with patch.object(hosts.observe,'evaluate_stage_scope',return_value={}) as evaluator:
            hosts._scope_history(S,fixtures.description('d8'),ctx,vector,result,'ENUMERATED_ONLY',{},[],measured)
        self.assertTrue(evaluator.called)
        submitted=evaluator.call_args.args[1]
        self.assertEqual(submitted['alpha'],dict(hosts._word(result['stages'][1]['alpha_before'])))
        self.assertIn('backward_deletion_requests',submitted)
        self.assertEqual(submitted['eastward_seed_hit_coverage']['context'],'residual_after_own_replay')
        self.assertEqual(submitted['eastward_seed_hit_coverage']['records_scanned'],2)
        altered=copy.deepcopy(result);altered['stages'][1]['alpha_before']=[list(x) for x in S.seed.items()]
        self.assertEqual(hosts._history_seed_hits(S,ctx,altered)['stages'][1]['last_contact'],after['last_contact'])
        badctx=dict(ctx,cache=dict(ctx['cache']));bad=copy.deepcopy(ctx['cache'][0,1]);bad['Q']=list(bad['Q'])
        bad['Q'][0]=((9999,9999),bad['Q'][0][1]);badctx['cache'][0,1]=bad
        tampered=hosts._history_seed_hits(S,badctx,result)['stages'][1]
        self.assertEqual(tampered['coverage']['status'],'UNKNOWN')
        self.assertTrue(any('fingerprint' in r['error'] for r in tampered['failures']))
        missing=dict(ctx,cache=dict(ctx['cache']));missing['cache'][0,1]=None
        self.assertEqual(hosts._history_seed_hits(S,missing,result)['stages'][1]['coverage']['status'],'UNKNOWN')

    def test_positive_literal_escape_publication_binds_validation_artifact(self):
        case=json.loads((ROOT/'sim/fixtures/hosts/h2_long_hook.json').read_text())
        d=hosts._description(case);S=harness.from_json(d)
        checked=hosts._literal(S,case['escape_word'])
        self.assertEqual(checked['new_placements'],5)
        self.assertEqual(checked['first_outside_on_word']['position'],[1,4])
        # Unit-only metadata, following test_results' positive-publication
        # fixture convention; not evidence for a scientific population row.
        fixture={'status':'PASS','identity':'test_hosts.executed-five-birth-literal',
                 'scope':'this checked five-birth word, unit publication boundary only',
                 'evidence_sha256':hosts.digest(checked)}
        result=hosts._escape_outcome(d,S,case['escape_word'],fixture)
        self.assertEqual(result['claim']['status'],'ESCAPE')
        self.assertEqual(result['production_verdict'],'ESCAPE')
        self.assertEqual(result['closure_status'],'UNKNOWN')
        self.assertEqual(result['witness_validation']['artifact'],{'container':'computation','path':['validation']})
        self.assertEqual(result['witness_validation']['evidence_sha256'],hosts.digest(result['computation']['validation']))

    def test_completed_closure_checkpoint_survives_auxiliary_publication_failure(self):
        case=hosts.vertical_column();case['escape_word']=case['native_word'][:4]
        saved={}
        def capture(path,text,*args,**kwargs):saved[str(path)]=text;return len(text)
        checkpoint='unit-owned-closure-checkpoint.json'
        actual_exists=hosts.Path.exists
        def exists(path):return False if str(path)==checkpoint else actual_exists(path)
        with patch.object(hosts.Path,'exists',autospec=True,side_effect=exists),patch.object(hosts.Path,'write_text',autospec=True,side_effect=capture),patch.object(hosts,'_escape_outcome',side_effect=RuntimeError('injected auxiliary publication failure')):
            with self.assertRaisesRegex(RuntimeError,'injected auxiliary'):
                hosts.run_host(case,states_cap=100,edges_cap=100,tiles_cap=30,seconds=1,
                               validation_seconds=1,closure_out=checkpoint)
        self.assertEqual(set(saved),{checkpoint})
        result=json.loads(saved[checkpoint])['computation']
        self.assertEqual(result['closure_status'],'COMPLETE')
        self.assertEqual(result['validation']['status'],'MATCH')
        self.assertEqual((result['raw']['summary']['states'],result['raw']['summary']['edges']),(21,20))

    def test_317_local_interfaces_do_not_manufacture_history(self):
        r1=json.loads((ROOT/'sim/fixtures/hosts/r1_317.json').read_text())
        r2=json.loads((ROOT/'sim/fixtures/hosts/r2_317.json').read_text())
        a=hosts.local_interface(r1)['computation'];b=hosts.local_interface(r2)['computation']
        self.assertEqual(a['classification'],'LOCAL_INTERFACE')
        self.assertEqual(a['replay_probes']['retained_from_seed']['GROW'],40)
        self.assertEqual(a['replay_probes']['retained_from_seed']['retained_entries'],40)
        self.assertEqual(len(a['displayed_first_h_words']['old']['word']),50)
        self.assertEqual(len(b['displayed_first_h_words']),2)
        self.assertEqual(b['complete_H'],'UNSUPPLIED')
        old=b['replay_probes']['older_installation'];current=b['replay_probes']['current_from_older']
        self.assertEqual((old['GROW'],old['retained_entries']),(62,62))
        self.assertEqual((current['GROW'],current['AGREE'],current['retained_entries']),(0,61,61))
        stop=current['replay']['stop']
        self.assertEqual((stop['position'],stop['owner_type'],stop['requested_type']),([60,2],'C','O'))
        self.assertTrue(stop['owner_agrees_live_P']);self.assertIn('donor_F',stop['owner_membership']['roles'])
        self.assertEqual(current['RELAXED_stage_admission'],'UNSUPPLIED')
        self.assertEqual(a['escape_words']['up']['first_outside_on_word']['index'],1)
        self.assertEqual(a['escape_words']['east']['first_outside_on_word']['index'],42)
        hold=a['R0_retained_prefix_comparison'];fail=b['R0_retained_prefix_comparison']
        self.assertEqual((hold['scope_level'],fail['scope_level']),('R0','R0'))
        # MW17 1196-1198: immutable legacy fixtures have the old ell frame.
        self.assertEqual(hold['primary_disposition'],'MALFORMED_STAGE')
        self.assertIn({'field': 'ell2_ok', 'gate': 1, 'value': False}, hold['scope_failures'])
        self.assertEqual(fail['primary_disposition'],'MALFORMED_STAGE')
        self.assertIn({'field': 'ell2_ok', 'gate': 1, 'value': False}, fail['scope_failures'])
        self.assertTrue(hold['gb_postcut']);self.assertFalse(fail['gb_postcut'])
        comparison=fail['comparison']
        self.assertEqual(comparison['cutoff_c'],61)
        self.assertEqual(comparison['postcut_counts']['conflict'],8)
        self.assertEqual(comparison['first_conflict']['b'],62)
        self.assertEqual(comparison['first_conflict']['position'],[60,3])

    def test_relaxed_capped_domain_and_outside_stage_are_not_admitted(self):
        d=hosts._description(hosts.vertical_column())
        S=harness.from_json(d)
        escape={'evidence_id':'unit-H0-prefix','word':[[[0,i],f'T{i:02d}'] for i in range(1,5)],
                'type_namespace_binding':{'canonical_to_original':{t:t for t in S.types},
                   'source_type_rows':{t:[S.types[t][s] for s in 'NESW'] for t in S.types}}}
        capped={'status':'UNKNOWN','complete':False,'H_count':None,'H':None,'reason':'census cap exceeded'}
        with patch.object(hosts,'path_census',return_value=capped):
            r=hosts.run_relaxed(d,known_escape=escape)['computation']
        self.assertEqual(r['first_missing'],'COMPLETE_PHYSICAL_H_UNKNOWN')
        self.assertIsNone(r['whole_physical_H']['H_count']);self.assertEqual(r['selector'],'NOT_RUN')
        self.assertEqual(r['global_confinement'],'REFUTED')
        self.assertEqual(r['scope_summary']['scope_level'],'UNKNOWN')
        self.assertEqual(r['scope_summary']['verified_scope']['all_production_confinement'],'REFUTED')
        self.assertIn('NO_STAGE_OBSERVED',r['scope_summary']['labels'])
        sample={'stages':[{'stage':0,'item_pos':0,'action':'REPLAY','legal_prefix':True,
                          'alpha_before':[[[0,0],'T00']],'alpha_after':[[[0,0],'T00'],[[0,4],'T04']]}],
                'schedule_complete':True,'GB4':False,
                'case3_observations':[{'stage':0,'activation':'ADMITTED'}]}
        checked=hosts._inside_history(S,sample)
        self.assertFalse(checked['stage_alpha_checks'][0]['alpha_after_inside_Z'])
        self.assertEqual(checked['observed_RELAXED_Case3_count'],0)
        self.assertIsNone(checked['GB4_RELAXED'])

    def test_registered_202_302_are_bound_diagnostics_not_history(self):
        with patch.object(hosts,'run_relaxed',side_effect=AssertionError('mandatory literals must not wait for optional population work')):
            raw=hosts.registered_diagnostics()['computation']
        self.assertEqual(raw['first_missing'],'ACTUAL_COMPLETE_H_AND_HISTORY_UNSUPPLIED')
        candidate=raw['registered_202']['candidates'][0]
        self.assertEqual(candidate['new_placements'],694)
        self.assertEqual(candidate['first_outside']['position'],[690,4])
        self.assertEqual(candidate['admission']['status'],'REJECTED')  # seed-base word is not a stage-alpha P blocker
        self.assertEqual(raw['actual_stage_admission'],'UNSUPPLIED')
        self.assertEqual(candidate['scfpe']['status'],'VERIFIED')
        stop=raw['bridge_302']['stop']
        self.assertEqual((stop['position'],stop['owner_type'],stop['requested_type']),([298,1],'DownLeft','C'))
        self.assertEqual(raw['bridge_302']['new_placements'],0)
        deletion=raw['backward_deletion']
        self.assertEqual(deletion['whole_word_tiles'],711)
        self.assertTrue(deletion['whole_word_position_simple']);self.assertTrue(deletion['seed_disjoint'])
        self.assertEqual(len(deletion['first_outside_prefix']),694)
        self.assertEqual(deletion['first_outside']['position'],[690,4])
        self.assertEqual(raw['scope_summary']['scope_level'],'UNKNOWN')
        self.assertEqual(raw['scope_summary']['verified_scope']['all_production_confinement'],'REFUTED')

    def test_HOOK40_local_adapter_and_literal_stop_skip_REP(self):
        case=json.loads((ROOT/'sim/fixtures/hosts/hook_40_318.json').read_text())
        d=hosts._local_description(case);S=harness.from_json(d)
        self.assertEqual(d['zone'],{'kind':'box','box':[-3,8,-1,10]})
        self.assertEqual(d['ell2'],0);self.assertIn('UNINTERPRETED',d['note'])
        self.assertFalse(hosts.observe.frame_checks(d)['holds'])
        with patch.object(hosts.engine,'rep_pairs',side_effect=AssertionError('no REP query against placeholder')):
            native=hosts._literal(S,case['native_word'])
            pump=hosts.copied_period(S,case['native_word'],case['designated_pair'],[])
        self.assertEqual(native['new_placements'],39)
        self.assertEqual(native['first_h_membership']['status'],'MATCH')
        self.assertTrue(pump['wrong_owner_verified'])
        self.assertEqual(pump['formal_contact']['owner_type'],'P11')
        self.assertEqual(pump['formal_contact']['position'],[7,1])
        self.assertEqual(pump['literal_replay']['new_placements'],24)
        self.assertEqual(len({tuple(p) for p in case['allowed_support']}),54)

    def test_actual_D8_stop_ledger_and_synthetic_numeric_guard(self):
        data=fixtures.read('d8/certificate.json');S=fixtures.system('d8')
        H=[[(tuple(p),t) for p,t in w] for w in data['complete_ordered_H']]
        items=hosts.engine.order_H(S,[{'path':P} for P in H])
        ctx={'S':S,'m':S.m,'Hpaths':H,'items':items,'cache':{},
             'pairs':[hosts.engine.rep_pairs(S,P,S.m)[0] for n,P,g in items]}
        cert=history._cert(ctx,0,0);A=items[0][1]
        binding={'kind':'ACTUAL_ORIGINAL_CALL','complete_H':True,'original_sha256':hosts.digest(A),
                 'Hpaths_order_sha256':hosts.digest(H),'full_seed_sha256':hosts.digest(S.seed),
                 'scope':'accepted complete D8 local domain; no frozen-frame admission'}
        result=hosts.call_ledger(S,A,cert,source_binding=binding)
        self.assertEqual(result['status'],'MEASURED');self.assertEqual(result['terminal_leaf'],'P4')
        stop=result['intermediate_stops'][0]
        self.assertEqual(stop['phase'],'P3');self.assertEqual(stop['owner_status'],'KNOWN')
        self.assertTrue(stop['incoming_request_bond']);self.assertTrue(stop['path_position_stop'])
        self.assertTrue(set(stop['owner_roles']) & {'seed','required_source_prefix'})
        self.assertTrue(result['same_call_expression_checks'])
        self.assertEqual(result['universal_escape_absence'],'UNSUPPLIED')
        self.assertEqual(hosts.call_ledger(S,A,cert)['terminal_leaf'],'UNSUPPLIED')
        synthetic=dict(cert,leaf='ESCAPE',reason='P1: pump exceeds declared period bound')
        guarded=hosts.call_ledger(S,A,synthetic,source_binding=binding)
        self.assertEqual(guarded['status'],'CAPPED');self.assertEqual(guarded['same_call_escape_status'],'CAPPED')
        self.assertEqual(guarded['same_call_expression_checks'],[])
        with patch.object(hosts,'_stop_ledger',return_value={'phase':'P3','owner_roles':['seed']}),patch.object(hosts.observe,'inspect_backward_deletion',return_value={}) as deletion:
            initial=hosts.call_ledger(S,A,cert,source_binding=binding)
        self.assertTrue(deletion.called)
        self.assertNotIn('seed_hit',deletion.call_args.kwargs)
        self.assertIn('INITIAL_PUMP_P3',initial['backward_deletion']['trigger_scope'])

    def test_fixed_host_period_contacts_are_not_surrogate_raw_calls(self):
        expected={'h1_negative_seed_stop.json':(False,(0,0)),
                  'h2_long_hook.json':(True,(200,1)),
                  'h2_short_185.json':(False,(4,1)),
                  'h1_short_seed_block.json':(False,(0,0))}
        for file,(rep,position) in expected.items():
            with self.subTest(fixture=file):
                case=json.loads((ROOT/'sim/fixtures/hosts'/file).read_text())
                S=harness.from_json(hosts._description(case));word=hosts._word(case['native_word'])
                pairs,g=hosts.engine.rep_pairs(S,word,S.m)
                result=hosts.copied_period(S,case['native_word'],case['designated_pair'],pairs)
                self.assertEqual(result['actual_REP_member'],rep)
                self.assertEqual(result['status'],'CONTACT_MEASURED')
                self.assertTrue(result['wrong_owner_verified'])
                self.assertEqual(tuple(result['formal_contact']['position']),position)
                self.assertTrue(result['formal_contact']['incoming_request_bond'])
                self.assertEqual(result['native_prefix_validation']['status'],'MATCH')
                self.assertIn('no raw-call',result['scope'])
                self.assertEqual(result['terminal_call_leaf'],'UNSUPPLIED')
                if file=='h2_long_hook.json':
                    self.assertTrue(result['all_receiver_positions_already_occupied'])
                    self.assertTrue(all('required_source_prefix' in s['roles'] for s in result['positive_successors_of_Q_last']))
                    pair=case['designated_pair'];i,j=pair['i'],pair['j'];delta=tuple(pair['delta'])
                    deletion=word[:i+1]+[(hosts.engine.sub(p,delta),t) for p,t in word[j+1:]]
                    escaped=hosts.escape_expression(S,deletion,'same named pair native deletion')
                    self.assertEqual(escaped['status'],'ESCAPE_WITNESS')
                    self.assertEqual(escaped['literal']['new_placements'],463)
                    self.assertEqual(escaped['literal']['first_outside_on_word']['position'],[459,4])
                if 'escape_word' in case:
                    escape=hosts._literal(S,case['escape_word'])
                    self.assertEqual(escape['literal_status'],'MATCH')
                    self.assertIsNotNone(escape['first_outside_on_word'])

    def test_H0_distinct_frame_and_nonempty_physical_H(self):
        case=hosts.vertical_column();d=hosts._description(case);S=harness.from_json(d)
        self.assertEqual((case['K'],case['N'],case['h'],case['ell2']),(21,440,20,301))
        self.assertTrue(hosts.observe.frame_checks(d)['holds'])
        legacy=hosts.path_census(S,100,stop_on_zone_exit=True)
        physical=hosts.path_census(S,100,stop_on_zone_exit=False)
        self.assertEqual((legacy['H_count'],legacy['prefix_count']),(0,4))
        self.assertEqual((physical['H_count'],physical['prefix_count']),(1,20))
        self.assertEqual(physical['H'][0]['path'][-1],((0,20),'T20'))
        self.assertEqual(physical['first_outside_prefixes'][0]['path'][-1],((0,4),'T04'))
        self.assertEqual(len(physical['first_outside_prefixes']),1)
        self.assertFalse(S.inbox((0,4)))

    def test_H0_default_census_exact_oracle_and_cap_unknown(self):
        S=harness.from_json(hosts._description(hosts.vertical_column()));old=oracle()
        O=old.System(S.name,{t:tuple(r[s] for s in 'NESW') for t,r in S.types.items()},
                     S.seed,S.h,S.ell2,zone=S.zone,m=S.m,rank=S.rank)
        self.assertEqual(S.census(cap=100),O.census(cap=100))
        self.assertEqual(S.census(cap=100),S.census(cap=100,stop_on_zone_exit=True))
        limited=hosts.path_census(S,3,stop_on_zone_exit=False)
        self.assertFalse(limited['complete']);self.assertEqual(limited['status'],'UNKNOWN')
        self.assertIsNone(limited['H_count']);self.assertIsNone(limited['prefix_count'])

    def test_H0_whole_closure_escape_and_no_REP_without_fake_history(self):
        r=hosts.run_host(hosts.vertical_column(),path_cap=100,states_cap=100,edges_cap=100,
                         tiles_cap=30,seconds=1,validation_seconds=1)
        c=r['closure_outcome']['computation']
        self.assertEqual(c['closure_status'],'COMPLETE');self.assertEqual(c['production_verdict'],'ESCAPE')
        self.assertEqual((c['raw']['summary']['states'],c['raw']['summary']['edges']),(21,20))
        self.assertEqual(c['raw']['summary']['first_outside']['placement'],[[0,4],'T04'])
        self.assertEqual(c['validation']['status'],'MATCH')
        self.assertTrue(r['ladder']['physical_L1'])
        self.assertIsNone(r['ladder']['first_failed_premise'])  # fixture evidence was NOT_RUN
        self.assertEqual(r['measured_first_failed_premise'],'ALL_PRODUCTION_CONFINEMENT')
        self.assertIsNone(r['ladder']['L4']);self.assertIsNone(r['REP_EC_history']['Case3_stages'])
        self.assertEqual(r['REP_EC_history']['raw_calls_status'],'NOT_RUN')
        self.assertIsNone(r['REP_EC_history']['calls'])
        self.assertEqual(r['designated_word']['actual_REP_pairs'],[])
        self.assertEqual(r['designated_word']['new_placements'],20)
        self.assertEqual(r['designated_word']['first_outside_on_word']['position'],[0,4])
        self.assertEqual(r['whole_physical_H']['H_count'],1)
        self.assertEqual(r['legacy_zone_stopped_H']['H_count'],0)
        self.assertEqual(r['closure_outcome']['fixture_test']['status'],'NOT_RUN')

    def test_short_native_must_be_a_path_not_only_supported_births(self):
        S=hosts.engine.System('fork',{'S':['a','b',None,None],
             'A':[None,None,'a',None],'B':[None,None,None,'b']},{(0,0):'S'},20,1,box=(-2,2,-2,2))
        word=[[0,1,'A'],[1,0,'B']]
        self.assertIsNone(hosts.replay_literal(S.physical_system,hosts._word(word))['stop'])
        literal=hosts._literal(S,word)
        self.assertEqual(literal['literal_status'],'INVALID_PATH')
        self.assertFalse(literal['path_validation']['checks']['positive_adjacent_chain'])

    def test_ladder_empty_H_and_capped_named_witness_are_different(self):
        empty={'complete':True,'H_count':0};details={'REP_pairs':[],'history':None}
        r=hosts._ladder({'holds':True},{'production_verdict':'CONFINED'},empty,{},details)
        self.assertEqual(r['first_failed_premise'],'NONEMPTY_H')
        self.assertEqual((r['L2'],r['L3'],r['L4']),(0,0,0))
        native={'literal_status':'MATCH','path_validation':{'status':'MATCH'},'first_h_membership':{'status':'MATCH'}}
        r=hosts._ladder({'holds':True},{'production_verdict':'ESCAPE'},{'complete':False,'H_count':None},native,{'REP_pairs':None})
        self.assertTrue(r['physical_L1']);self.assertFalse(r['complete_H'])
        self.assertFalse(r['qualifying_L1']);self.assertEqual(r['downstream_status'],'NOT_ADMITTED_CONFINEMENT')

    def test_fixture_loader_binds_hosts_and_output_admission_is_nonoverwriting(self):
        evidence={'status':'MATCH','identity':'unit-only-source-binding','evidence_sha256':'0'*64,'scope':'negative loader test',
                  'source_files':{n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in hosts.HOST_SOURCES}}
        evidence['source_files']['sim/mw17/hosts.py']='0'*64
        with patch.object(hosts.Path,'read_text',return_value=json.dumps(evidence)):
            with self.assertRaisesRegex(ValueError,'hosts.py'):hosts.load_fixture_evidence('not-read')
        with self.assertRaisesRegex(ValueError,'distinct nonempty'):
            hosts.main(['--host','H0','--host','H0','--out','not-created'])
        with patch.object(hosts.Path,'exists',return_value=True),patch.object(hosts.Path,'iterdir',return_value=iter([hosts.Path('occupied')])),patch.object(hosts.Path,'mkdir') as mkdir:
            with self.assertRaisesRegex(ValueError,'nonempty output'):hosts.main(['--host','H0','--out','not-created'])
            mkdir.assert_not_called()


if __name__=='__main__':
    unittest.main()
