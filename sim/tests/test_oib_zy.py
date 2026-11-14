import copy
import gzip
import hashlib
import json
import sys
import unittest
from _support import ROOT
from sim.mw17 import oib_zy as O, cut_population_zw as Z


def fixture():
    payload=(ROOT/'sim/fixtures/hosts/oib-zy-frozen-loss.json').read_bytes()
    assert hashlib.sha256(payload).hexdigest()=='f233dadbf8b9e76b9add7f73a78bd5a7b96734fb9b6330541e59747d6c133305'
    previous=Z.trusted_integer_json()
    try:
        frozen=json.loads(payload)
        vector=frozen['vector']
        canonical=json.dumps(vector,sort_keys=True,separators=(',',':')).encode()
        assert hashlib.sha256(canonical).hexdigest()==frozen['vector_sha256']
    finally:
        if previous is not None:sys.set_int_max_str_digits(previous)
    return frozen,vector


class OwnerInstallerBlocks(unittest.TestCase):
    def test_frozen_losing_route_joins_actual_stop_to_OIB_failure(self):
        f,v=fixture();S,H,full,cut,cs,ranks,order,_,_=O.admit(v,f['prior'])
        routes=[dict(id='K',mode='K-ORDER',order=order)]
        for n,dead in enumerate(f['loss']['dead_states']):
            routes.append(dict(id=f'loss{n}',mode='LOSING',order=dead['canonical_route'],remaining=dead['remaining'],state=dead['state']))
        result=O.observe(S,H,full,cut,cs,ranks,routes,expected_graph=Z.static_cut_counts(S,H,cut,cs,[full[n]['k'] for n in range(len(H))]))
        self.assertTrue(all(c['status']=='MATCH' for c in result['static_coverage_audit'].values()))
        self.assertEqual(result['coverage_anomalies'],[])
        stops=[s for h in result['histories'] for s in h['terminal_stops']]
        self.assertEqual(len(stops),1)
        self.assertTrue(stops[0]['OIB_failed_after_installer'])
        event=next(r for r in result['events'] if r['event_target_id']==stops[0]['installer_event_target_id'])
        self.assertEqual((event['Z'],event['a_prime'],event['P'],event['b']),(1,7,2,7))
        self.assertEqual(event['action'],'GROW')
        self.assertFalse(event['OIB_holds'])
        self.assertTrue(event['P_compatible_before_Z'])
        self.assertEqual(event['after_blockers'],[])
        self.assertEqual(event['native_contact_bracket']['at_or_before_b']['E_P_index'],7)
        self.assertEqual(event['native_contact_bracket']['at_or_after_b']['E_P_index'],7)
        self.assertEqual(event['owner_birth']['own_index'],7)
        self.assertTrue(all(m['D_literal_definition_matches'] for m in result['members'].values()))
        self.assertTrue(all(m['native_prefix_through_k_matches'] for m in result['members'].values()))
        # Probes are independent terminal reads and retain their own event mode.
        self.assertIn('LOSING_TERMINAL_PROBE',result['modes'])
        self.assertTrue(any(c['mode']=='LOSING_TERMINAL_PROBE' for c in result['contexts'].values()))
        support=dict(result['failure_support'],failures=[event],contexts=result['contexts'],natives=H,original_calls=full,cut_calls=cut,model=O.admit(v,f['prior'])[7],constructor=O.admit(v,f['prior'])[8])
        self.assertEqual(O.check_failure_support(support),1)

    def test_event_target_unique_and_static_links_do_not_duplicate_events(self):
        f,v=fixture();S,H,full,cut,cs,ranks,order,_,_=O.admit(v,f['prior'])
        result=O.observe(S,H,full,cut,cs,ranks,[dict(id='K',mode='K-ORDER',order=order)])
        ids=[r['event_target_id'] for r in result['events']]
        self.assertEqual(len(ids),len(set(ids)))
        for row in result['events']:
            self.assertTrue(any(link['W']==row['Z'] and link['a']==row['a_prime'] for link in row['static_links']))
            self.assertGreater(row['b'],full[row['P']]['k'])
            self.assertTrue(row['agreement_is_birth']==(row['action']=='GROW'))
            if row['newly_blocked']:
                self.assertTrue(all(b['born_by_Z'] and b['birth']['stage']==row['stage'] for b in row['after_blockers']))
        # D equality uses the terminal attempted tile as well as the E suffix.
        changed=copy.deepcopy(full);n=next(iter(changed));D=changed[n]['D'];changed[n]['D']=D[:-1]
        meta=O.member_metadata(S,H,changed,cs,ranks)
        self.assertFalse(meta[str(n)]['D_literal_definition_matches'])

    def test_core_agreement_preserves_prior_birth_and_is_not_a_new_birth(self):
        f,v=fixture();S,H,full,cut,cs,ranks,_,_,_=O.admit(v,f['prior'])
        ps=O.canonicalized(S.physical_system);z=1;ap=7
        prefix=O.replay_literal(ps,O.W.hosts._word(cut[z]['E'])[:ap+1])
        births={p:dict(kind='SEED',type=t) for p,t in ps.seed.items()}
        for e in prefix['events']:
            if e['action']=='GROW':births[tuple(e['position'])]=dict(kind='REPLAY',member=z,own_index=e['index'],stage=0)
        alpha,after,step,events=O.core_step(S,ps,H,cut,prefix['assembly'],births,z,1)
        owner=next(e for e in events if e['index']==ap)
        self.assertEqual(owner['action'],'AGREE')
        self.assertEqual(after[tuple(owner['position'])]['stage'],0)
        self.assertEqual(after[tuple(owner['position'])]['own_index'],ap)
        self.assertFalse(O.F.conflicts(S,alpha,H[2],after))

    def test_canonical_and_multiple_terminal_probe_contexts_remain_distinct(self):
        f,v=fixture();S,H,full,cut,cs,ranks,_,_,_=O.admit(v,f['prior']);dead=f['loss']['dead_states'][0]
        routes=[dict(id=name,mode='LOSING',order=dead['canonical_route'],remaining=dead['remaining']) for name in ('A','B')]
        result=O.observe(S,H,full,cut,cs,ranks,routes)
        probes=[c for c in result['contexts'].values() if c['mode']=='LOSING_TERMINAL_PROBE']
        self.assertEqual(len(probes),2)
        ps=O.canonicalized(S.physical_system)
        for cid,c in result['contexts'].items():
            self.assertEqual(cid,f'{c["history_id"]}:{c["stage"]}')
            before=c['before'];alpha={tuple(p):t for p,t in before['assembly']};births={tuple(p):b for p,b in before['births']}
            after,ab,step,_=O.core_step(S,ps,H,cut,alpha,births,c['Z'],c['stage'])
            self.assertEqual(O.snapshot(O.snapshot_state(after,ab)),O.snapshot(c['after']))
            self.assertEqual(O.snapshot(step),O.snapshot(c['step']))
        for row in result['events']:
            c=result['contexts'][row['context_id']]
            self.assertEqual((c['history_id'],c['mode'],c['stage'],c['Z']),(row['history_id'],row['mode'],row['stage'],row['Z']))

    def test_saved_default_K_failure_then_same_full_call_longer_cut_blocks_P(self):
        path=ROOT/'sim/fixtures/hosts/oib-zy-K-failure.json.gz';payload=path.read_bytes()
        self.assertEqual(hashlib.sha256(payload).hexdigest(),'367e7b75bf975c87587cd18010da6141d9b0ec97dbef8ec5bd12d9ba653893f2')
        previous=Z.trusted_integer_json()
        try:f=json.loads(gzip.decompress(payload))
        finally:
            if previous is not None:sys.set_int_max_str_digits(previous)
        self.assertEqual(O.check_failure_support(f),1)
        grow=f['failures'][0];ack=f['observed_acknowledgement']
        self.assertEqual((grow['Z'],grow['a_prime'],grow['P'],grow['b']),(20,88,7,90))
        self.assertEqual((grow['kZ'],grow['kP']),(84,86))
        self.assertEqual(grow['x_position'],[15,-1]);self.assertEqual(grow['x_type'],'V0_1')
        self.assertFalse(grow['OIB_holds']);self.assertEqual(grow['after_blockers'],[])
        S=Z.system(f['model'],f['constructor']);ps=O.canonicalized(S.physical_system)
        H=[O.W.hosts._word(P) for P in f['natives']]
        full=dict(f['original_calls']['__ordered_map__']);cut=dict(f['cut_calls']['__ordered_map__'])
        z,w=ack['Z'],grow['Z']
        for key in ('i','j','k','leaf'):self.assertEqual(full[z][key],full[w][key])
        self.assertEqual(O.physical_word(S,full[z]['E']),O.physical_word(S,full[w]['E']))
        self.assertEqual(O.physical_word(S,full[z]['D']),O.physical_word(S,full[w]['D']))
        self.assertEqual((len(cut[w]['E']),len(cut[z]['E'])),(96,101))
        for row in (grow,ack):
            c=f['contexts'][row['context_id']];before=c['before']
            alpha={tuple(p):t for p,t in before['assembly']};births={tuple(p):b for p,b in before['births']}
            self.assertFalse(O.F.conflicts(S,alpha,H[row['P']],births))
            after,ab,step,events=O.core_step(S,ps,H,cut,alpha,births,row['Z'],row['stage'])
            self.assertEqual(O.snapshot(O.snapshot_state(after,ab)),O.snapshot(c['after']))
            self.assertEqual(O.snapshot(step),O.snapshot(c['step']))
            event=next(e for e in events if e['index']==row['a_prime'])
            self.assertEqual(event['action'],row['action'])
            blockers=O.F.conflicts(S,after,H[row['P']],ab)
            self.assertEqual(bool(blockers),row['OIB_holds'])
        self.assertEqual(ack['action'],'AGREE')
        self.assertEqual(ack['owner_birth']['member'],grow['Z'])
        blocker=ack['first_after_blocker']
        self.assertEqual((blocker['birth']['member'],blocker['birth']['own_index'],blocker['native_index']),(19,100,102))
        self.assertEqual(blocker['position'],[27,-1]);self.assertEqual(blocker['owner_type'],'V0_13')
        self.assertEqual(blocker['birth']['own_index'],f['members'][str(z)]['c'])

    def test_full_type_owner_index_ignores_wrong_type_at_same_coordinate(self):
        f,v=fixture();S,H,full,cut,cs,ranks,_,_,_=O.admit(v,f['prior']);ks=[full[n]['k'] for n in range(len(H))]
        index=O.owner_index(S,H,cut,cs,ks)
        self.assertTrue(index)
        for (site,owner),targets in index.items():
            for target in targets:
                requested=O.physical_word(S,cut[target['P']]['E'])[target['b']]
                self.assertNotEqual(owner,requested[1])
                self.assertEqual(site,requested[0])
                self.assertTrue(target['static'])


if __name__=='__main__':unittest.main()
