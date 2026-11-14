"""Full-root enumeration must cover alternatives absent from prefix-fork searches."""
import unittest
import json,hashlib
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import actual_history as A,engine

class ActualHistoryTests(unittest.TestCase):
    def system(self):
        return engine.System('roots',{'S':[None,'a',None,'a'],'R':['b',None,None,'a'],'L':['b','a',None,None],'V':['b',None,'b',None]}, {(0,0):'S'},2,1,box=(-2,2,0,2))

    def test_shield_fixture_exact_protected_native_and_positive_faces(self):
        recipe=json.loads((ROOT/'sim/fixtures/hosts/actual-history/seed-shields.json').read_text())
        from sim.core import seed_audit
        from sim.mw17 import shift4_zs,hosts
        for r in recipe['cases']:
            raw=(ROOT/r['base_fixture']).read_bytes();self.assertEqual(hashlib.sha256(raw).hexdigest(),r['base_sha256'])
            base=json.loads(raw);built=A.connected_seed_shield(base,r['protected_positions']);fixed=json.loads((ROOT/'sim/fixtures/hosts/actual-history'/ (r['id']+'.json')).read_text());fixed.pop('shield_provenance')
            self.assertEqual(built,fixed);S=shift4_zs.system(built)
            self.assertTrue(seed_audit(S.physical_system)['seed_stable']);self.assertTrue(all(S.inbox(p) for p in S.seed));self.assertLess(max(p[1] for p in S.seed),S.h)
            self.assertFalse(set(S.seed).intersection(map(tuple,r['protected_positions'])))
            for t,row in base['table_NESW'].items():
                for d,g in enumerate(row):
                    if g is not None:self.assertEqual(g,built['table_NESW'][t][d])
            for word in built['paths'].values():self.assertEqual(hosts.native_validation(S,hosts._word(word))['status'],'MATCH')

    def test_actual_next_fixture_same_physics_native_but_no_REP(self):
        from sim.mw17 import shift4_zs,hosts
        base=json.loads((ROOT/'sim/fixtures/hosts/actual-history/408-A-seed-shield.json').read_text());derived=json.loads((ROOT/'sim/fixtures/hosts/actual-history/408-A-seed-shield-actual-next.json').read_text())
        for k in ['table_NESW','rank','seed','m','h','ell2','zone']:self.assertEqual(base[k],derived[k])
        S=shift4_zs.system(derived);P=hosts._word(derived['paths']['P'])
        self.assertEqual(hosts.native_validation(S,P)['status'],'MATCH');self.assertEqual(A.observe._first_h_membership(S,P)['status'],'MATCH')
        self.assertEqual(engine.rep_pairs(S,P,S.m)[0],[]);self.assertIsNone(derived['designated_pairs']['current'])

    def test_all_roots_and_core_census_agree(self):
        S=self.system();r=A.local_first_height(S)
        core=S.census()[0]
        self.assertEqual(r['status'],'COMPLETE_LOCAL_H');self.assertEqual(r['unique_roots'],4)
        self.assertEqual({A.physical_key(S,x['path']) for x in r['words']},{A.physical_key(S,x['path']) for x in core})
        self.assertEqual({x['path'][0][0] for x in r['words']},{(1,0),(-1,0)})
        self.assertTrue(all(x['path'][-1][0][1]==2 and all(p[1]!=2 for p,t in x['path'][:-1]) for x in r['words']))

    def test_caps_cannot_supply_order(self):
        S=self.system()
        for kw in ({'node_cap':1},{'seconds':0},{'max_words':1}):
            r=A.local_first_height(S,**kw);self.assertEqual(r['status'],'UNKNOWN_CAP')
            self.assertEqual(A.ordered_catalog(S,r)[0]['status'],'UNKNOWN_INCOMPLETE_CATALOG')

    def test_equal_full_rows_deduplicate_aliases_and_seed_parents(self):
        S=engine.System('aliases',{'S':[None,'a',None,None],'R':['b',None,None,'a'],'ALIAS':['b',None,None,'a'],'V':['b',None,'b',None]}, {(0,0):'S'},1,1,box=(-2,2,0,1))
        r=A.local_first_height(S)
        self.assertEqual(r['alias_classes_merged'],1);self.assertEqual(r['word_count'],1)
        # System now canonicalizes aliases before physical root enumeration.
        self.assertEqual(r['root_edges'],1);self.assertEqual(r['unique_roots'],1)

    def test_frozen_json_certificate_positions_are_restored_without_mutation(self):
        raw={'leaf':'P4','E':[[[0,0],'R'],[[1,0],'V']]}
        restored=A.replay_certificate(json.loads(json.dumps(raw)))
        self.assertEqual(restored['E'],[((0,0),'R'),((1,0),'V')])
        self.assertEqual(raw['E'][0][0],[0,0]);self.assertIsNone(A.replay_certificate(None))
        self.assertEqual({restored['E'][0][0]:'owner'}[(0,0)],'owner')

    def test_escape_certificate_without_E_is_dispatched_not_raised(self):
        # Escape certificates have a conclusion but need not carry a retained word E.
        raw={'leaf':'ESCAPE','reason':'P1: pump leaves the zone','at':[[63,0],'R']}
        self.assertIs(A.replay_certificate(raw),raw)
        with patch.object(A.hosts,'classify_call',return_value='ESCAPE_P1'),patch.object(A.observe,'_compatible',return_value=True):
            self.assertEqual(A.fixed_record_action(None,[],{},A.replay_certificate(raw),skip=True),'CONCLUSION1')

    def test_resume_only_one_missing_call_preserves_settled_bytes(self):
        from sim.results import digest
        model=json.loads((ROOT/'sim/fixtures/hosts/actual-history/408-A.json').read_text());old={'catalog_index':0,'REP_count':0,'pair':None,'certificate':None}
        receipt={'result':{'model_sha256':digest(model),'census':{'status':'COMPLETE_LOCAL_H','words':[{'path':model['paths']['O']},{'path':model['paths']['P']}]},'order':{'status':'COMPLETE_LOCAL_ORDER','indices':[0,1]},'fixed_calls':[old]}}
        with patch.object(A,'one_fixed_call',return_value={'catalog_index':1,'REP_count':0,'pair':None,'certificate':None}) as call:
            out=A.complete_pending_calls(model,receipt,seconds=1)
        self.assertEqual(call.call_count,1);self.assertEqual(call.call_args.args[2],1)
        self.assertEqual(out['fixed_calls'][0],old);self.assertEqual(len(receipt['result']['fixed_calls']),1)
        self.assertEqual(out['status'],'COMPLETE_RESUMED_FIXED_CALLS')

    def test_missing_record_stops_source_and_only_conflict_can_skip(self):
        S=self.system();word=S.census()[0][0]['path']
        self.assertEqual(A.fixed_record_action(S,word,S.seed,None,skip=True),'UNAVAILABLE_NO_REP')
        blocked=dict(S.seed);blocked[word[0][0]]='V'
        self.assertEqual(A.fixed_record_action(S,word,blocked,None,skip=True),'SKIPPED_CONFLICT')
        self.assertEqual(A.fixed_record_action(S,word,blocked,None,skip=False),'UNAVAILABLE_NO_REP')

    def test_duplicate_frozen_catalog_entry_fails_before_replay(self):
        from sim.results import digest
        model=json.loads((ROOT/'sim/fixtures/hosts/actual-history/408-A.json').read_text())
        fake={'result':{'model_sha256':digest(model),'census':{'status':'COMPLETE_LOCAL_H'},'order':{'status':'COMPLETE_LOCAL_ORDER','indices':[0,1]},'fixed_calls':[{'catalog_index':0},{'catalog_index':0}]}}
        with self.assertRaisesRegex(ValueError,'exactly once'):A.frozen_history_diagnostic(model,fake)

    def test_own_word_is_not_discarded_if_replay_does_not_block_it(self):
        S=self.system();S.ell2=3;word=next(r['path'] for r in S.census()[0] if engine.ell_glue(r['path'],3) is not None)
        census={'status':'COMPLETE_LOCAL_H','words':[{'path':word}]}
        model={'id':'guard','paths':{'O':[[*p,t] for p,t in word]}}
        with patch.object(A.shift4_zs,'system',return_value=S),patch.object(A,'local_first_height',return_value=census),patch.object(A.engine,'rep_pairs',return_value=([{'i':0,'j':1}],None)),patch.object(A.history,'lemma_510_bounded',return_value=({'E':word,'leaf':'P4'},60)),patch.object(A.ord2,'good',return_value=True),patch.object(A,'replay_literal',return_value={'assembly':S.seed,'stop':None,'retained_word':[]}):
            r=A.census_control(model)
        self.assertEqual(r['status'],'UNKNOWN_ENCLOSING_RECORD_DID_NOT_BLOCK_OWN_WORD')
        self.assertNotIn('actual_next',r)

    def test_occupied_history_seed_clear_and_zone_cut(self):
        S=engine.System('cycle',{'S':[None,'a',None,None],'T':['a','a','a','a']},{(0,0):'S'},2,1,box=(0,2,0,2))
        r=A.local_first_height(S,node_cap=2000)
        self.assertEqual(r['status'],'COMPLETE_LOCAL_H');self.assertGreater(r['zone_cut_prefixes'],0)
        for w in r['words']:
            ps=[p for p,t in w['path']];self.assertEqual(len(ps),len(set(ps)));self.assertNotIn((0,0),ps)

if __name__=='__main__':unittest.main()
