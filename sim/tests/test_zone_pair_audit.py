"""Tiny physical replay and synthetic formula controls, never population runs."""
import copy
import json
import unittest
from unittest.mock import patch

from _support import ROOT
from sim.mw17 import engine, harness, ord2
from sim.mw17.zone_pair_audit import (
    _conflict, _killer_class, _printed_scan, apply_admission, measure_description)


def fixture():
    d = {'name':'tiny-replay','types':{'T':['a']*4,'U':['b','a','a','a']},
         'seed':{'0,0':'T'}, 'm':1, 'h':1, 'ell2':3,
         'zone':{'kind':'flippedL','m':1,'N':16}}
    S = harness.from_json(d)
    O = [((1,0),'T'),((2,0),'T'),((2,1),'T')]
    H = [((1,0),'T'),((2,0),'T'),((3,0),'T'),((3,1),'T')]
    items = [(0,O,engine.ell_glue(O,3)),(1,H,engine.ell_glue(H,3))]
    c = dict(leaf='P4',i=0,j=1,k=1,Q=[((1,0),'T'),((2,0),'U')],
             E=[((1,0),'T'),((2,0),'U')])
    c.update({f:True for f in ord2.GOOD_FIELDS})
    calls = {0:{'status':'COMPLETE','permitted':True,'certificate':c}}
    return S,items,calls


class ZonePairAuditTests(unittest.TestCase):
    def measure_carrier_control(self, *, pumped_retained, departure_index,
                                require_pumped_carrier=True):
        """Synthetic fork classification control; census/calls are fixed."""
        S,items,calls=fixture()
        d={'name':'carrier-class-control','types':{'T':['a']*4,'U':['b','a','a','a']},
           'seed':{'0,0':'T'},'m':1,'h':10,'ell2':3,
           'zone':{'kind':'flippedL','m':1,'N':16}}
        members=[{'seed_parent':(0,0),'path':P} for _,P,_ in items]
        pair={'i':0,'j':1,'delta':(1,0),'label':'a'}
        cert=calls[0]['certificate']
        records={0:{'F':items[0][1],'visible_crossing':items[0][2],
                    'departure_index':departure_index,
                    'pumped_departure':{'holds':pumped_retained},
                    'pumped_departure_retained':pumped_retained}}
        schedule={'status':'COMPLETE','survivors':[],'blocked':[True,True],
                  'stages':[{'item_pos':0,'action':'REPLAY'},{'item_pos':1,'action':'SKIP'}]}
        turns={0:{'action':'REPLAY'},1:{'action':'SKIP'}}
        direct={'status':'YES','hypotheses':{k:{'holds':True} for k in
                ('legal_seed_rooted_path','h_successful','temperature_one')}}
        with patch.object(engine.System,'census',return_value=(members,[],[],2,set())), \
             patch.object(engine,'order_H',return_value=items), \
             patch.object(engine,'rep_pairs',return_value=([pair],items[0][2])), \
             patch.object(engine,'lemma_510',return_value=cert), \
             patch('sim.mw17.zone_pair_audit.check_lemma58_pair',return_value=direct), \
             patch('sim.mw17.zone_pair_audit._printed_scan',return_value=(schedule,records,turns)), \
             patch('sim.mw17.zone_pair_audit.first_fork',return_value={'inward':True,'r':2}):
            return measure_description(d,require_pumped_carrier=require_pumped_carrier)

    def test_literal_carrier_class_includes_nonpumped_inward_fork(self):
        old=self.measure_carrier_control(pumped_retained=False,departure_index=3)
        literal=self.measure_carrier_control(pumped_retained=False,departure_index=3,
                                             require_pumped_carrier=False)
        self.assertEqual(old['pairs'],[])
        self.assertEqual(len(literal['pairs']),1,literal.get('error'))
        pair=literal['pairs'][0]
        self.assertFalse(pair['pumped_departure_retained'])
        self.assertFalse(pair['fork_on_retained_pumped_branch'])
        self.assertIn('actual_installed_retained_carrier',pair['class']['checks'])
        self.assertNotIn('actual_installed_retained_pumped_carrier',pair['class']['checks'])
        self.assertFalse(literal['scope']['require_pumped_carrier'])

    def test_old_pumped_subset_remains_in_literal_carrier_class(self):
        old=self.measure_carrier_control(pumped_retained=True,departure_index=1)
        literal=self.measure_carrier_control(pumped_retained=True,departure_index=1,
                                             require_pumped_carrier=False)
        ids=lambda row:[(p['O_item_pos'],p['H_item_pos'],p['b'],p['mu_H']) for p in row['pairs']]
        self.assertEqual(len(old['pairs']),1,old.get('error'))
        self.assertEqual(ids(old),ids(literal))
        self.assertTrue(literal['pairs'][0]['fork_on_retained_pumped_branch'])

    def test_first_killer_is_conflicting_birth_and_skipped_call_not_needed(self):
        S,items,calls = fixture()
        schedule,records,turns = _printed_scan(S,items,calls)
        self.assertEqual(schedule['status'],'COMPLETE')
        self.assertEqual([s['action'] for s in schedule['stages']],['REPLAY','SKIP'])
        k = turns[1]['killer']
        self.assertEqual((k['item_pos'],k['E_K_request_index'],k['native_index']),(0,1,1))
        self.assertEqual(k['owner_type'],'U')
        self.assertTrue(schedule['every_native_blocked'])
        self.assertTrue(schedule['GB4'])
        self.assertEqual(schedule['survivors'],[])

    def test_live_native_own_replay_reports_exact_blocking_birth(self):
        S,items,calls=fixture()
        schedule,_,turns=_printed_scan(S,items[:1],calls)
        stage=turns[0]
        self.assertEqual(stage['action'],'REPLAY')
        self.assertEqual(stage['killer_timing'],'DURING_NATIVE_REPLAY')
        killer=stage['killer']
        self.assertEqual((killer['item_pos'],killer['native_index'],
                          killer['E_K_request_index'],killer['position']),
                         (0,1,1,(2,0)))
        self.assertEqual(killer['owner_type'],'U')
        classified=_killer_class(S,1,items[0][1],items[0][1],killer,items,
                                  [{'seed_parent':(0,0)} for _ in items],H_item_pos=0)
        self.assertEqual(classified['classification'],'H_OWN_E')
        self.assertTrue(schedule['every_native_blocked'])

    def test_agreement_does_not_steal_birth_ownership(self):
        S,items,calls = fixture()
        unaffected = [((1,0),'T'),((1,1),'T')]
        items.insert(1,(2,unaffected,{'index':0,'y':0,'sign':1}))
        calls[1] = calls[0]
        schedule,_,turns = _printed_scan(S,items,calls)
        self.assertEqual(turns[2]['killer']['item_pos'],0)
        self.assertEqual(schedule['stages'][1]['action'],'REPLAY')

    def test_unavailable_live_call_is_unknown_not_survivor(self):
        S,items,calls = fixture()
        items.append((2,[((1,0),'T'),((1,1),'T')],{'index':0,'y':0,'sign':1}))
        schedule,_,_ = _printed_scan(S,items,calls)
        self.assertEqual(schedule['status'],'UNKNOWN')
        self.assertIsNone(schedule['GB4'])
        self.assertIsNone(schedule['every_native_blocked'])
        self.assertEqual(schedule['survivors'],[])
        self.assertIn(2,schedule['observed_compatible_native_positions'])

    def test_illegal_birth_is_unknown_not_a_complete_replay(self):
        S,items,calls = fixture()
        calls[0]['certificate']['E'] = [((50,50),'U')]
        schedule,_,_ = _printed_scan(S,items,calls)
        self.assertEqual(schedule['status'],'UNKNOWN')
        self.assertEqual(schedule['stages'][0]['stop']['action'],'NO_LEGAL_ATTACHMENT')
        self.assertEqual(schedule['survivors'],[])

    def test_complete_literal_survivors_are_explicit(self):
        S,items,calls = fixture()
        calls[0]['certificate']['E'] = [((1,0),'T'),((0,0),'U')]
        calls[1] = calls[0]
        schedule,_,_ = _printed_scan(S,items,calls)
        self.assertEqual(schedule['status'],'COMPLETE')
        self.assertFalse(schedule['GB4'])
        self.assertEqual(schedule['survivors'],[0,1])

    def test_full_row_alias_equality_in_static_b_mu(self):
        S,_,_ = fixture()
        S.types['Alias'] = dict(S.types['T'])
        self.assertIsNone(_conflict(S,[((1,0),'Alias')],{(1,0):'T'}))
        self.assertEqual(_conflict(S,[((1,0),'Alias'),((2,0),'U')],
                                   {(1,0):'T',(2,0):'T'}),1)

    def test_exact_hybrid_requires_typed_tail_and_O_parent(self):
        S,_,_ = fixture()
        F = [((1,0),'T'),((2,0),'T'),((3,0),'T')]
        H = [((1,0),'T'),((1,1),'T'),((2,1),'T'),((3,1),'T')]
        K = F[:2]+H[2:]
        items = [(0,F,None),(1,K,None),(2,H,None)]
        members = [{'seed_parent':(0,0)} for _ in items]
        killer = {'item_pos':1}
        result = _killer_class(S,0,H,F,killer,items,members)
        # K does not contact H at the splice, so a suffix alone is not enough.
        self.assertFalse(result['exact_carrier_prefix_H_tail'])
        H = [((1,0),'T'),((2,0),'T'),((2,1),'T'),((3,1),'T')]
        result = _killer_class(S,0,H,F,killer,items,members)
        self.assertTrue(result['exact_carrier_prefix_H_tail'])
        self.assertEqual(result['classification'],'EXACT_CARRIER_PREFIX_H_TAIL_HYBRID')
        members[1]['seed_parent'] = (-1,0)
        self.assertFalse(_killer_class(S,0,H,F,killer,items,members)['exact_carrier_prefix_H_tail'])
        one_overlap = F[:2]+[H[-1]]
        items[1] = (1,one_overlap,None)
        self.assertFalse(_killer_class(S,0,H,F,killer,items,members)['actual_K_H_shared_tail_after_contact'])

    def test_carrier_contact_hybrid_can_have_a_different_prefix(self):
        S,_,_ = fixture()
        F = [((1,0),'T'),((2,0),'T'),((3,0),'T')]
        K = [((1,0),'T'),((1,1),'T'),((2,1),'T'),((2,0),'T'),((3,0),'T'),((3,1),'T')]
        H = [((1,-1),'T'),((2,-1),'T'),((2,0),'T'),((3,0),'T'),((3,1),'T')]
        items = [(0,F,None),(1,K,None),(2,H,None)]
        members = [{'seed_parent':(0,0)} for _ in items]
        result = _killer_class(S,0,H,F,{'item_pos':1},items,members)
        self.assertTrue(result['actual_K_H_shared_tail_after_contact'])
        self.assertTrue(result['shared_tail_contact_on_O_carrier'])
        self.assertFalse(result['exact_carrier_prefix_H_tail'])
        self.assertEqual(result['classification'],'CARRIER_CONTACT_H_TAIL_HYBRID')
        self.assertEqual(result['shared_tail_carrier_contact']['K_index'],3)
        self.assertEqual(result['shared_tail_carrier_contact']['H_index'],2)
        self.assertEqual(result['shared_tail_carrier_contact']['F_O_index'],1)
        self.assertEqual(result['shared_tail_carrier_contact']['typed_tail_length_after_contact'],2)

    def test_class_is_per_pair_and_certificate_identity_is_required(self):
        row = {'description':{'m':1,'zone':{'N':16}},
               'physical_semantic_sha256':'abc',
               'printed_schedule':{'status':'COMPLETE','survivors':[]},
               'pairs':[{'class':{'checks':{'direct_O':True,'direct_H':True}},
                         'H_live':True,'b_le_mu':True},
                        {'class':{'checks':{'direct_O':False,'direct_H':True}},
                         'H_live':False,'b_le_mu':True}]}
        apply_admission(row,{'status':'YES'})
        self.assertEqual(row['pairs'][0]['class']['status'],'UNKNOWN')
        apply_admission(row,{'status':'YES','system_hash':'abc','zone':{'m':1}})
        self.assertEqual(row['pairs'][0]['class']['status'],'UNKNOWN')
        apply_admission(row,{'status':'YES','system_hash':'abc','zone':{'m':1,'N':17}})
        self.assertEqual(row['pairs'][0]['class']['status'],'NO')
        admission = {'status':'YES','system_hash':'abc','zone':{'m':1,'N':16}}
        apply_admission(row,admission)
        self.assertEqual([p['class']['status'] for p in row['pairs']],['YES','NO'])
        self.assertEqual(row['counts']['certified_inward_pairs'],1)
        self.assertEqual(row['counts']['live_early'],1)
        self.assertEqual(row['counts']['skipped_early'],0)
        apply_admission(row,{**admission,'system_hash':'different'})
        self.assertEqual(row['counts']['certified_inward_pairs'],0)

    def test_skipped_H_call_availability_does_not_narrow_literal_class(self):
        row = {'description':{'m':1,'zone':{'N':16}},
               'physical_semantic_sha256':'abc',
               'printed_schedule':{'status':'COMPLETE','survivors':[]},
               'pairs':[{'class':{'checks':{'direct_O':True,'direct_H':True,
                                          'selected_H_call_permitted':False}},
                         'H_live':False,'b':2,'mu_H':3,'b_le_mu':True}]}
        apply_admission(row,{'status':'YES','system_hash':'abc','zone':{'m':1,'N':16}})
        pair = row['pairs'][0]
        self.assertEqual(pair['class']['status'],'YES')
        self.assertNotIn('selected_H_call_permitted',pair['class']['checks'])
        self.assertIsNone(pair['b'])
        self.assertIsNone(pair['mu_H'])
        self.assertIsNone(pair['b_le_mu'])
        self.assertEqual(row['counts']['static_measurement_unknown'],1)
        self.assertEqual(row['counts']['static_early'],0)

    def test_readback_upgrade_uses_saved_words_without_simulating(self):
        S,_,_ = fixture()
        F = [((1,0),'T'),((2,0),'T'),((3,0),'T')]
        K = [((1,0),'T'),((1,1),'T'),((2,1),'T'),((2,0),'T'),((3,0),'T'),((3,1),'T')]
        H = [((1,-1),'T'),((2,-1),'T'),((2,0),'T'),((3,0),'T'),((3,1),'T')]
        d = {'types':{t:[r[x] for x in 'NESW'] for t,r in S.types.items()},
             'seed':{'0,0':'T'},'m':1,'h':1,'ell2':3,
             'zone':{'kind':'flippedL','m':1,'N':16}}
        row = {'description':d,'physical_semantic_sha256':'abc',
               'H':{'members':[{'seed_parent':(0,0)} for _ in range(3)]},
               'actual_order':[{'original_H_id':n,'word':w,'visible_crossing':None}
                               for n,w in enumerate((F,K,H))],
               'printed_schedule':{'status':'COMPLETE','survivors':[],
                                   'retained_records':[{'item_pos':0,'F':F}]},
               'pairs':[{'O_item_pos':0,'H_item_pos':2,
                         'class':{'checks':{'direct_O':True,'direct_H':True,
                                           'selected_H_call_permitted':True}},
                         'killer':{'item_pos':1,'classification':'OTHER'},
                         'H_live':False,'b':1,'mu_H':2,'b_le_mu':True}]}
        with patch.object(engine.System,'census',side_effect=AssertionError('must not census')), \
             patch('sim.mw17.zone_pair_audit.replay_literal',side_effect=AssertionError('must not replay')):
            apply_admission(row,{'status':'YES','system_hash':'abc','zone':{'m':1,'N':16}})
        self.assertEqual(row['pairs'][0]['killer']['classification'],'CARRIER_CONTACT_H_TAIL_HYBRID')
        self.assertEqual(row['counts']['static_early_shared_tail_hybrid'],1)
        self.assertEqual(row['counts']['static_early_carrier_contact_shared_tail_hybrid'],1)
        self.assertEqual(row['counts']['static_early_exact_prefix_hybrid'],0)
        self.assertEqual(row['counts']['static_early_own_carrier'],0)

    def test_census_cap_and_empty_H_are_distinct(self):
        d = {'name':'tiny-empty','types':{'S':[None,'a',None,None],
             'End':[None,None,None,'a']}, 'seed':{'0,0':'S'},
             'm':1,'h':10,'ell2':3,'zone':{'kind':'flippedL','m':1,'N':16}}
        row = measure_description(d,census_cap=2)
        self.assertTrue(row['H']['complete'])
        self.assertEqual(row['H']['count'],0)
        self.assertEqual(row['printed_schedule']['status'],'COMPLETE')
        self.assertEqual(row['counts']['certified_inward_pairs'],0)
        with patch.object(engine.System,'census',side_effect=RuntimeError('census cap exceeded')):
            capped = measure_description(d,census_cap=1)
        self.assertFalse(capped['H']['complete'])
        self.assertEqual(capped['status'],'UNKNOWN')
        self.assertEqual(capped['printed_schedule']['survivors'],[])
        self.assertEqual(json.loads(json.dumps(row)),row)


if __name__ == '__main__':
    unittest.main()
