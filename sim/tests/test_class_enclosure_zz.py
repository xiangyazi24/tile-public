import gzip
import hashlib
import json
import sys
from types import SimpleNamespace
import unittest
from _support import ROOT
import test_oib_zy as T
from sim.mw17 import class_enclosure_zz as C, oib_zy as O, cut_population_zw as Z


def K_fixture():
    data=(ROOT/'sim/fixtures/hosts/oib-zy-K-failure.json.gz').read_bytes()
    assert hashlib.sha256(data).hexdigest()=='367e7b75bf975c87587cd18010da6141d9b0ec97dbef8ec5bd12d9ba653893f2'
    previous=Z.trusted_integer_json()
    try:return json.loads(gzip.decompress(data))
    finally:
        if previous is not None:sys.set_int_max_str_digits(previous)


class FullCallEnclosure(unittest.TestCase):
    def test_real_full_no_conflict_losing_control_and_terminal_reference(self):
        f,v=T.fixture();S,H,full,cut,cs,ranks,order,model,constructor=O.admit(v,f['prior'])
        dead=f['loss']['dead_states'][0]
        routes=[dict(id='L',mode='LOSING',order=dead['canonical_route'],remaining=dead['remaining'])]
        old=O.observe(S,H,full,cut,cs,ranks,routes)
        result=C.analyse(S,H,full,cut,cs,ranks,order,old,old['events'])
        self.assertEqual(result['event_targets'],1)
        self.assertEqual(result['terminal_stop_count'],1)
        self.assertEqual(result['no_full_conflict_event_targets'],1)
        self.assertEqual(result['no_full_conflict_terminal_stops'],1)
        row=result['events'][0]
        self.assertEqual(row['enclosure']['before_P']['P_turn_status'],'RECORDED_TERMINAL_PROBE')
        self.assertEqual(row['enclosure']['local_diagnostic']['status'],'PROBED')
        self.assertFalse(row['enclosure']['local_diagnostic']['P_blocked_after'])
        frozen=dict(O.snapshot(result['no_conflict_support']),model=model,constructor=constructor)
        self.assertEqual(C.check_no_conflict_support(frozen),2)
        # The same saved route without a recorded P turn/probe is labelled END-only.
        missing=dict(old,histories=[dict(h,terminal_stops=[]) for h in old['histories']])
        omitted=C.analyse(S,H,full,cut,cs,ranks,order,missing,old['events'])['events'][0]['enclosure']['before_P']
        self.assertEqual(omitted['P_turn_status'],'NO_RECORDED_P_TURN')
        self.assertIsNone(omitted['visited']['max_c'])
        self.assertIsNone(omitted['physical_prefix_coverage_at_reference'])
        self.assertIsNotNone(omitted['route_end_only']['visited']['max_c'])

    def test_full_call_classes_keep_different_cutoffs_and_local_probe_is_not_propagated(self):
        f=K_fixture();S=Z.system(f['model'],f['constructor']);H=[O.W.hosts._word(P) for P in f['natives']]
        full=dict(f['original_calls']['__ordered_map__']);cut=dict(f['cut_calls']['__ordered_map__'])
        cs={int(n):m['c'] for n,m in f['members'].items()};ranks={int(n):m['printed_rank'] for n,m in f['members'].items()}
        order=f['K_ORDER_history']['order'];classes,membership=C.call_classes(S,H,full,cs,ranks,order)
        self.assertEqual(membership[19],membership[20])
        group=classes[membership[19]]
        self.assertNotEqual(cs[19],cs[20]);self.assertLess(group['c_min'],group['c_max'])
        positions=sorted(order.index(n) for n in group['members'])
        self.assertEqual(group['K_order_contiguous'],positions[-1]-positions[0]+1==len(positions))
        old=dict(histories=[f['K_ORDER_history']]);events=[f['failures'][0],f['observed_acknowledgement']]
        result=C.analyse(S,H,full,cut,cs,ranks,order,old,events)
        self.assertEqual(result['histories'][0]['order'],order)
        row=result['events'][0];probe=result['local_probes'][row['enclosure']['local_probe_id']]
        self.assertTrue(row['enclosure']['local_diagnostic']['P_blocked_after'])
        self.assertTrue(row['enclosure']['local_diagnostic']['static_d_star_le_compatible_max'])
        self.assertEqual(probe['first_stage'],positions[0])
        self.assertEqual(probe['first_recorded_member'],order[positions[0]])
        self.assertEqual(row['enclosure']['before_P']['P_turn_status'],'RECORDED_TURN')
        self.assertIn('physical_prefix_coverage_at_reference',row['enclosure']['before_P'])
        self.assertIn('not propagated',probe['scope'])

    def test_geometric_negative_epsilon_and_type_only_divergence(self):
        types={t:{d:t+d for d in 'NESW'} for t in ('A','B','C','D')}
        S=SimpleNamespace(types=types,rank={'A':0,'B':1,'C':2,'D':3},ell2=1)
        A=[((1,0),'A'),((0,0),'B'),((0,1),'C')]
        B=[((1,0),'A'),((0,0),'B'),((-1,0),'D')]
        result=C.native_side(S,[A,B],[1,1],0,1)
        self.assertEqual(result['ell_Z']['sign'],-1)
        self.assertEqual(result['status'],'GEOMETRIC_TURN')
        self.assertEqual(result['source']['epsilon_turn_ranks'],{'older':0,'current':1})
        self.assertTrue(result['P_on_Z_priority_side'])
        typed=A[:-1]+[((0,1),'D')]
        result=C.native_side(S,[A,typed],[1,1],0,1)
        self.assertEqual(result['status'],'TYPE_PRIORITY')
        self.assertIsNone(result['P_on_Z_priority_side'])
        self.assertEqual(C.native_side(S,[A,A],[1,1],0,1)['status'],'NO_DIVERGENCE')
        shifted=[((x,y+2),t) for (x,y),t in A]
        self.assertEqual(C.native_side(S,[A,shifted],[1,1],0,1)['status'],'NO_SHARED_ELL')
        self.assertEqual(C.native_side(S,[A[:2],A],[1,1],0,1)['status'],'EXHAUSTION')

    def test_missing_turn_and_physical_prefix_are_distinct_from_processed_reach(self):
        self.assertEqual(C.P_turn_reference([3,7],{2},3),{'status':'RECORDED_TURN','index':0})
        self.assertEqual(C.P_turn_reference([3,7],{2},2),{'status':'RECORDED_TERMINAL_PROBE','index':2})
        self.assertEqual(C.P_turn_reference([3,7],{2},5),{'status':'NO_RECORDED_P_TURN','index':None})
        types={t:{d:t+d for d in 'NESW'} for t in ('A','B')};types['AliasA']=types['A']
        S=SimpleNamespace(types=types);E=[((0,0),'A'),((1,0),'B')]
        self.assertEqual(C.physical_prefix_coverage(S,E,{(0,0):'AliasA'})['physical_prefix_length'],1)
        bad=C.physical_prefix_coverage(S,E,{(0,0):'AliasA',(1,0):'A'})
        self.assertEqual((bad['physical_prefix_length'],bad['reason']),(1,'WRONG_FULL_TYPE'))
        self.assertEqual(C.physical_prefix_coverage(S,E,dict(E))['reason'],'COMPLETE_FULL_E_PREFIX')


if __name__=='__main__':unittest.main()
