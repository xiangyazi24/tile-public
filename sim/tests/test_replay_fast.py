"""F1/F4 bounded contracts; the 5000-step benchmark is a separate batch CLI."""
import unittest
from unittest.mock import patch
from _support import ROOT
import sim.core.physical as physical
from sim.core import PhysicalSystem, replay_literal, validate_assembly, seed_audit


def line_system():
    return PhysicalSystem(2,{'g':1},{'S':[None,'g',None,None],
                           'R':[None,'g',None,'g']},{(0,0):'S'})


def cooperative_system():
    rows={'L':['s','a',None,None],'UL':[None,'s','s',None],
          'U':[None,None,'b','s'],'T':['b','c',None,'a'],
          'End':[None,None,None,'c']}
    return PhysicalSystem(2,{'a':1,'b':1,'s':2,'c':2},rows,
                          {(-1,0):'L',(-1,1):'UL',(0,1):'U'},temperature=2)


class FastReplay(unittest.TestCase):
    def compare(self,system,word,initial=None):
        fast=replay_literal(system,word,initial=initial)
        audit=replay_literal(system,word,initial=initial,audit=True)
        for key in ('retained_word','assembly','stop','initial_producibility','initial_validation'):
            self.assertEqual(fast[key],audit[key])
        self.assertEqual([e['action'] for e in fast['events']], [e['action'] for e in audit['events']])
        self.assertEqual(fast['audit_mode'],'initial_plus_local')
        self.assertEqual(audit['audit_mode'],'full_transition')
        # Actual full cut/connectivity checks on each tiny successful after-state.
        current=dict(system.seed if initial is None else initial)
        for event in fast['events']:
            if event['action']=='GROW':
                current[event['position']]=event['requested_type']
                self.assertTrue(validate_assembly(system,current)['stable'])
        return fast

    def test_tau1_exact_prefix_and_owner_stop(self):
        self.compare(line_system(),[((1,0),'R'),((2,0),'R'),((1,0),'R'),
                                    ((3,0),'R'),((1,0),'S'),((90,90),'missing')])

    def test_tau1_exact_unavailable_stop(self):
        self.compare(line_system(),[((1,0),'R'),((2,0),'R'),((90,90),'R')])

    def test_tau2_cooperative_birth_and_after_stability(self):
        system=cooperative_system()
        result=self.compare(system,[((0,0),'T'),((1,0),'End'),((0,0),'T'),((2,0),'End')])
        first=result['events'][0]['validation']
        self.assertEqual(first['strength'],2)
        self.assertEqual([s['strength'] for s in first['supports']],[1,1])
        self.assertEqual(result['stop']['action'],'NO_LEGAL_ATTACHMENT')
        self.assertEqual(result['initial_producibility'],'SEED')

    def test_tau2_wrong_owner_order(self):
        self.compare(cooperative_system(),[((0,0),'T'),((0,0),'L'),((9,9),'missing')])

    def test_initial_cut_is_not_carried_as_a_later_measurement(self):
        system=PhysicalSystem(2,{'strong':4,'new':2},
            {'L':['new','strong',None,None],'R':[None,None,None,'strong'],
             'T':[None,'new','new',None],'End':[None,None,None,'new']},
            {(0,0):'L',(1,0):'R'},temperature=2)
        word=[((0,1),'T'),((1,1),'End')]
        fast=self.compare(system,word);audit=replay_literal(system,word,audit=True)
        self.assertEqual(fast['initial_validation']['binding_min_cut'],4)
        self.assertEqual(fast['initial_validation']['assembly_sites'],2)
        later=fast['events'][1]['validation']['predecessor']
        self.assertIsNone(later['binding_min_cut']);self.assertEqual(later['assembly_sites'],3)
        self.assertEqual(later['stability_method'],'fresh_attachment_cut_induction')
        self.assertEqual(audit['events'][1]['validation']['predecessor']['binding_min_cut'],2)
        self.assertEqual(fast['initial_validation']['binding_min_cut'],4)

    def test_initial_validation_once_no_per_birth_audit(self):
        system=line_system();word=[((i,0),'R') for i in range(1,8)]
        initial=dict(system.seed);seen=[]
        local=physical._validate_fresh_attachment
        def inspect_local(system,before,p,t):
            seen.append(id(before));return local(system,before,p,t)
        with patch.object(physical,'validate_assembly',wraps=physical.validate_assembly) as whole, \
             patch.object(physical,'validate_transition',wraps=physical.validate_transition) as transition, \
             patch.object(physical,'_validate_fresh_attachment',side_effect=inspect_local):
            result=replay_literal(system,word,initial=initial)
            self.assertEqual(whole.call_count,1);self.assertEqual(transition.call_count,0)
        self.assertEqual(len(set(seen)),1)
        self.assertIsNone(result['stop']);self.assertEqual(initial,dict(system.seed))
        self.assertEqual(result['initial_producibility'],'NOT_CHECKED')

    def test_explicit_audit_calls_full_transition(self):
        system=line_system();word=[((i,0),'R') for i in range(1,4)]
        with patch.object(physical,'validate_assembly',wraps=physical.validate_assembly) as whole, \
             patch.object(physical,'validate_transition',wraps=physical.validate_transition) as transition:
            result=replay_literal(system,word,audit=True)
            self.assertEqual(whole.call_count,4);self.assertEqual(transition.call_count,3)
        self.assertEqual(len(result['retained_word']),3)

    def test_invalid_initial_does_not_start_either_mode(self):
        self.compare(line_system(),[],initial={(0,0):'S',(10,10):'R'})


class SharedConnectivity(unittest.TestCase):
    def test_seed_and_stability_use_same_positive_component(self):
        system=line_system();connected={(0,0):'S',(1,0):'R',(2,0):'R'}
        with patch.object(physical,'_positive_component',wraps=physical._positive_component) as component:
            self.assertTrue(physical._stability(system,connected)[0]);self.assertEqual(component.call_count,1)
        with patch.object(physical,'_positive_component',wraps=physical._positive_component) as component:
            self.assertTrue(seed_audit(system)['seed_stable']);self.assertEqual(component.call_count,1)
        self.assertEqual(physical._positive_component(system,connected),set(connected))

    def test_disconnected_or_mismatching_sites_remain_unstable(self):
        rows={'S':[None,'a',None,None],'Wrong':[None,None,None,'b']}
        system=PhysicalSystem(2,{'a':1,'b':1},rows,{(0,0):'S',(1,0):'Wrong'},require_stable_seed=False)
        self.assertEqual(len(physical._positive_component(system,system.seed)),1)
        self.assertEqual(physical._stability(system,system.seed),(False,0))
        self.assertFalse(seed_audit(system)['seed_stable'])
        self.assertFalse(seed_audit(system)['stable_temperature_one'])

    def test_tau2_preserves_exact_cut_and_connectivity_diagnostics(self):
        system=cooperative_system()
        with patch.object(physical,'_positive_component',wraps=physical._positive_component) as component:
            result=seed_audit(system);self.assertEqual(component.call_count,1)
        self.assertTrue(result['seed_stable']);self.assertTrue(result['stable_temperature_one'])
        self.assertEqual(result['binding_min_cut'],2)

if __name__=='__main__':unittest.main()
