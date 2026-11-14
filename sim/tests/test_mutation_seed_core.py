# 5AA2 DEFECT-ENCODED: DB61 Conflict / type identity; MW17 L316-318,441-444.
"""Narrow F4 mutation-admission controls; no production census/frame claim."""
import copy
import random
import unittest
from unittest.mock import patch
from _support import ROOT
from sim import core
import sim.core.physical as physical
from sim.mw17 import engine, harness, mutate


def parent_description():
    return {'name':'mutation-seed-core','m':1,'h':2,'ell2':1,
            'types':{'L':[None,'a',None,None],'R':[None,None,None,'a'],
                     'Unused':['inert',None,None,None]},
            'seed':{'0,0':'L','1,0':'R'},'rank':{'L':0,'R':1,'Unused':2},
            'zone':{'kind':'box','box':[-1,2,-1,1]}}


class MutationSeedCore(unittest.TestCase):
    def admission(self, connected):
        parent=parent_description();saved=copy.deepcopy(parent)
        child=copy.deepcopy(parent)
        if connected:
            child['types']['Unused'][1]='inert'
        else:
            child['types']['R'][3]='cut'
        # The child reaches seed admission: aliases, zone and hash do not reject it.
        self.assertTrue(harness.full_row_identity(child)['injective'])
        self.assertEqual(child['zone'],parent['zone'])
        self.assertNotEqual(harness.canonical_hash(child),harness.canonical_hash(parent))
        self.assertEqual(set(child['seed']),{'0,0','1,0'})
        self.assertTrue(all(t in child['types'] for t in child['seed'].values()))
        constructed=[];audits=[]
        real_from_json=harness.from_json
        def build(description):
            system=real_from_json(description);constructed.append(system);return system
        def audit(system):
            result=core.seed_audit(system);audits.append((system,result));return result
        def operation(description,rng):
            return copy.deepcopy(child),'test:connected-control' if connected else 'test:cut-seed-bond'
        with patch.object(harness,'from_json',side_effect=build) as constructor, \
             patch.object(harness,'seed_audit',side_effect=audit) as admission, \
             patch.object(physical,'_positive_component',wraps=physical._positive_component) as component, \
             patch.object(engine.System,'bonds',side_effect=AssertionError('legacy seed BFS must not run')):
            result=mutate.mutate(parent,random.Random(1),op=operation,tries=1)
            self.assertEqual(constructor.call_count,1)
            self.assertEqual(admission.call_count,1)
            # One constructor audit, one actual admission audit; seeing only the
            # constructor would also pass with the old parallel BFS, so is insufficient.
            self.assertEqual(component.call_count,2)
        self.assertIs(audits[0][0],constructed[0].physical_system)
        self.assertEqual(audits[0][1]['seed_stable'],connected)
        self.assertEqual(audits[0][1]['positive_connected_sites'],2 if connected else 1)
        self.assertEqual(parent,saved)
        if connected:
            self.assertIsNotNone(result)
            self.assertEqual(result[0]['seed'],child['seed'])
            self.assertIn('mutation',result[0])
        else:
            self.assertIsNone(result)
        return audits[0][1]

    def test_shape_connected_cut_bond_child_rejected_through_mutate(self):
        result=self.admission(False)
        self.assertFalse(result['stable_temperature_one'])

    def test_connected_child_accepted_through_mutate(self):
        result=self.admission(True)
        self.assertTrue(result['stable_temperature_one'])

    def test_empty_unknown_malformed_and_outside_preserve_false(self):
        base=parent_description();cases=[]
        empty=copy.deepcopy(base);empty['seed']={};cases.append(empty)
        unknown=copy.deepcopy(base);unknown['seed']['1,0']='missing';cases.append(unknown)
        malformed=copy.deepcopy(base);malformed['seed']={'bad':'L'};cases.append(malformed)
        outside=copy.deepcopy(base);outside['zone']['box']=[0,0,0,0];cases.append(outside)
        for description in cases:
            with self.subTest(seed=description['seed']), \
                 patch.object(harness,'seed_audit',wraps=core.seed_audit) as admission:
                self.assertFalse(harness.valid_seed(description))
                self.assertEqual(admission.call_count,0)

    def test_legacy_alias_names_and_ranks_are_not_rewritten(self):
        description=parent_description()
        description['types']['Alias']=list(description['types']['L'])
        description['rank']['Alias']=-1
        description['seed']['0,0']='Alias'
        saved=copy.deepcopy(description)
        observed=[]
        def audit(system):
            observed.append(system)
            return core.seed_audit(system)
        with patch.object(harness,'seed_audit',side_effect=audit), \
             patch.object(engine.System,'bonds',side_effect=AssertionError('legacy seed BFS must not run')):
            self.assertTrue(harness.valid_seed(description))
        self.assertEqual(description,saved)
        self.assertEqual(observed[0].identity_mode,'physical')
        self.assertEqual(observed[0].seed[(0,0)],'L')

if __name__=='__main__':unittest.main()
