"""Tiny semantic fixtures, each tied to its authoritative Lean clause."""
import unittest
from _support import ROOT
from sim.core import PhysicalSystem, legal_attachments, validate_transition, validate_trace, seed_audit
from sim.core.adapters import from_tileviz
from sim.reference import enumerate_assemblies, validate_closure


class PhysicalRule(unittest.TestCase):
    def make(self, rows, seed, glues=None, dimension=2, **kwargs):
        return PhysicalSystem(dimension, glues or {'a': 1, 'b': 1}, rows, seed, **kwargs)

    def test_positive_blank_and_mismatch(self):
        # Glue.lean:25; Binding.lean:18,26,32.
        s = self.make({'S': [None, 'a', None, None], 'A': [None, None, None, 'a'],
                       'B': [None, None, None, 'b'], 'Blank': [None]*4}, { (0,0): 'S'})
        choices = {(x['position'], x['type']) for x in legal_attachments(s, s.seed)}
        self.assertEqual(choices, {((1,0), 'A')})
        self.assertEqual(s.bond_strength('S', 'B', 1), 0)
        self.assertEqual(s.bond_strength('Blank', 'Blank', 1), 0)

    def test_sum_mismatch_and_multiple_parents(self):
        # LocalAttachment.lean:25,34,41: mismatch contributes zero, never vetoes.
        rows = {'Left':['c','a',None,None], 'Right':['f',None,None,'a'],
                'UL':[None,'d','c',None], 'UR':[None,None,'f','e'],
                'Up':[None,'e','b','d'], 'T':[None,'a',None,'a']}
        seed = {(-1,0):'Left',(1,0):'Right',(0,1):'Up',(-1,1):'UL',(1,1):'UR'}
        s = self.make(rows, seed, glues={g:1 for g in 'abcdef'})
        strength, supports = s.strength(seed,(0,0),'T')
        self.assertEqual(strength,2); self.assertEqual(len(supports),2)
        after=dict(seed);after[0,0]='T'
        self.assertEqual(validate_transition(s,seed,((0,0),'T'),after)['status'],'MATCH')

    def test_fresh_immutable_inventory(self):
        # System.lean:58,65,111,134; LocalAttachment.lean:41.
        s=self.make({'S':[None,'a',None,None],'A':[None,None,None,'a']},{(0,0):'S'})
        with self.assertRaises(ValueError):validate_transition(s,s.seed,((0,0),'A'),{(0,0):'A'})
        with self.assertRaises(ValueError):validate_transition(s,s.seed,((1,0),'missing'),{(0,0):'S',(1,0):'missing'})
        self.assertEqual(validate_trace(s,[((1,0),'A'),((1,0),'A')],allow_agree=True)['actions'],['GROW','AGREE'])
        with self.assertRaises(ValueError):validate_trace(s,[((1,0),'A'),((1,0),'S')],allow_agree=True)

    def test_seed_positive_connectivity(self):
        # System.lean:26, seed_stable; geometry adjacency alone is insufficient.
        rows={'S':[None,'a',None,None],'A':[None,None,None,'a'],'X':[None]*4}
        s=self.make(rows,{(0,0):'S',(1,0):'A'})
        self.assertTrue(seed_audit(s)['stable_temperature_one'])
        with self.assertRaises(ValueError):self.make(rows,{(0,0):'S',(1,0):'X'})

    def test_dimensions_strength_domain_and_temperature(self):
        # TileType.lean:17,21; System.lean:26 (positive temperature).
        s=self.make({'S':['a',None,None,None,None,None],'A':[None,'a',None,None,None,None]},
                    {(0,0,7):'S'},dimension=3)
        self.assertEqual({x['position'] for x in legal_attachments(s,s.seed)},{(1,0,7)})
        for temperature in [0,-1,True]:
            with self.assertRaises(ValueError):self.make({'S':[None]*4},{(0,0):'S'},temperature=temperature)
        with self.assertRaises(ValueError):self.make({'S':[None]*4},{(0,0):'S'},glues={'a':-1})
        zero=self.make({'S':[None,'a',None,None],'A':[None,None,None,'a']},{(0,0):'S'},glues={'a':0})
        self.assertEqual(list(legal_attachments(zero,zero.seed)),[])

    def test_whole_closure_and_cap(self):
        # System.lean:75,181: finite all-choice relation, not one FIFO/path run.
        s=self.make({'S':[None,'a',None,None],'A':[None,None,None,'a'],'B':['b',None,None,'a']},{(0,0):'S'})
        raw=enumerate_assemblies(s,seconds=.2)
        self.assertEqual((raw['summary']['closure_status'],len(raw['states'])),('COMPLETE',3))
        self.assertEqual(validate_closure(s,raw,seconds=.2)['status'],'MATCH')
        capped=enumerate_assemblies(s,states_cap=1,seconds=.2)
        self.assertEqual(capped['summary']['closure_status'],'UNKNOWN')

if __name__=='__main__':unittest.main()
