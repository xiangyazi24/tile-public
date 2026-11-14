# 5AA2 DEFECT-ENCODED: DB61 Conflict / type identity; MW17 L316-318,441-444.
"""314 C01--C12: small executable physical semantics and countercontrols."""
from _support import ROOT
import unittest
from types import SimpleNamespace
from sim.core import (PhysicalSystem, legal_attachments, validate_transition, validate_trace,
                      semantic_hash, policy_hash, validate_assembly)
from sim.core.adapters import from_mw17, from_tileviz
from sim.core.physical import AXES, OPPOSITE
from sim.reference import enumerate_assemblies, validate_closure


def two_sites():
    return PhysicalSystem(2,{'a':1,'b':1},{'S':['b','a',None,None],
             'A':[None,None,None,'a'],'B':[None,None,'b',None]}, {(0,0):'S'})


class ReviewPhysical(unittest.TestCase):
    def test_C01_mismatch_does_not_veto(self):
        # LocalAttachment.lean:25,34,41.
        rows={'L':['c','a',None,None],'UL':[None,'d','c',None],
              'U':[None,None,'b','d'],'T':[None,None,None,'a']}
        seed={(-1,0):'L',(-1,1):'UL',(0,1):'U'}
        s=PhysicalSystem(2,{g:1 for g in 'abcd'},rows,seed)
        after=dict(seed);after[0,0]='T'
        self.assertEqual(validate_transition(s,seed,((0,0),'T'),after)['strength'],1)

    def test_C02_distinct_receivers(self):
        s=PhysicalSystem(2,{'g':1,'inert':1},{'S':[None,'g',None,None],
             'A':[None,None,None,'g'],'B':['inert',None,None,'g']},{(0,0):'S'})
        self.assertEqual({r['type'] for r in legal_attachments(s,s.seed)},{'A','B'})

    def test_C03_cooperative_corner_and_global_cut(self):
        # System.lean:26; LocalAttachment.lean:34,41, not single-parent shorthand.
        rows={'L':['s','a',None,None],'UL':[None,'s','s',None],
              'U':[None,None,'b','s'],'T':['b',None,None,'a']}
        seed={(-1,0):'L',(-1,1):'UL',(0,1):'U'}
        s=PhysicalSystem(2,{'a':1,'b':1,'s':2},rows,seed,temperature=2)
        self.assertEqual(s.seed_validation['binding_min_cut'],2)
        after=dict(seed);after[0,0]='T'
        result=validate_transition(s,seed,((0,0),'T'),after)
        self.assertEqual(result['strength'],2);self.assertEqual(len(result['supports']),2)
        # Positive connected seed alone is not stable at tau2.
        with self.assertRaises(ValueError):PhysicalSystem(2,{'a':1},{'L':[None,'a',None,None],
                           'R':[None,None,None,'a']},{(0,0):'L',(1,0):'R'},temperature=2)

    def test_C04_strength_identity_and_explicit_pair_adapter(self):
        class Tile:
            def __init__(self,name,faces):self.name,self.faces=name,faces
            def glue(self,d):return SimpleNamespace(label=self.faces.get(d,('',0))[0],strength=self.faces.get(d,('',0))[1])
        S=Tile('S',{'E':('x',1)});A=Tile('A',{'W':('x',2)});B=Tile('B',{'W':('x',1)})
        s=from_tileviz(SimpleNamespace(dim=2,temperature=1,tiles=[S,A,B],seed={(0,0,7):S}))
        self.assertEqual({r['type'] for r in legal_attachments(s,s.seed)},{'B'})
        self.assertEqual(s.provenance['2d_plane_z'],7)
        with self.assertRaises(ValueError):from_tileviz(SimpleNamespace(dim=2,temperature=1,tiles=[S,A],seed={(0,0,7):S,(1,0,8):A}))

    def test_C05_physical_aliases_and_legacy_symbolic_mode(self):
        rows={'S':[None,'g',None,None],'A':[None,None,None,'g'],'Alias':[None,None,None,'g']}
        s=PhysicalSystem(2,{'g':1},rows,{(0,0):'S'})
        self.assertEqual(s.aliases['Alias'],'A')
        self.assertEqual(len(list(legal_attachments(s,s.seed))),1)
        self.assertEqual(validate_trace(s,[((1,0),'A'),((1,0),'Alias')],allow_agree=True)['actions'],['GROW','AGREE'])
        legacy=from_mw17(rows,{(0,0):'S'})
        self.assertEqual(len(list(legal_attachments(legacy,legacy.seed))),1)
        from sim.core import positive_successors
        self.assertEqual(len(list(positive_successors(legacy,((0,0),'S')))),1)
        self.assertEqual(enumerate_assemblies(legacy,seconds=.1)['summary']['states'],2)

    def test_C06_no_implicit_rotation(self):
        s=PhysicalSystem(2,{'g':1},{'S':[None,'g',None,None],'T':['g',None,None,None]},{(0,0):'S'})
        self.assertEqual(list(legal_attachments(s,s.seed)),[])

    def test_C07_each_three_dimensional_direction(self):
        for d in range(6):
            left=[None]*6;right=[None]*6;left[d]='g';right[OPPOSITE[3][d]]='g'
            s=PhysicalSystem(3,{'g':1},{'S':left,'T':right},{(0,0,7):'S'})
            p=tuple(a+b for a,b in zip((0,0,7),AXES[3][d]))
            self.assertEqual({r['position'] for r in legal_attachments(s,s.seed)},{p})

    def test_C08_bad_predecessor_not_just_bad_seed(self):
        s=two_sites();bad=dict(s.seed);bad[10,10]='A'
        after=dict(bad);after[1,0]='A'
        with self.assertRaises(ValueError):validate_transition(s,bad,((1,0),'A'),after)
        with self.assertRaises(ValueError):validate_assembly(s,{(0,0):'S',(1.5,0):'A'})
        with self.assertRaises(ValueError):PhysicalSystem(2,{'g':1},{'S':[None]*4},{(0,0):'missing'})
        result=validate_assembly(s,s.seed)
        self.assertIn('NOT_CHECKED',result['producibility_from_seed'])

    def test_C09_both_orders_deduplicate(self):
        s=two_sites();raw=enumerate_assemblies(s,seconds=.2)
        self.assertEqual((len(raw['states']),len(raw['edges'])),(4,4))
        self.assertEqual(raw['summary']['terminal_states'],1)
        self.assertEqual(validate_closure(s,raw,seconds=.2)['status'],'MATCH')

    def test_C10_each_cap_is_unknown(self):
        for cap in [{'states_cap':1},{'edges_cap':1},{'depth_cap':0}]:
            self.assertEqual(enumerate_assemblies(two_sites(),seconds=.2,**cap)['summary']['closure_status'],'UNKNOWN')

    def test_C11_escape_does_not_complete_capped_closure(self):
        s=PhysicalSystem(2,{'g':1},{'S':[None,'g',None,None],'R':[None,'g',None,'g']},{(0,0):'S'})
        raw=enumerate_assemblies(s,states_cap=4,seconds=.2,zone=lambda p:p[0]<2)
        check=validate_closure(s,raw,seconds=.2,zone=lambda p:p[0]<2)
        self.assertEqual(raw['summary']['closure_status'],'UNKNOWN');self.assertTrue(check['outside_witness_checked'])

    def test_C12_semantic_vs_policy_hash(self):
        a=two_sites();b=PhysicalSystem(2,{'b':1,'a':1},dict(reversed(list({n:[None if g is None else g.label for g in t.faces] for n,t in a.types.items()}.items()))),a.seed)
        self.assertEqual(semantic_hash(a),semantic_hash(b))
        self.assertNotEqual(policy_hash(a,{'queue':['N','E']}),policy_hash(a,{'queue':['E','N']}))

class GlobalCutOracle(unittest.TestCase):
    def test_weighted_seed_min_cut_against_all_cuts(self):
        import itertools
        positions=[(0,0),(1,0),(1,1),(0,1),(2,1)]
        for n in (3,4,5):
            points=positions[:n]
            pairs=[(i,j) for i in range(n) for j in range(i+1,n)
                   if sum(abs(a-b) for a,b in zip(points[i],points[j]))==1]
            for weights in itertools.product((0,1,2),repeat=len(pairs)):
                rows={f'T{i}':[None]*4 for i in range(n)};glues={}
                for k,((i,j),w) in enumerate(zip(pairs,weights)):
                    label=f'e{k}';glues[label]=w
                    direction=AXES[2].index(tuple(b-a for a,b in zip(points[i],points[j])))
                    rows[f'T{i}'][direction]=label;rows[f'T{j}'][OPPOSITE[2][direction]]=label
                system=PhysicalSystem(2,glues,rows,{p:f'T{i}' for i,p in enumerate(points)},temperature=2,require_stable_seed=False)
                cut=min(sum(w for (i,j),w in zip(pairs,weights) if bool(mask>>i&1)!=bool(mask>>j&1))
                        for mask in range(1,(1<<n)-1))
                self.assertEqual(system.seed_validation['binding_min_cut'],cut)
                self.assertEqual(system.seed_validation['seed_stable'],cut>=2)

    def test_alias_word_has_explicit_same_physical_meaning(self):
        from sim.core import validate_word
        s=PhysicalSystem(2,{'g':1},{'S':[None,'g',None,None],
            'AliasSeed':[None,'g',None,None],'T':[None,None,None,'g'],
            'AliasT':[None,None,None,'g']},{(0,0):'S'})
        self.assertEqual(validate_word(s,((0,0),'AliasSeed'),[((1,0),'AliasT')])['status'],'MATCH')

class ClosureTamper(unittest.TestCase):
    def test_missing_escape_witness_cannot_certify_confinement(self):
        import copy
        s=PhysicalSystem(2,{'g':1},{'S':[None,'g',None,None],
             'T':[None,None,None,'g']},{(0,0):'S'})
        zone=lambda p:p[0]==0
        raw=enumerate_assemblies(s,seconds=.2,zone=zone)
        self.assertEqual(raw['summary']['closure_status'],'COMPLETE')
        self.assertTrue(validate_closure(s,raw,zone=zone)['outside_witness_checked'])
        tampered=copy.deepcopy(raw);tampered['summary']['first_outside']=None
        self.assertEqual(validate_closure(s,tampered,zone=zone)['status'],'MISMATCH')

    def test_all_direction_contributions_include_zeros(self):
        from sim.core import contributions
        s=PhysicalSystem(2,{'g':1,'other':1},{'S':[None,'g',None,None],
             'T':[None,None,None,'g'],'Mismatch':[None,None,'other',None]}, {(0,0):'S'})
        rows=contributions(s,{(0,0):'S',(1,1):'Mismatch'},(1,0),'T')
        self.assertEqual(len(rows),4);self.assertEqual([r['strength'] for r in rows],[0,0,0,1])
        self.assertEqual(sum(r['occupied'] for r in rows),2)
