"""Literal premise checks reject missing/forged evidence and omitted natives."""
import copy
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.core import PhysicalSystem
from sim.mw17 import engine
from sim.mw17.premises import (check_zone, check_complete_h, check_pairs,
    check_ell, check_arm, check_seed, check_simulation, evaluate_system)
from sim.mw17.zone_admission import (FlippedLZone,
    check_simple_path_zone_admission, check_relaxed_zone_admission)


class Premises(unittest.TestCase):
    def chain(self):
        positions = [(x, 0) for x in range(9)] + [(8,y) for y in range(1,11)]
        types = {}
        headings = {'N':0,'E':1,'S':2,'W':3}
        for i,p in enumerate(positions):
            row = [None]*4
            if i:
                row[headings[engine.heading(p, positions[i-1])]] = 'g'+str(i-1)
            if i+1<len(positions):
                row[headings[engine.heading(p, positions[i+1])]] = 'g'+str(i)
            types['T'+str(i)] = row
        system = PhysicalSystem(2, {'g'+str(i):1 for i in range(len(positions)-1)}, types, {(0,0):'T0'})
        zone = FlippedLZone(1,8)
        H = {'complete':True,'members':[{'seed_parent':(0,0), 'path':[(p,'T'+str(i)) for i,p in enumerate(positions) if i]}]}
        admission = check_simple_path_zone_admission(system,zone,path_states_cap=1000,seconds=1)
        self.assertEqual(admission['status'],'YES')
        return system,zone,H,admission

    def pair_fixture(self, minus=False):
        positions = ([(x,0) for x in range(9,-1,-1)] + [(0,y) for y in range(1,11)] if minus else
                     [(x,0) for x in range(1,9)] + [(8,y) for y in range(1,11)])
        parent = (10,0) if minus else (0,0)
        s = PhysicalSystem(2, {'a':1}, {'T':['a']*4}, {parent:'T'})
        path = [(p,'T') for p in positions]
        H = {'members':[{'seed_parent':parent,'path':path}]}
        ell2 = 17 if minus else 3
        items = [(0,path,engine.ell_glue(path,ell2))]
        calls = [{'item_pos':0,'pair':{'i':2 if minus else 1,'j':5 if minus else 4}}]
        return s,FlippedLZone(1,8),H,items,calls,ell2

    def test_zone_rechecks_certificate_not_flags(self):
        s,z,H,a = self.chain()
        self.assertEqual(check_zone(s,z,a,h=10)['status'],'HOLDS')
        self.assertEqual(check_zone(s,z,a,h=9)['status'],'FAILS')
        bad = copy.deepcopy(a)
        bad['certificate']['records'].pop()
        self.assertEqual(check_zone(s,z,bad,h=10)['status'],'FAILS')
        self.assertEqual(check_zone(s,z,{'status':'YES'},h=10)['status'],'FAILS')
        bad = copy.deepcopy(a); bad['system_hash']='wrong'
        self.assertEqual(check_zone(s,z,bad,h=10)['status'],'FAILS')

    def test_complete_h_exact_and_missing_and_invalid(self):
        s,z,H,a = self.chain()
        self.assertEqual(check_complete_h(s,z,H,a)['status'],'HOLDS')
        missing=check_complete_h(s,z,{'complete':True,'members':[]},a)
        self.assertEqual(missing['status'],'FAILS')
        self.assertIsNotNone(missing['missing_witness'])
        bad=copy.deepcopy(H);bad['members'][0]['path']=bad['members'][0]['path'][:-1]
        self.assertEqual(check_complete_h(s,z,bad,a)['status'],'FAILS')
        bad=copy.deepcopy(a);bad['certificate']=None
        self.assertEqual(check_complete_h(s,z,H,bad)['status'],'FAILS')

    def test_wrong_parent_and_nonmatching_replay_cannot_pass(self):
        s,z,H,a=self.chain()
        bad=copy.deepcopy(H);bad['members'][0]['seed_parent']=(100,100)
        self.assertEqual(check_complete_h(s,z,bad,a)['status'],'FAILS')
        with patch('sim.mw17.premises.validate_word',return_value={'status':'MISMATCH'}):
            self.assertEqual(check_complete_h(s,z,H,a)['status'],'FAILS')
            s,z,H,items,calls,ell2=self.pair_fixture()
            self.assertEqual(check_pairs(s,z,H,items,calls,ell2=ell2)['status'],'FAILS')

    def test_positive_graph_certificate_also_derives_exact_h(self):
        s,z,H,_=self.chain()
        a=check_relaxed_zone_admission(s,z,states_cap=100,seconds=1)
        self.assertEqual(a['status'],'YES')
        self.assertEqual(check_zone(s,z,a,h=10)['status'],'HOLDS')
        self.assertEqual(check_complete_h(s,z,H,a)['status'],'HOLDS')
        bad=copy.deepcopy(a);bad['certificate']['edges'].pop()
        self.assertEqual(check_zone(s,z,bad,h=10)['status'],'FAILS')

    def test_both_pair_signs_and_missing_native_calls(self):
        for minus in (False,True):
            s,z,H,items,calls,ell2=self.pair_fixture(minus)
            good=check_pairs(s,z,H,items,calls,ell2=ell2)
            self.assertEqual(good['status'],'HOLDS',good)
            self.assertEqual(good['pairs'][0]['sign'],-1 if minus else 1)
            self.assertEqual(check_pairs(s,z,H,items,[],ell2=ell2)['status'],'FAILS')
            self.assertEqual(check_pairs(s,z,H,[],calls,ell2=ell2)['status'],'FAILS')
            bad=copy.deepcopy(calls);bad[0]['pair']['j']=bad[0]['pair']['i']+1
            self.assertEqual(check_pairs(s,z,H,items,bad,ell2=ell2)['status'],'FAILS')

    def test_selected_delta_must_match_installed_geometry(self):
        s,z,H,items,calls,ell2=self.pair_fixture()
        calls[0]['pair']['delta']=(99,99)
        self.assertEqual(check_pairs(s,z,H,items,calls,ell2=ell2)['status'],'FAILS')
        calls[0]['pair']['delta']=(3,0)
        self.assertEqual(check_pairs(s,z,H,items,calls,ell2=ell2)['status'],'HOLDS')

    def test_ell_and_arm_relax_only_checked_consequences(self):
        s,z,H,items,calls,ell2=self.pair_fixture()
        p=check_pairs(s,z,H,items,calls,ell2=ell2)
        self.assertEqual(check_ell(s,z,13,p)['status'],'HOLDS')
        self.assertEqual(check_ell(s,z,ell2,p)['status'],'RELAXED')
        fail={'status':'FAILS'}
        self.assertEqual(check_ell(s,z,ell2,fail)['status'],'RELAXED')
        self.assertEqual(check_ell(s,z,ell2,fail)['pair_consequences_status'],'FAILS')
        self.assertEqual(check_ell(s,z,2,p)['status'],'FAILS')
        holds={'status':'HOLDS'}
        self.assertEqual(check_arm(s,z,holds,holds,p)['status'],'RELAXED')
        self.assertEqual(check_arm(s,z,fail,holds,p)['status'],'FAILS')
        self.assertEqual(check_arm(s,FlippedLZone(1,10),holds,holds,p)['status'],'HOLDS')

    def test_seed_and_simulation(self):
        s,z,_,_=self.chain()
        self.assertEqual(check_seed(s,z)['status'],'HOLDS')
        outside=PhysicalSystem(2,{}, {'T':[None]*4},{(1,0):'T'})
        self.assertEqual(check_seed(outside,z)['status'],'FAILS')
        unstable=PhysicalSystem(2,{}, {'T':[None]*4},{(0,0):'T',(1,0):'T'},require_stable_seed=False)
        self.assertEqual(check_seed(unstable,FlippedLZone(2,8))['status'],'FAILS')
        s,z,H,a=self.chain()
        finite=check_simulation({'status':'HOLDS'},s,z,a)
        self.assertEqual(finite['max_reachable_y'],10)
        self.assertEqual(finite['finite_support_size'],19)
        r=check_simulation({'status':'HOLDS'})
        self.assertEqual(r['status'],'UNKNOWN')
        self.assertIn('no-escape',r['induction_consumes'])

    def test_invalid_description_fails_all_nine(self):
        out=evaluate_system({}, {}, {}, [], [], {})
        self.assertEqual(len(out),9)
        self.assertTrue(all(r['status']=='FAILS' for r in out.values()))


if __name__=='__main__': unittest.main()
