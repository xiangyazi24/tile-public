"""Exact integer geometry/seed distinctions and accepted input bindings."""
import json
import unittest
from _support import ROOT
from sim.mw17 import p3_loop_zy as audit


class P3Loops(unittest.TestCase):
    def test_integer_inside_boundary_and_degenerate_are_distinct(self):
        poly=audit.polygon([(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)])
        self.assertTrue(poly['simple_closed_lattice_curve']);self.assertEqual(audit.point_location((1,1),poly),'INSIDE')
        self.assertEqual(audit.point_location((0,1),poly),'BOUNDARY');self.assertEqual(audit.point_location((3,1),poly),'OUTSIDE')
        self.assertFalse(audit.polygon([(0,0),(1,0)])['simple_closed_lattice_curve'])

    def test_seed_closing_request_never_invents_an_E_loop(self):
        E=[((0,0),'A'),((1,0),'B')]
        r=audit.closing_loop(E,((2,0),'A'),{(2,0):'S'},1)
        self.assertEqual(r['status'],'NO_E_ONLY_LOOP');self.assertIsNone(r['polygon'])
        square=[((0,0),'A'),((1,0),'B'),((1,1),'B'),((0,1),'B')]
        closed=audit.closing_loop(square,((0,0),'B'),{},2)
        self.assertEqual(closed['c'],0);self.assertEqual(closed['owner_tile'][1],'A')
        self.assertTrue(closed['closing_edge_geometric_only']);self.assertEqual(closed['owner_class'],'NATIVE_PREFIX')

    def test_all_six_input_hashes_and_twentyfive_attempts_are_bound(self):
        spec=json.loads((ROOT/'sim/fixtures/hosts/p3_loop_zy.json').read_text());count=0
        for pin in spec['inputs']:
            path=ROOT/pin['path']
            if not path.is_file() and not path.with_name(path.name+'.gz').is_file():
                self.skipTest('Historical six-run receipt identity integration is not distributed; integer geometry controls run separately')
        for pin in spec['inputs']:
            raw=audit.load_pin(ROOT,pin);count+=1 if pin['id']=='SHIFT' else len(raw['attempts'])
        self.assertEqual(len(spec['inputs']),6);self.assertEqual(count,spec['expected_rows']);self.assertEqual(count,25)

    def test_catalog_witness_does_not_certify_an_executed_policy_witness(self):
        model={'table_NESW':{'A':[None,'g',None,'g']}};F=[((0,0),'A'),((1,0),'A')];P=[((1,0),'A'),((2,0),'A')]
        C=F+P[1:];contact={'P_index':0,'F_indices':[1],'fulltype_agreement':True}
        row={'installed_H':{'words':{'C2':C},'derivations':{}},'closed_calls':{'O':{'calls':[
            {'certificate':{'i':0,'j':1,'leaf':'P8a','A_R':C}},
            {'certificate':{'i':2,'j':3,'leaf':'P4'}}]}}}
        r=audit.seam_evidence(model,row,F,P,contact)
        self.assertTrue(r['first_contact_is_catalog_old_call_witness_seam'])
        self.assertIsNone(r['first_contact_is_executed_policy_old_source_seam']);self.assertEqual(r['policy_binding_status'],'UNSUPPLIED_POLICY_BINDING')
        row['closed_policies']={'first_complete':{'stages':[{'word':'O','action':'REPLAY','pair':{'i':2,'j':3},'leaf':'P4'}]}}
        r=audit.seam_evidence(model,row,F,P,contact)
        self.assertEqual(r['policy_binding_status'],'MATCH');self.assertFalse(r['first_contact_is_executed_policy_old_source_seam'])

    def test_whole_loop_last_and_global_F_last_survive_missing_postfork_contact(self):
        model={'table_NESW':{'A':[None,'g',None,'g']}}
        F=[((0,0),'A'),((1,0),'A'),((2,0),'A'),((2,1),'A'),((1,1),'A')]
        P=[((2,0),'A'),((3,0),'A'),((3,-1),'A'),((2,-1),'A'),((1,-1),'A'),((1,0),'A')]
        r=audit.contact_inventory(model,P,F,2,1)
        self.assertEqual(r['last_loop_fulltyped']['P_index'],0);self.assertIsNone(r['postfork_last_loop_fulltyped'])
        self.assertEqual(r['global_last_F_fulltyped']['P_index'],5);self.assertEqual(r['global_last_F_fulltyped']['F_indices'],[1])

    def test_ray_join_and_later_edges_remain_in_full_splice(self):
        model={'table_NESW':{'A':[None,'g',None,'g']}};F=[((-1,0),'A'),((0,0),'A'),((1,0),'A'),((1,-1),'A')]
        contact={'P_index':0,'F_indices':[3],'fulltype_agreement':True}
        P=[((1,-1),'A'),((0,-1),'A'),((0,-2),'A')]
        S,r=audit.splice_ray_audit(model,F,P,contact,1)
        self.assertEqual(r['join_edge_crossings'][0]['P_edge_index'],0);self.assertIn(3,r['splice_ray_hit_indices']);self.assertFalse(r['splice_cutoff_visible'])
        P=[((1,-1),'A'),((2,-1),'A'),((2,-2),'A'),((1,-2),'A'),((0,-2),'A')]
        S,r=audit.splice_ray_audit(model,F,P,contact,1)
        self.assertEqual(r['crossings_after_a'][0]['P_edge_index'],3);self.assertEqual(r['crossings_after_a'][0]['splice_edge_index'],6)
        self.assertFalse(r['splice_cutoff_visible'])


if __name__=='__main__':unittest.main()
