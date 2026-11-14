"""Index-frame and actual-birth checks; no REP calls or catalogs."""
import unittest
import hashlib
import json
from _support import ROOT, require_integration_inputs
from sim.mw17 import engine,hosts,harness,two_copy_31,choice_contact_zq as report
from sim.core import replay_literal


class ChoiceContacts(unittest.TestCase):
    def test_accepted_manifest_and_three_receipt_input_contracts(self):
        require_integration_inputs('sim/validation/check-zp/manifest.json',
            *('sim/validation/check-zp/' + name for name in ('91b-r1.json','T1-r1.json','T2.json')),
            reason='Historical run receipt identity check; run outputs are not distributed')
        data=(ROOT/'sim/validation/check-zp/manifest.json').read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(),report.ZP_MANIFEST_SHA)
        manifest=json.loads(data)
        for name in ('91b-r1.json','T1-r1.json','T2.json'):
            relative='sim/validation/check-zp/'+name;receipt=(ROOT/relative).read_bytes();expected=manifest['files'][relative]
            self.assertEqual(len(receipt),expected['bytes'])
            self.assertEqual(hashlib.sha256(receipt).hexdigest(),expected['sha256'])

    def system(self):
        return engine.System('contact-frames',{
            'Seed':['g0',None,None,None],'A':[None,'g1','g0',None],
            'B':[None,'g2',None,'g1'],'C':[None,None,None,'g2'],'Wrong':['other',None,None,None]},
            {(0,0):'Seed'},3,1,box=(-1,4,-1,3))

    def test_first_conflict_uses_P_order_not_E_order_and_copy_is_not_native_O(self):
        S=self.system();E=[((0,1),'A'),((1,1),'B'),((2,1),'C')]
        replay=replay_literal(S.physical_system,E)
        P=[((2,1),'Wrong'),((0,1),'Wrong')]
        c=report.first_P_conflict(S,P,E,replay,1,1)
        self.assertEqual(c['P_index'],0);self.assertEqual(c['position'],(2,1))
        self.assertEqual(c['P_index_vs_original_P_fork'],'BEFORE')
        self.assertEqual(c['E_memberships'],[{'E_index':2,'origin':'PUMPED_COPY','original_O_index':None}])
        self.assertEqual(c['actual_birth']['E_request_index'],2)
        self.assertEqual(c['actual_birth']['growth_ordinal'],2)

    def test_AGREE_membership_preserves_first_GROW_and_seed_has_no_E_birth(self):
        S=self.system();E=[((0,0),'Seed'),((0,1),'A'),((0,1),'A')]
        replay=replay_literal(S.physical_system,E)
        c=report.first_P_conflict(S,[((0,1),'Wrong')],E,replay,2,0)
        self.assertEqual([e['E_index'] for e in c['E_memberships']],[1,2])
        self.assertEqual(c['actual_birth']['E_request_index'],1)
        self.assertEqual(c['actual_birth']['growth_ordinal'],0)
        seed=report.first_P_conflict(S,[((0,0),'Wrong')],E,replay,2,0)
        self.assertTrue(seed['owner_is_seed']);self.assertIsNone(seed['actual_birth'])
        self.assertEqual(seed['E_memberships'][0]['E_index'],0)
        self.assertEqual(report.first_P_conflict(S,[((0,1),'A')],E,replay,2,0)['status'],'NONE')

    def test_cutoff_after_is_strict_and_indices_at_boundary_are_not_after(self):
        rows=[{'i':1,'j':9,'k':9,'leaf':'P4'},{'i':2,'j':10,'k':10,'leaf':'P4'}]
        r=report.cutoff_inventory(rows,10)
        self.assertFalse(r['exists_good_cutoff_strictly_after_original_fork'])
        self.assertEqual(len(r['good_cutoffs_at_fork']),1)
        self.assertEqual(report.relation(10,9),'AFTER')
        self.assertEqual(report.relation(10,10),'AT')
        self.assertEqual(report.relation(9,10),'BEFORE')
        rows.append({'i':3,'j':11,'k':11,'leaf':'P4'})
        self.assertTrue(report.cutoff_inventory(rows,10)['exists_good_cutoff_strictly_after_original_fork'])

    def test_original_fork_is_after_ell_not_the_preell_wholeword_detour(self):
        case=two_copy_31.build_fixture();S=harness.from_json(hosts._description(case))
        O,P=(hosts._word(case['displayed_first_h_words'][k]) for k in ('old','current'))
        self.assertNotEqual(O[2],P[2])
        f=report.original_fork(S,O,P)
        self.assertEqual(f['status'],'MATCH');self.assertEqual(f['kind'],'TYPE_PRIORITY')
        self.assertEqual((f['older_index'],f['current_index']),(560,562))
        self.assertTrue(f['selected_ell']['original_checks']['same_positioned_fulltype_endpoints'])


if __name__=='__main__':unittest.main()
