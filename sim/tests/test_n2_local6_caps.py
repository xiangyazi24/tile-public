"""Finite-chain cap regressions distinguish local geometry from all premises."""
import unittest
from _support import ROOT
from sim.mw17 import n2_local6_caps as C, harness


class Local6Caps(unittest.TestCase):
    def test_all_chains_admit_but_shortcut_lacks_pair(self):
        row=C.measure('all-chains')
        self.assertEqual(row['admission']['status'],'YES')
        self.assertEqual(row['admission']['closure']['states'],382)
        local=row['local']
        self.assertEqual(local['path_legality'],dict(H='MATCH',K='MATCH',E_H='MATCH'))
        self.assertEqual((local['b'],local['mu']),(76,77))
        self.assertEqual(local['E_leaf'],'P4')
        self.assertTrue(local['receiver_matched'])
        self.assertEqual(len(local['postfork_contacts']),1)
        self.assertTrue(local['postfork_contacts'][0]['equal_full_type'])
        self.assertTrue(local['no_right_departures']['holds'])
        self.assertEqual(local['U'],153)
        self.assertEqual(local['ell2'],9)
        self.assertEqual(local['required_actual_ell2'],3989)
        self.assertEqual(row['prepared']['domain_sizes'],[1,0])
        short=row['native_diagnostics'][1]
        self.assertEqual(short['repeated_T_positions'],[])
        self.assertEqual(len(short['word']),84)
        for mode in ('skip','noskip'):
            result=row['exhaust'][mode]
            self.assertEqual(result['status'],'INCOMPLETE')
            self.assertIsNone(result['target_exists'])
        self.assertEqual(row['premises']['zone']['status'],'HOLDS')
        self.assertEqual(row['certificate_validation']['status'],'HOLDS')
        self.assertEqual(row['premises']['complete-H']['status'],'HOLDS')
        self.assertEqual(row['premises']['pair']['status'],'FAILS')

    def test_budget_never_certifies_containment(self):
        row=C.measure('all-chains',path_states_cap=2)
        self.assertEqual(row['admission']['status'],'UNKNOWN')
        self.assertIsNone(row['admission']['certificate'])
        self.assertNotIn('exhaust',row)

    def test_only_stem_cap_leaves_a_stray_turn_ray(self):
        row=C.measure('stem-chain')
        self.assertEqual(row['admission']['status'],'NO')
        self.assertEqual(row['admission']['first_exit']['placement'],((22,8),'V'))
        self.assertEqual(row['admission']['first_exit']['trace_validation'],'MATCH')

    def test_split_T_control_breaks_receiver_and_inequality(self):
        row=C.measure('all-chains-split-T')
        self.assertEqual(row['admission']['status'],'YES')
        self.assertFalse(row['local']['receiver_matched'])
        self.assertGreater(row['local']['b'],row['local']['mu'])

    def test_medium_geometry_distinguishes_finite_closure_from_escape(self):
        contained=C.measure('medium12-all-chains')
        self.assertEqual(contained['admission']['status'],'YES')
        self.assertEqual(contained['admission']['closure']['states'],433)
        self.assertEqual(contained['prepared']['domain_sizes'],[1,0])
        self.assertEqual(set(contained['exhaust']),{'skip','noskip'})
        escaping=C.measure('medium24-all-chains')
        self.assertEqual(escaping['admission']['status'],'NO')
        self.assertEqual(escaping['admission']['first_exit']['placement'],((-5,1),'M7_-2'))
        self.assertEqual(escaping['admission']['first_exit']['trace_validation'],'MATCH')

    def test_uncapped_arm_does_not_claim_containment(self):
        row=C.measure('stem-tail-chain',path_states_cap=500)
        self.assertEqual(row['admission']['status'],'UNKNOWN')
        self.assertIsNone(row['admission']['certificate'])
        self.assertNotIn('exhaust',row)
        ray=row['infinite_arm_witness']
        self.assertEqual(ray['extended_prefix_validation'],'MATCH')
        self.assertEqual(ray['endpoint'],((36,40),'V'))
        self.assertEqual(ray['next'],((36,41),'V'))
        self.assertFalse(ray['finite_simple_path_certificate_possible'])
        self.assertEqual(row['budgets']['path_states_cap'],500)

    def test_arm_witness_requires_repeat_bond(self):
        d=C.construct('stem-tail-chain')
        self.assertIsNotNone(C.infinite_vertical_arm(d))
        d['types']['V'][0]=None
        self.assertIsNone(C.infinite_vertical_arm(d))
        self.assertIsNone(C.infinite_vertical_arm(C.construct('all-chains')))

    def test_constraint_report_uses_changed_full_inventory(self):
        row=C.measure('all-chains')
        self.assertEqual(row['constraints']['literal_N'],
                         dict(actual=9,required=1530,holds=False))
        self.assertEqual(row['constraints']['literal_ell'],
                         dict(actual_ell2=9,required_ell2=3989,holds=False))
        self.assertTrue(row['constraints']['displayed_strict_interception'])
        self.assertIsNone(row['infinite_arm_witness'])

    def test_pair_repetition_reintroduces_escape(self):
        for design in ('all-chains-carrier-pair','all-chains-tail-pair'):
            row=C.measure(design)
            self.assertEqual(row['admission']['status'],'NO')
            self.assertEqual(row['admission']['first_exit']['trace_validation'],'MATCH')
            self.assertTrue(row['local']['receiver_matched'])
            self.assertEqual(row['local']['path_legality']['H'],'MATCH')


if __name__=='__main__': unittest.main()
