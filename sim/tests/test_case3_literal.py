"""102D integration: one entry point, no promotion of relaxed diagnostics."""
import copy
import json
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import engine, harness
from sim.mw17.case3_literal import run, PREMISES
from sim.mw17.sim_audit_known_answers import small_system, wall_system
from sim.mw17.zone_admission import FlippedLZone


class LiteralCase3Entry(unittest.TestCase):
    def test_all_three_hand_controls_remain_unadmitted(self):
        for S in (small_system(), small_system(True), wall_system()):
            with self.subTest(S=S.name):
                result = run(S)
                self.assertEqual(set(result['premises']), set(PREMISES))
                self.assertEqual(result['class_count'], 0)
                self.assertFalse(result['all_literal_premises_hold'])
                self.assertEqual(result['admitted_case3_events'], [])
                self.assertTrue(result['H']['complete'])
                self.assertEqual(result['history']['policy'], 'SOURCE_EVERY_E')
                for premise in result['premises'].values():
                    self.assertIn(premise['status'], ('HOLDS','RELAXED','FAILS','UNKNOWN'))
                    if premise['status'] == 'RELAXED':
                        self.assertTrue(premise['weaker_class'])

    def test_first_missing_E_halts_before_later_calls(self):
        r = run(wall_system())
        self.assertEqual(len(r['H']['members']), 7)
        self.assertEqual(len(r['pairs_per_native']), 7)
        self.assertEqual(len(r['E_per_native']), 7)
        self.assertEqual(r['history']['halted_at'], 0)
        self.assertEqual([x['action'] for x in r['history']['stages']], ['UNAVAILABLE'])
        self.assertEqual(len(r['history']['final_alpha']), len(wall_system().seed))

    def test_call_exception_preserves_all_per_native_diagnostics(self):
        with patch.object(engine, 'lemma_510', side_effect=AssertionError('unhandled branch')):
            r = run(wall_system())
        self.assertEqual(len(r['E_per_native']), 7)
        self.assertEqual(r['E_per_native'][-1]['certificate']['leaf'], 'UNKNOWN')
        self.assertEqual(r['history']['halted_at'], 0)
        self.assertEqual(r['premises']['E-construction']['status'], 'UNKNOWN')

    def test_frozen_input_is_unchanged(self):
        d = harness.to_json(small_system(), None)
        original = copy.deepcopy(d)
        run(d)
        self.assertEqual(d, original)

    def test_census_cap_is_unknown_not_empty_complete(self):
        d = harness.to_json(wall_system(), None)
        d['literal_limits'] = {'census_nodes': 1}
        r = run(d)
        self.assertEqual(r['premises']['complete-H']['status'], 'UNKNOWN')
        self.assertFalse(r['H']['complete'])
        self.assertEqual(r['status'], 'UNAVAILABLE_INCOMPLETE_H')

    def test_paper_frame_and_physical_K(self):
        d = {'types': {'S':[None]*4,'alias':[None]*4}, 'seed': {'0,0':'alias'},
             'rank': {'S':0,'alias':1}, 'm':1, 'h':10, 'ell2':13,
             'zone': {'kind':'flippedL','m':1,'N':10}}
        r = run(d)
        self.assertEqual(r['physical_identity']['K'], 1)
        self.assertEqual(r['premises']['ell']['status'], 'HOLDS')
        self.assertEqual(r['premises']['arm']['status'], 'HOLDS')
        self.assertEqual(r['premises']['zone']['status'], 'HOLDS')
        self.assertEqual(r['premises']['seed']['status'], 'HOLDS')
        self.assertEqual(r['premises']['simulation']['status'], 'FAILS')
        self.assertEqual(r['premises']['complete-H']['status'], 'RELAXED')
        self.assertFalse(r['all_literal_premises_hold'])

    def test_harness_system_preserves_known_zone_description(self):
        d = {'types': {'S':[None]*4}, 'seed': {'0,0':'S'},
             'm':1, 'h':10, 'ell2':13,
             'zone': {'kind':'flippedL','m':1,'N':10}}
        self.assertEqual(run(harness.from_json(d))['premises'], run(d)['premises'])

    def test_changed_ell_is_explicit_relaxation(self):
        r = run(small_system())
        self.assertEqual(r['premises']['ell']['status'], 'RELAXED')
        self.assertNotEqual(r['premises']['ell']['actual_ell2'], r['premises']['ell']['required_ell2'])

    def test_after_height_escape_is_not_confined(self):
        r = run(small_system(True))
        self.assertEqual(r['premises']['zone']['status'], 'FAILS')
        self.assertEqual(r['zone_admission']['status'], 'NO')

    def test_invalid_limits_fail_closed(self):
        for limit in (True, float('inf'), -1, 1.5):
            d = harness.to_json(small_system(), None)
            d['literal_limits'] = {'census_nodes':limit}
            self.assertEqual(run(d)['status'], 'UNAVAILABLE')

    def test_unknown_simulation_is_not_invented_failure(self):
        r = run(small_system())
        self.assertEqual(r['premises']['simulation']['status'], 'UNKNOWN')

    def test_invalid_region_is_unavailable_not_uncaught_arithmetic(self):
        d = {'types': {'S':[None]*4}, 'seed': {'0,0':'S'},
             'm':1, 'h':10, 'ell2':13,
             'zone': {'kind':'flippedL','m':0,'N':10}}
        self.assertEqual(run(d)['status'], 'UNAVAILABLE')

    def test_serializable_result(self):
        json.dumps(run(wall_system()))


if __name__ == '__main__':
    unittest.main()
