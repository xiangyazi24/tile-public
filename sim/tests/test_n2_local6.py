"""Regressions for the exact local §6 witness, without a native census claim."""
import copy
import unittest
from unittest.mock import patch

from _support import ROOT
from sim.core import replay_literal, validate_word
from sim.mw17 import engine, harness, n2_local6 as M


class N2LocalSix(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.description = M.construct()
        cls.S, cls.H, cls.K = M.build(cls.description)
        cls.report = M.measure(cls.description)
        cls.construction = engine.lemma_510(
            cls.S, [cls.H], cls.H, cls.report['pair'], cls.report['class_edge'])
        cls.E = cls.construction['E']

    def test_exact_geometry_and_physical_calibration(self):
        self.assertEqual(len(M.polyline(M.MOTIF_CORNERS)), 73)
        self.assertEqual(self.description['generator']['motif_vertices'], 73)
        self.assertEqual(harness.final_type_count(self.description), 94)
        self.assertEqual(self.report['calibration'], dict(
            U=94, named_types=94, D=1225, ell=1227.5, N=940, m=4, h=40))
        self.assertEqual(self.report['lengths'], dict(H=3862, K=1247, E_H=1301))
        self.assertEqual(self.report['class_edge'], dict(
            index=1229, y=-3, sign=1, col2=2455))

    def test_unique_minimum_receiver_matched_pair(self):
        expected = dict(i=1281, j=1296, delta=(12, -1), label='g')
        self.assertEqual(self.report['pair'], expected)
        self.assertTrue(self.report['receiver_matched'])
        self.assertIsNone(self.report['pair_fields']['first_failed'])
        minimum = self.report['minimum']
        self.assertTrue(minimum['unique'])
        self.assertTrue(minimum['complete_for_minimum'])
        self.assertEqual(minimum['pairs'], [dict(expected, key_col2=2485)])

    def test_pumped_closing_hits_the_old_prefix(self):
        p = self.report['pumping']
        self.assertEqual((p['Q_len'], len(self.E)), (1301, 1301))
        self.assertEqual(p['closing'], ((1245, -3), 'M8_-2'))
        self.assertTrue(p['closing_hits_old_prefix'])
        self.assertIn(p['closing'][0], [pos for pos, _ in self.H[:1297]])
        self.assertEqual((self.report['b'], self.report['mu']), (1299, 1300))

    def test_single_postfork_contact_matches_full_type(self):
        self.assertEqual(self.report['fork_index'], 1231)
        self.assertEqual(self.report['postfork_contacts'], [dict(
            H_index=1300, K_index=1246,
            tile=((1244, -3), 'M19_-3'), equal_full_type=True)])
        self.assertEqual(self.S.types[self.H[1300][1]], self.S.types[self.K[1246][1]])

    def test_words_are_legal_and_replay_retains_a_live_H_prefix(self):
        self.assertEqual(self.report['path_legality'], dict(H='MATCH', K='MATCH', E_H='MATCH'))
        self.assertTrue(all(self.report['containment'].values()))
        initial = replay_literal(self.S.physical_system, self.K)['assembly']
        replay = replay_literal(self.S.physical_system, self.E, initial=initial)
        self.assertEqual(replay['stop']['index'], 1299)
        self.assertEqual(replay['stop']['reason'], 'WRONG_OWNER')
        self.assertEqual(replay['retained_word'], self.E[:1299])
        self.assertIsNone(self.report['replay_on_K']['accepted_conflicts_H'])
        self.assertEqual(self.report['replay_on_K']['retained_length'], 1299)
        resumed = replay_literal(self.S.physical_system, self.H, initial=replay['assembly'])
        self.assertIsNone(resumed['stop'])
        self.assertEqual(resumed['retained_word'], self.H)

    def test_right_departure_audit_uses_full_inventory(self):
        # This check must not infer absence from the displayed singleton [H].
        with patch.object(engine.System, 'census', side_effect=AssertionError('no census')):
            audit = M.no_right_departures(self.S, self.E, 1296, self.construction['z'])
        self.assertTrue(audit['holds'])
        self.assertEqual([r['index'] for r in audit['rows']], list(range(1297, 1301)))
        for row in audit['rows']:
            self.assertEqual(row['positive_successors'], list(self.S.successors(self.E[row['index']])))
            self.assertEqual(row['strict_right_successors'], [])
        # Both T occurrences contribute receivers, including off-reference types.
        self.assertEqual(len(audit['rows'][0]['positive_successors']), 4)

    def test_new_inventory_receiver_exposes_strict_right_departure(self):
        d = copy.deepcopy(self.description)
        d['types']['M7_-2'][2] = 'new-right'
        d['types']['off-reference-receiver'] = ['new-right', None, None, None]
        S, _, _ = M.build(d)
        audit = M.no_right_departures(S, self.E, 1296, self.construction['z'])
        self.assertFalse(audit['holds'])
        self.assertEqual(audit['rows'][-1]['strict_right_successors'], [
            ((1244, -4), 'off-reference-receiver')])
        # An exposed sender alone is insufficient: a matching inventory receiver
        # is required for a positive successor.
        del d['types']['off-reference-receiver']
        S, _, _ = M.build(d)
        self.assertTrue(M.no_right_departures(
            S, self.E, 1296, self.construction['z'])['holds'])

    def test_local_checks_do_not_establish_full_system_premises(self):
        table = self.report['system_premises']
        self.assertEqual(set(table), {'zone', 'complete-H', 'pair', 'ell', 'arm',
                                     'E-construction', 'seed', 'order', 'simulation'})
        for name in ('zone', 'complete-H', 'E-construction', 'order'):
            with self.subTest(premise=name):
                self.assertEqual(table[name]['status'], 'FAILS')
        for name in ('pair', 'ell', 'arm', 'seed'):
            with self.subTest(premise=name):
                self.assertEqual(table[name]['status'], 'HOLDS')
        for name in ('E-construction', 'order'):
            self.assertEqual(table[name]['evidence']['evidence_kind'], 'UNAVAILABLE')
            self.assertIn('complete native H', table[name]['reason'])
        # DB61 simulation row: a failed consumed consequence is not a supplied representation.
        self.assertEqual(table['simulation']['status'], 'UNKNOWN')
        self.assertEqual(table['simulation']['consumed_consequence_status'], 'FAILS')
        self.assertTrue(self.report['no_right_departures']['holds'])

    def test_actual_A0_escape_is_legal_and_outside(self):
        escape = [((0, -1), 'lead1'), ((0, -2), 'lead2'), ((0, -3), 'lead3')]
        escape += [((x, -3), 'A0') for x in range(1, 3769)]
        parent = ((0, 0), self.S.seed[(0, 0)])
        self.assertEqual(validate_word(self.S.physical_system, parent, escape)['status'], 'MATCH')
        self.assertFalse(self.S.inbox((3768, -3)))
        self.assertTrue(self.S.inbox((3767, -3)))
        self.assertEqual(self.report['no_escape'], dict(
            holds=False, witness_legality='MATCH', exit=((3768, -3), 'A0'), outside=True))


if __name__ == '__main__':
    unittest.main()
