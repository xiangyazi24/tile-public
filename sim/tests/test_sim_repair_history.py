"""102D every-E schedules, fail-closed records, and literal Case-3 indices."""
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import engine, history, zone_population, actual_history
from sim.mw17 import case3_events as events
from sim.mw17 import ord2, zone_pair_audit, observe
from sim.mw17.sim_audit_known_answers import small_system
from sim.core import replay_literal


def local_words():
    # Deliberately LOCAL, not a theorem instance. The geometry is hand listed.
    S = engine.System('literal-local-contact',
                      {'A': ('g', 'g', 'g', 'g'), 'B': ('h', 'g', 'g', 'g')},
                      {(-1, 0): 'A'}, 10, 1, box=(-2, 5, -2, 12), m=1)
    F = [((0, 0), 'A'), ((1, 0), 'A'), ((1, 1), 'A'),
         ((2, 1), 'A'), ((3, 1), 'A')]
    H = [((0, 0), 'A'), ((1, 0), 'A'), ((2, 0), 'A'),
         ((3, 0), 'A'), ((3, 1), 'A'), ((3, 2), 'A')]
    E = [((0, 0), 'A'), ((1, 0), 'A'), ((2, 0), 'A'),
         ((2, 1), 'A'), ((3, 1), 'B')]
    alpha = replay_literal(S.physical_system, F)['assembly']
    return S, H, E, F, alpha


class LiteralHistoryRepairs(unittest.TestCase):
    def test_position_contact_is_before_wrong_type_stop(self):
        S, H, E, F, alpha = local_words()
        row = events.inspect_event(S, H, E, alpha, [{'stage': 0, 'F': F, 'native': F}], stage=1)
        # Merely retaining F does not establish the Section-6 induction.
        self.assertEqual(row['status'], 'NOT_CASE3')
        self.assertFalse(row['checks']['alpha_conflicts_with_every_prior_native'])
        self.assertEqual((row['p'], row['f'], row['q'], row['g']), (0, 0, 2, 2))
        self.assertEqual((row['b'], row['first_wrong_type_conflict'], row['mu_H']), (3, 4, 4))
        self.assertEqual(row['actual_owner']['stage'], 0)

    def test_prior_native_blocking_induction_checked_locally(self):
        S, H, E, F, alpha = local_words()
        native = F[:-1] + [(F[-1][0], 'B')]
        # B has west g, so this is a physically legal alternative native word.
        self.assertIsNone(replay_literal(S.physical_system, native)['stop'])
        row = events.inspect_event(S, H, E, alpha,
                                   [{'stage': 0, 'F': F, 'native': native}], stage=1)
        self.assertTrue(row['checks']['alpha_conflicts_with_every_prior_native'])
        self.assertEqual(row['status'], 'LITERAL_CASE3_ANTECEDENT')
        self.assertEqual((row['b'], row['mu_H']), (3, 4))
        # Still a reduced local antecedent, not complete-H/enclosure/theorem evidence.

    def test_missing_nonowner_prior_native_leaves_induction_unknown(self):
        S, H, E, F, alpha = local_words()
        native = F[:-1] + [(F[-1][0], 'B')]
        row = events.inspect_event(S, H, E, alpha,
            [{'stage': 0, 'F': []}, {'stage': 1, 'F': F, 'native': native}], stage=2)
        self.assertIsNone(row['checks']['alpha_conflicts_with_every_prior_native'])
        self.assertEqual(row['status'], 'UNKNOWN')
        self.assertEqual(row['b'], 3)

    def test_blocked_native_cannot_be_called_case3(self):
        S, H, E, F, alpha = local_words()
        H[4] = (H[4][0], 'B')
        row = events.inspect_event(S, H, E, alpha, [{'stage': 0, 'F': F, 'native': F}])
        self.assertFalse(row['checks']['H_compatible_with_alpha_before'])
        self.assertEqual(row['status'], 'NOT_CASE3')

    def test_missing_order_data_is_unknown(self):
        S, H, E, F, alpha = local_words()
        row = events.inspect_event(S, H, E, alpha, [{'stage': 0, 'F': F}], stage=1)
        self.assertEqual(row['status'], 'UNKNOWN')

    def test_future_owner_is_not_case3(self):
        S, H, E, F, alpha = local_words()
        row = events.inspect_event(S, H, E, alpha, [{'stage': 2, 'F': F, 'native': F}], stage=1)
        self.assertEqual(row['status'], 'NOT_CASE3')
        self.assertFalse(row['checks']['owner_stage_strictly_earlier'])

    def test_nonprinted_order_is_not_certified(self):
        S, H, E, F, alpha = local_words()
        with engine.clause_b_reversed():
            row = events.inspect_event(S, H, E, alpha, [{'stage': 0, 'F': F, 'native': F}], stage=1)
        self.assertEqual(row['status'], 'UNKNOWN')

    def test_owner_native_must_precede_current_H(self):
        S, H, E, F, alpha = local_words()
        # Same native is not a strict predecessor, even if F is physically retained.
        row = events.inspect_event(S, H, E, alpha, [{'stage': 0, 'F': F, 'native': H}], stage=1)
        self.assertEqual(row['status'], 'UNKNOWN')

    def test_unknown_owner_is_not_a_case3_event(self):
        S, H, E, F, alpha = local_words()
        row = events.inspect_event(S, H, E, alpha, [])
        self.assertEqual(row['status'], 'UNKNOWN')
        self.assertIsNone(row['actual_owner'])

    def test_seed_owner_not_reassigned_to_retained_path(self):
        S, H, E, F, alpha = local_words()
        row = events.inspect_event(S, H, [((-1, 0), 'B')], alpha,
                                   [{'stage': 0, 'F': [((-1, 0), 'A')]}])
        self.assertEqual(row['status'], 'NOT_CASE3')
        self.assertFalse(row['checks']['stop_not_seed_owned'])

    def test_no_endpoint_fork_is_invented(self):
        S, H, E, F, alpha = local_words()
        self.assertIsNone(events.first_aligned_divergence(S, F, F[:3], 0, 0))

    def test_physical_alias_agreement(self):
        S = engine.System('aliases', {'A': ('g', 'g', 'g', 'g'),
                                     'Alias': ('g', 'g', 'g', 'g')},
                          {(0, 0): 'A'}, 10, 1, box=(-1, 2, -1, 2))
        self.assertTrue(events.same_type(S, 'A', 'Alias'))
        self.assertTrue(events.compatible(S, {(1, 0): 'A'}, [((1, 0), 'Alias')]))

    def test_history_default_stops_at_missing_record(self):
        S = small_system()
        ctx = history.prepare(S)
        row = history.run_assignment(ctx, [None], internal_computation=True)
        self.assertEqual(row['schedule'], 'SOURCE_EVERY_E')
        self.assertEqual(row['status'], 'UNAVAILABLE')
        self.assertEqual(row['history'], [{'stage': 0, 'reason': 'missing enclosing record',
                                          'leaf': None, 'no_record': True, 'action': 'UNAVAILABLE'}])
        self.assertNotIn('no path compatible with alpha', row['outcome'])

    def test_history_global_confinement_uses_post_h_continuations(self):
        ctx = history.prepare(small_system(True))
        self.assertTrue(ctx['rep0']['census']['first_h_no_exit_observed'])
        self.assertFalse(ctx['rep0']['census']['globally_confined'])
        self.assertEqual(ctx['rep0']['zone_admission']['status'], 'NO')

    def test_printed_scan_replays_blocked_native_unless_explicit_skip(self):
        S, H, E, F, alpha = local_words()
        cert = dict(leaf='P4', E=F, **{k: True for k in zone_population.ord2.GOOD_FIELDS})
        raw = {'H': {'complete': True}, 'actual_order': [{'word': H}, {'word': E}],
               'histories': [{'assignment': [0, 0]}],
               'raw_calls': [{'item_pos': n, 'pair_index': 0, 'permitted': True,
                              'status': 'COMPLETE', 'certificate': cert} for n in range(2)]}
        with patch.object(zone_population.harness, 'from_json', return_value=S):
            printed = zone_population.printed_scan({}, raw)
            skipped = zone_population.printed_scan({}, raw, nonprinted_skip=True)
        self.assertEqual(printed['policy'], 'SOURCE_EVERY_E')
        self.assertEqual([s['action'] for s in printed['stages']], ['REPLAY', 'REPLAY'])
        self.assertEqual([s['action'] for s in skipped['stages']], ['REPLAY', 'NONPRINTED_SKIP'])

    def test_printed_scan_missing_call_halts_before_later_record(self):
        S, H, E, F, alpha = local_words()
        raw = {'H': {'complete': True}, 'actual_order': [{'word': H}, {'word': H}],
               'histories': [{'assignment': [0, 0]}], 'raw_calls': []}
        with patch.object(zone_population.harness, 'from_json', return_value=S):
            row = zone_population.printed_scan({}, raw)
        self.assertEqual(row['status'], 'UNAVAILABLE')
        self.assertEqual(row['first_unavailable_item'], 0)
        self.assertEqual(row['stages'], [])

    def test_legacy_history_search_is_explicitly_nonprinted(self):
        row = ord2.enumerate_histories({'S': small_system(), 'items': []}, internal_computation=True)
        self.assertEqual(row['policy'], 'NONPRINTED_LEGACY_SEARCH')

    def test_zone_pair_legacy_schedule_and_indices_are_labelled(self):
        schedule, _, _ = zone_pair_audit._printed_scan(small_system(), [], {})
        self.assertEqual(schedule['policy'], 'NONPRINTED_LEGACY_SEARCH')
        with patch.object(zone_pair_audit, '_measure'), patch.object(zone_pair_audit, 'apply_admission'):
            row = zone_pair_audit.measure_description({})
        self.assertIn('LEGACY_STATIC_DIAGNOSTICS', row['scope']['indices'])

    def test_shared_type_helpers_resolve_aliases_and_reject_unknown_names(self):
        S = engine.System('alias-helpers', {'A': ('g',)*4, 'Alias': ('g',)*4},
                          {(0, 0): 'A'}, 10, 1, box=(-1, 2, -1, 2))
        for equal in (history._type_equal, observe._type_equal):
            self.assertTrue(equal(S, 'A', 'Alias'))
            self.assertFalse(equal(S, 'missing', 'missing'))
            self.assertFalse(equal(S, [], 'A'))

    def test_bounded_retry_accepts_new_cap_and_legacy_serialized_cap(self):
        S, H, E, F, alpha = local_words()
        for cap in ({'leaf': 'UNKNOWN', 'cap': 'box_periods'},
                    {'leaf': 'ESCAPE', 'reason': 'P1: pump exceeds declared period bound'}):
            final = {'leaf': 'P4'}
            with patch.object(engine, 'lemma_510', side_effect=[cap, final]) as call:
                cert, bound = history.lemma_510_bounded(S, [H], H, {}, bounds=(1, 2))
            self.assertEqual((cert, bound, call.call_count), (final, 2, 2))

    def test_fixed_catalog_record_action_is_fail_closed(self):
        S, H, E, F, alpha = local_words()
        self.assertEqual(actual_history.fixed_record_action(S, H, alpha, None), 'UNAVAILABLE_NO_REP')
        self.assertEqual(actual_history.fixed_record_action(S, H, alpha, {'leaf': 'UNKNOWN'}),
                         'UNAVAILABLE_FIXED_CALL_CAP')


if __name__ == '__main__':
    unittest.main()
