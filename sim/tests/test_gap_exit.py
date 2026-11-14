"""Gap-exit hosts for the Case 3 residual R / 457 row C (459), LOCAL-ONLY measurements."""
import json
import unittest
from _support import ROOT
from sim.mw17 import c3_ledger, gap_exit, hosts
from sim.mw17.copied_period import fixture_text

HOSTS = ROOT / 'sim/fixtures/hosts/gap-exit'


def raw(v):
    return json.loads((HOSTS / ('459-%s.json' % v)).read_text())


class Fixture(unittest.TestCase):
    def test_fixtures_are_the_builder_output(self):
        for v in gap_exit.VARIANTS:
            self.assertEqual((HOSTS / ('459-%s.json' % v)).read_text(), fixture_text(gap_exit.gap_exit_host(v)), v)

    def test_all_calls_canonical(self):
        for v in gap_exit.VARIANTS:
            self.assertEqual(raw(v).get('designated_pairs', {}), {}, v)


class Fields(unittest.TestCase):
    """measure(): the residual-R premises and the row-C reading."""

    def test_residual_premises(self):
        for v in ('G1', 'G3', 'G4', 'G5'):
            m = gap_exit.measure(raw(v))
            self.assertFalse(m['fork']['SIDE_FP'], v)
            self.assertEqual(m['order'].index('W') < m['order'].index('O') < m['order'].index('P'), True, v)
            self.assertEqual(m['global_last_E_O_meeting']['row'], 'C', v)
            self.assertFalse(m['global_last_E_O_meeting']['installed'], v)
            self.assertTrue(m['frame']['seed_stable'] and m['frame']['seed_below_h'], v)
            self.assertTrue(m['frame']['seed_crosses_selected_ell_ray_at'], v)

    def test_g1_p4_old_shares_the_old_pair(self):
        m = gap_exit.measure(raw('G1'))
        self.assertEqual((m['old_leaf'], m['current']['pair'], m['old_pair']), ('P4', [26, 29], [26, 29]))
        self.assertFalse(m['current']['k_P_ge_delta_minus_1'])

    def test_g3_pumped_old_word_is_compatible(self):
        m = gap_exit.measure(raw('G3'))
        n2 = next(r for r in m['pumped_old_words'] if r['n'] == 2)
        self.assertEqual((n2['membership'], n2['conflict_with_alpha'], n2['precedes_P']), ('member', None, True))

    def test_g4_row_c_survivor_geometry(self):
        m = gap_exit.measure(raw('G4'))
        self.assertEqual((m['old_leaf'], m['z'], m['current']['c'], m['current']['c_owner']), ('P8a', [14, 2], [14, 0], 'O'))
        self.assertTrue(m['current']['k_P_ge_delta_minus_1'])
        self.assertEqual(m['global_last_E_O_meeting']['position'], [14, 4])
        self.assertTrue(all(r['conflict_with_alpha'] for r in m['pumped_old_words'] if r['membership'] == 'member'))
        self.assertEqual(list(m['old_translate']['conflict_with_alpha'][0]), [6, -4])
        self.assertEqual(m['f457_9_typed_contacts_F_W_P'], [])
        self.assertEqual(m['frame']['seed_crosses_selected_ell_ray_at'], [[-3, -1]])

    def test_g5_has_a_later_typed_contact(self):
        self.assertEqual(gap_exit.measure(raw('G5'))['f457_9_typed_contacts_F_W_P'], [[54, 44], [55, 45]])


class Ledger(unittest.TestCase):
    # 473 addendum: T4_outside now includes the exhaustive all-root box boundary; every 459 host has a
    # checked first-outside production, so G4 is no longer a local survivor.
    EXPECT = {'G1': ['R_prefork', 'T4_outside'],
              'G2': ['R_current_complete_replay', 'T1_local_H', 'T1_post_fork', 'T3_conflict', 'T4_outside'],
              'G3': ['T1_local_H', 'T4_outside'],
              'G4': ['T4_outside'],
              'G5': ['R_history_least', 'T1_closure', 'T1_local_H', 'T4_outside']}

    def test_extended_ledger_fired_fields(self):
        for v, fired in self.EXPECT.items():
            rec = c3_ledger.evaluate(hosts.load_case3_host(HOSTS / ('459-%s.json' % v)), extended=True)
            self.assertEqual(rec['kill']['fired'], fired, v)
            self.assertFalse(rec['kill']['survivor_stage_I'], v)
            self.assertEqual(rec['fields']['T4_outside']['value']['exhaustive_boundary']['status'], 'CHECKED_PATH_EXIT', v)
            if v == 'G4':
                skip = rec['schedules']['ledger_SKIP']
                self.assertEqual(skip['P_least']['catalog_status'], 'COMPLETE_LOCAL_H')
                self.assertEqual(skip['P_least']['status'], 'LEAST')
                self.assertFalse(skip['kill']['survivor'])
                self.assertEqual(skip['kill']['fired'], ['T4_outside'])
                self.assertEqual(rec['schedules']['source_every_E']['chronology_status'], 'UNAVAILABLE_NO_REP')
            if v == 'G5':
                splice = rec['fields']['T1_closure']['value'][0]
                self.assertEqual((splice['form'], splice['pieces']), ('OWNER_HISTORY_SPLICE', [['history:W', 0, 43], ['P', 54, 80]]))
                least = rec['fields']['R_history_least']['value']
                self.assertEqual((least['W']['status'], least['O']['status']), ('NOT_LEAST', 'NOT_LEAST'))


if __name__ == '__main__':
    unittest.main()
