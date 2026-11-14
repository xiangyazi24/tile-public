"""Copied-period current pair at the endpoint (454; 449 S-P299 section 3), LOCAL-ONLY measurements."""
import unittest
from _support import ROOT
from sim.mw17 import c3_ledger, copied_period, hosts, observe, shift4_zs

HOSTS = ROOT / 'sim/fixtures/hosts/endpoint-collar'


def load(name):
    model = hosts.load_case3_host(HOSTS / (name + '.json'))
    return model, shift4_zs.system(model), {k: hosts._word(v) for k, v in model['paths'].items()}


class Fixture(unittest.TestCase):
    def test_fixtures_are_the_builder_output(self):
        for variant, name in (('canonical', '454-CP1'), ('designated-copied', '454-CP1d')):
            self.assertEqual((HOSTS / (name + '.json')).read_text(), copied_period.fixture_text(copied_period.copied_period_host(variant)))

    def test_layout_fields(self):
        model, S, W = load('454-CP1')
        self.assertEqual(model['designated_pairs'], {})
        for A in W.values():
            self.assertEqual(hosts.native_validation(S, A)['status'], 'MATCH')
        P = W['P']
        self.assertEqual((P[6][0], P[7][0], P[14][0], P[15][0]), ((1, 2), (2, 2), (5, 2), (6, 2)))
        self.assertEqual([P[6][1], P[7][1]], [P[14][1], P[15][1]])


class PairLocation(unittest.TestCase):
    def setUp(self):
        self.rec = copied_period.audit_host(hosts.load_case3_host(HOSTS / '454-CP1.json'))

    def test_copied_pair_is_legal_but_the_old_pair_is_first(self):
        c = self.rec['census']
        self.assertEqual((c['e'], c['iP'], c['JP'], c['L']), (15, 3, 11, 8))
        self.assertEqual([r['pair'] for r in c['copied_period_pairs']], [[6, 14]])
        self.assertEqual(c['copied_period_pairs'][0]['pair'][1], c['e'] - 1)
        self.assertTrue(c['old_pair_P_legal'])
        self.assertEqual(c['canonical']['pair'], [3, 11]); self.assertEqual(c['canonical']['class'], 'RUN')
        self.assertFalse(c['copied_period_canonical'])

    def test_no_continuation_reaches_the_old_rays(self):
        row = self.rec['hider_audit'][0]
        for scope in ('host_scope', 'path_scope'):
            self.assertEqual(row[scope]['reaches'], {'old_i': False, 'old_J': False}, scope)
        self.assertEqual(row['control_without_copied_j_ray'], {'old_J': True})

    def test_433_hider_hides_the_copied_ray(self):
        model, S, W = load('433-C1c')
        self.assertEqual(observe.pair_fields(S, W['P'], 8, 11)['first_failed'], 'visible_j')
        rec = copied_period.audit_host(model)
        self.assertFalse(rec['census']['old_rays_in_P']['J']); self.assertEqual(rec['census']['copied_period_pairs'], [])


class Ledger(unittest.TestCase):
    def test_canonical_and_designated_calls_store_the_old_word(self):
        for name, k in (('454-CP1', 11), ('454-CP1d', 14)):
            rec = c3_ledger.evaluate(hosts.load_case3_host(HOSTS / (name + '.json')), extended=True)
            self.assertEqual(rec['kill']['fired'], ['R_current_record', 'R_current_complete_replay'], name)
            self.assertEqual(rec['fields']['R_current_record']['value']['E_sha256'], rec['fields']['R_old_record']['value']['E_sha256'])
            self.assertTrue(rec['fields']['R_old_record']['value']['good'])
            for sched in ('ledger_SKIP', 'source_every_E'):
                s = rec['schedules'][sched]
                self.assertTrue(s['kill']['endpoint_stage']); self.assertEqual(s['calls']['P']['k'], k)
                self.assertEqual(s['kill']['fired'], ['R_current_record', 'R_current_complete_replay'])


if __name__ == '__main__':
    unittest.main()
