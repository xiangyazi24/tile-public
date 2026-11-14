"""Endpoint-branch fields (CASE3-PAPER-PROOF section 7), the least-word check and the extended ledger on the 433 hosts."""
import unittest
from _support import ROOT
from sim.mw17 import c3_ledger, endpoint_branch, history, hosts, shift4_zs, actual_history

HOSTS = ROOT / 'sim/fixtures/hosts/endpoint-collar'


def load(name):
    model = hosts.load_case3_host(HOSTS / ('433-%s.json' % name))
    S = shift4_zs.system(model)
    words = {k: c3_ledger._w(v) for k, v in model['paths'].items()}
    return model, S, words


def old_stage(S, model, words):
    O, P = words['O'], words['P']
    pair = c3_ledger._pair(None, model['designated_pairs']['old'])
    oc, _ = history.lemma_510_bounded(S, list(words.values()), O, pair)
    order = [list(words)[n] for n, A, g in c3_ledger.engine.order_H(S, [{'path': A} for A in words.values()])]
    alpha, installed, rows = c3_ledger.build_stage(S, order, words, {'O': oc})
    return oc, order, alpha, installed


class EndpointObjects(unittest.TestCase):
    def test_b1_endpoint_objects_and_collar(self):
        model, S, words = load('B1')
        oc, order, alpha, installed = old_stage(S, model, words)
        obj = endpoint_branch.endpoint_objects(S, words['P'], words['O'], installed['O'], oc)
        self.assertEqual(obj['status'], 'ENDPOINT')
        self.assertEqual((obj['a'], obj['u'], obj['j_O']), (12, 12, 10))
        self.assertFalse(obj['a_le_j_O'])
        self.assertTrue(obj['Q_end_equals_P']); self.assertTrue(obj['Q_end_equals_O_splice'])
        self.assertTrue(obj['global_last_is_endpoint'])
        self.assertTrue(obj['collar']['receiver_differs'])
        self.assertEqual(obj['O_P_contacts_after_sender'], [])

    def test_original_old_word_is_not_an_endpoint_retained_word(self):
        model, S, words = load('B1')
        oc, order, alpha, installed = old_stage(S, model, words)
        obj = endpoint_branch.endpoint_objects(S, words['P'], words['O'], words['O'], oc)
        self.assertNotEqual(obj['status'], 'ENDPOINT')

    def test_endpoint_words_keep_q_end_even_when_it_is_p(self):
        model, S, words = load('B1')
        oc, order, alpha, installed = old_stage(S, model, words)
        obj = endpoint_branch.endpoint_objects(S, words['P'], words['O'], installed['O'], oc)
        ws, capped = endpoint_branch.endpoint_words(S, words['P'], words['O'], oc['E'], obj)
        self.assertFalse(capped)
        self.assertEqual(ws[0][0], 'Q_end')
        rows = endpoint_branch.judge_words(S, words['P'], words['O'], alpha, ws, oc, None)
        self.assertTrue(rows[0]['equals_P']); self.assertIsNone(rows[0]['precedes_P'])
        self.assertFalse(any(r['T1'] for r in rows))

    def test_endpoint_k1_bridge_is_p(self):
        model, S, words = load('B1')
        oc, order, alpha, installed = old_stage(S, model, words)
        cur, _ = history.lemma_510_bounded(S, list(words.values()), words['P'], c3_ledger._pair(None, model['designated_pairs']['current']))
        F_P, after, stop = c3_ledger._replay(S, cur['E'], alpha)
        ep = endpoint_branch.endpoint_fields(S, words['P'], words['O'], installed['O'], oc, cur, F_P, alpha)
        rp = ep['fields']['R_prefork']
        self.assertTrue(rp['value']['cell_k_lt_u']); self.assertTrue(rp['value']['K1_bridge_is_P']); self.assertIs(rp['fires'], False)
        for name in ('T1_lens', 'T1_post_fork', 'T2_priority_departure', 'T2_endpoint_family'):
            self.assertEqual(ep['fields'][name]['status'], 'MEASURED', name)


class LeastWord(unittest.TestCase):
    def test_least_and_not_least_and_cap(self):
        model, S, words = load('B2')
        census = actual_history.local_first_height(S)
        order, items = actual_history.ordered_catalog(S, census)
        seed = dict(S.seed)
        w = history.least_compatible_check(S, census, order['indices'], seed, words['W'])
        self.assertEqual(w['status'], 'NOT_LEAST'); self.assertEqual(w['rank'], 4); self.assertEqual(w['earlier_compatible_count'], 4)
        first = [(tuple(p), t) for p, t in census['words'][order['indices'][0]]['path']]
        self.assertEqual(history.least_compatible_check(S, census, order['indices'], seed, first)['status'], 'LEAST')
        capped = dict(census, status='UNKNOWN_CAP', cap_reason='nodes')
        self.assertEqual(history.least_compatible_check(S, capped, order['indices'], seed, words['W'])['status'], 'UNKNOWN_CAP')


class ExtendedLedger(unittest.TestCase):
    def test_b2_history_least_fires_and_b1_schedules_reach_endpoint(self):
        rec = c3_ledger.evaluate(hosts.load_case3_host(HOSTS / '433-B2.json'), extended=True)
        self.assertIs(rec['fields']['R_history_least']['fires'], True)
        self.assertEqual(rec['fields']['R_history_least']['value']['W']['status'], 'NOT_LEAST')
        rec = c3_ledger.evaluate(hosts.load_case3_host(HOSTS / '433-B1.json'), extended=True)
        for name in ('ledger_SKIP', 'source_every_E'):
            self.assertEqual(rec['schedules'][name]['stage_status'], 'O_RECORD_INSTALLED')
            self.assertTrue(rec['schedules'][name]['kill']['endpoint_stage'])
        self.assertEqual(rec['schedules']['operational_first_ji']['ledger_SKIP']['steps'][1]['action'], 'SKIPPED_CONFLICT')

    def test_default_evaluation_leaves_history_least_out_of_the_kill(self):
        rec = c3_ledger.evaluate(hosts.load_case3_host(HOSTS / '433-B1.json'))
        self.assertEqual(rec['fields']['R_history_least']['status'], 'NOT_REQUESTED')
        self.assertNotIn('R_history_least', rec['kill']['unknown_or_unsupplied'])
        self.assertNotIn('schedules', rec)



class CanonicalCalls(unittest.TestCase):
    def test_b1c_first_pair_call_equals_the_old_record(self):
        model, S, words = load('B1c')
        self.assertEqual(model['designated_pairs'], {})
        cat = actual_history.census_control(model)
        used = c3_ledger.stage_certificates(S, cat, words)
        self.assertEqual((used['O']['i'], used['O']['j']), (7, 10)); self.assertEqual((used['P']['i'], used['P']['j']), (7, 10))
        self.assertEqual(used['O']['E'], used['P']['E'])
        self.assertTrue(c3_ledger.ord2.good(used['O'])); self.assertFalse(c3_ledger.ord2.good(used['P']))

    def test_no_rep_census_names_p_in_c1c(self):
        model, S, words = load('C1c')
        cat = actual_history.census_control(model)
        nr = c3_ledger.no_rep_census(S, cat, words)
        self.assertEqual((nr['count'], nr['of'], nr['named_without_pair'], nr['before_P']), (1, 2, ['P'], []))
        self.assertIsNone(c3_ledger.stage_certificates(S, cat, words)['P'])

    def test_canonical_schedules_replay_catalog_calls(self):
        rec = c3_ledger.evaluate(hosts.load_case3_host(HOSTS / '433-C1c4.json'), extended=True)
        for name in ('ledger_SKIP', 'source_every_E'):
            k = rec['schedules'][name]['kill']
            self.assertTrue(k['endpoint_stage']); self.assertIn('R_current_complete_replay', k['fired']); self.assertIn('T3_conflict', k['fired'])


if __name__ == '__main__':
    unittest.main()
