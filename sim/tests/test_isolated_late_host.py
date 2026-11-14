"""473 isolated late-order host: construction, isolation audit and the admitted record (LOCAL-ONLY)."""
import unittest
from _support import ROOT
from sim.mw17 import isolated_late_host as I, hosts, shift4_zs, actual_history as ah, earlier_word_classes as E


class IsolatedLateHost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = I.build('I1'); cls.S = shift4_zs.system(cls.m)

    def test_fixture_matches_generator(self):
        self.assertEqual((ROOT / 'sim/fixtures/hosts/legal-rows/473-I1.json').read_text(), I.fixture_text(self.m))

    def test_two_native_first_height_words_with_blocker(self):
        for n in ('O', 'P'):
            A = hosts._word(self.m['paths'][n])
            self.assertEqual(hosts.native_validation(self.S, A)['status'], 'MATCH')
            self.assertIn(((8, -3), 'BlockB'), A)
        self.assertEqual(sorted(self.m['paths']), ['O', 'P'])

    def test_isolation_audit_only_copy_sites(self):
        a = I.isolation_audit(self.m)
        self.assertEqual(sorted(t for e in a['extra_port_types'] for t in e['types']), ['W42', 'W43', 'W44', 'W46'])
        self.assertEqual([c['sites'] for c in a['chords']], [[[14, -4], [14, -5]]])

    def test_I1_catalog_has_no_earlier_word(self):
        c = ah.local_first_height(self.S, node_cap=100000, seconds=10, max_words=100)
        o, _ = ah.ordered_catalog(self.S, c)
        r = E.classify_catalog(self.m, {'census': c, 'order': o})
        self.assertEqual(r['named_ranks'], {'O': 0, 'P': 1})
        m0 = I.build('I0'); S0 = shift4_zs.system(m0)
        c0 = ah.local_first_height(S0, node_cap=100000, seconds=10, max_words=100)
        r0 = E.classify_catalog(m0, {'census': c0, 'order': ah.ordered_catalog(S0, c0)[0]})
        self.assertEqual(r0['per_original']['O']['counts']['PORT_LEAK'], 5)

    def test_admitted_record(self):
        out = I.measure(self.m, caps={'nodes': 100000, 'census_seconds': 10, 'words': 100, 'call_seconds': 60,
                                      'phase_seconds': 60, 'ledger_search_seconds': 2, 'ledger_search_nodes': 20000})
        self.assertEqual(out['admission']['status'], 'ADMITTED_NAMED_STAGE')
        r = out['record_470_9']
        self.assertTrue(r['guard']['X_blocked_after_own_stage'])
        self.assertTrue(r['guard']['P_compatible_after_own_stage'])
        self.assertEqual((r['5_E_P_first_difference']['case'], r['5_E_P_first_difference']['kind']), ('ii', 'G_PRIORITY'))
        self.assertTrue(r['6_current_exit']['wrong_type_uninstalled'])
        self.assertTrue(r['3_late_order']['k_P_lt_t_X'] and r['3_late_order']['LATE'])


if __name__ == '__main__':
    unittest.main()


class ConfinedAndRuler(unittest.TestCase):
    CAPS = {'nodes': 100000, 'census_seconds': 10, 'words': 100, 'call_seconds': 60,
            'phase_seconds': 60, 'ledger_search_seconds': 2, 'ledger_search_nodes': 20000}

    def test_I3_fixture_admitted_and_box_confined(self):
        m = I.build('I3')
        self.assertEqual((ROOT / 'sim/fixtures/hosts/legal-rows/473-I3.json').read_text(), I.fixture_text(m))
        out = I.measure(m, caps=self.CAPS)
        self.assertEqual(out['admission']['status'], 'ADMITTED_NAMED_STAGE')
        self.assertEqual(out['box_path_boundary']['status'], 'COMPLETE_PATH_BOUNDARY_NO_EXIT')
        self.assertEqual([n for n, v in out['ledger_RT'].items() if v['fires']], ['R_prefork'])
        z = out['zone_scale_constraints']
        self.assertEqual((z['m_min_for_strip'], z['m_max_for_pairs']), (5, 2))

    def test_ruler_shifts_words_and_ell(self):
        m = I.build('I3', ruler=(10, 5))
        A = hosts._word(m['paths']['O'])
        self.assertEqual([t for p, t in A[:10]], ['RP%02d' % (n % 5) for n in range(10)])
        self.assertEqual((m['ell2'], m['zone']['box'][1]), (23, 50))
        S = shift4_zs.system(m)
        pump = [((n + 1, 0), 'RP%02d' % (n % 5)) for n in range(51)]
        r = I_replay(S, pump)
        self.assertIsNone(r['stop']); self.assertFalse(S.inbox(pump[-1][0]))


def I_replay(S, word):
    from sim.core import replay_literal
    return replay_literal(S.physical_system, word, initial=dict(S.seed))


class LedgerExhaustiveT4(unittest.TestCase):
    """c3_ledger T4_outside uses the exhaustive all-root box boundary (473 follow-up)."""

    def test_I1_fires_and_I3_does_not(self):
        from sim.mw17 import c3_ledger
        caps = {'search_nodes': 20000, 'search_seconds': 2, 'closure_seconds': 5, 'closure_words': 100, 'closure_rounds': 4}
        r1 = c3_ledger.evaluate(I.build('I1'), caps=caps)['fields']['T4_outside']
        self.assertTrue(r1['fires'])
        self.assertEqual(r1['value']['scoped'], [])
        last = r1['value']['exhaustive_witness']['last'][0]
        self.assertFalse(shift4_zs.system(I.build('I1')).inbox(tuple(last)))
        self.assertEqual(r1['value']['exhaustive_boundary']['status'], 'CHECKED_PATH_EXIT')
        r3 = c3_ledger.evaluate(I.build('I3'), caps=caps)['fields']['T4_outside']
        self.assertIs(r3['fires'], False)
        self.assertEqual(r3['value']['exhaustive_boundary']['status'], 'COMPLETE_PATH_BOUNDARY_NO_EXIT')

    def test_unsupported_zone_is_unknown_not_clear(self):
        from sim.mw17 import c3_ledger
        f = c3_ledger.t4_field([], {'status': 'UNKNOWN_UNSUPPORTED_BOUNDARY_MODEL', 'exit': False, 'no_exit': False,
                                     'nodes': None, 'witness': None})
        self.assertIsNone(f['fires'])


class T4Reevaluation(unittest.TestCase):
    def test_saved_receipt_reevaluation_keeps_scoped_value(self):
        import gzip, json, tempfile, os
        from sim.mw17 import c3_ledger
        model = I.build('I1')
        rec = {'result': {'catalog': {}, 'model': model,
                          'ledger': {'fields': {'T4_outside': {'fires': False, 'status': 'MEASURED'}}, 'kill': {'fired': ['R_prefork']}}}}
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, 'r.json.gz')
            with open(path, 'wb') as f:
                f.write(gzip.compress(json.dumps(rec).encode()))
            r = c3_ledger.t4_reevaluation(path)
        self.assertEqual((r['saved_T4']['fires'], r['new_T4']['fires'], r['T4_changed']), (False, True, True))
        self.assertEqual(r['new_fired'], ['R_prefork', 'T4_outside'])


class FramePrefix(unittest.TestCase):
    """475 step A: the 472.5 interleaved serpentine at the true flipped-L frame (m = 5)."""

    def test_deviation_boundary_agrees_with_path_boundary(self):
        from sim.mw17 import legal_endpoint_rows as L
        for v, status in (('I1', 'CHECKED_FIRST_EXIT'), ('I3', 'COMPLETE_DEVIATION_BOUNDARY_NO_EXIT')):
            m = I.build(v); S = shift4_zs.system(m)
            b = L.deviation_boundary(S, hosts._word(m['paths']['P']), seconds=20)
            self.assertEqual(b['status'], status)
            pb = L.path_boundary(S, node_cap=200000, seconds=20)
            self.assertEqual(pb['status'], 'CHECKED_PATH_EXIT' if v == 'I1' else 'COMPLETE_PATH_BOUNDARY_NO_EXIT')
            if v == 'I1':
                self.assertEqual(b['first_exit']['last'], ((41, -12), 'W42'))

    def test_protection_bound_of_472_5(self):
        for k0 in (4, 10):
            ok = I.frame_prefix_measure(I.frame_prefix('FA1', core=True, k0=k0, k1=k0 + 10))
            self.assertEqual(ok['deviation_boundary']['status'], 'COMPLETE_DEVIATION_BOUNDARY_NO_EXIT')
            bad = I.frame_prefix_measure(I.frame_prefix('FA2', core=True, k0=k0, k1=k0 + 10))
            e = bad['deviation_boundary']['first_exit']
            self.assertEqual(e['pump']['best']['offset'], [k0, -2])
            self.assertEqual(e['last'][0][1], -6)

    def test_economical_core_confined(self):
        r = I.frame_prefix_measure(I.frame_prefix('FA3', core=True))
        self.assertEqual((r['K'], r['P_max_x'], r['outcome']), (79, 41, 'CONFINED_FRAME_UNPAID'))

    def test_frame_completed_FA1_first_exit_is_leak_backward_branch(self):
        m = I.frame_prefix('FA1')
        self.assertEqual((m['K'], m['ell2'], m['zone']['N'], m['h']), (142, 4557, 1420, 50))
        r = I.frame_prefix_measure(m, census_seconds=30)
        self.assertTrue(r['P_in_zone'] and r['P_crosses_ell'] and r['P_reaches_h'])
        e = r['deviation_boundary']['first_exit']
        self.assertEqual((r['outcome'], e['deviation_index'], e['frontier_x_at_deviation']), ('FIRST_EXIT', 44, 20))
        self.assertEqual(r['first_exit_P_site'], [[20, 4], 'R020'])
        self.assertEqual((e['pump']['best']['offset'], e['pump']['best']['direction']), ([-9, 2], 'backward'))
        self.assertEqual(r['H_census']['status'], 'COMPLETE_LOCAL_H')
        self.assertGreater(r['H_census']['word_count'], 0)


class RepairKnobs(unittest.TestCase):
    """476: EXISTS-CALLS and the clause-(B) reversal (471.3, 471.5) on 473-I3."""

    def test_clause_b_reversal_reverses_I3_catalog_and_restores(self):
        from sim.mw17 import engine
        m = I.build('I3'); S = shift4_zs.system(m)
        c = ah.local_first_height(S, node_cap=100000, seconds=10, max_words=100)
        self.assertEqual(ah.ordered_catalog(S, c)[0]['indices'], [2, 1, 0])
        with engine.clause_b_reversed():
            self.assertEqual(ah.ordered_catalog(S, c)[0]['indices'], [0, 1, 2])
        self.assertFalse(engine.CLAUSE_B['reversed'])

    def test_exists_calls_I3_single_legal_call_each(self):
        r = I.exists_calls(I.knob_host('legal-rows/473-I3')[0])
        self.assertEqual(r['pairs'], {'O': [[111, 123, [7, -1]]], 'P': [[111, 153, [21, -5]]]})
        self.assertEqual(r['combinations'], 1)
        row = r['rows'][0]['ledger_SKIP']
        self.assertEqual((row['chronology_status'], row['stage_status'], row['kill']['fired']),
                         ('UNKNOWN_OWN_WORD_REMAINS_COMPATIBLE', 'O_RECORD_INSTALLED', ['R_prefork']))

    def test_reversed_order_I3_splice_first_blocks_both(self):
        r = I.order_reversal(I.knob_host('legal-rows/473-I3')[0])
        st = r['reversed']['chronology']['ledger_SKIP']
        self.assertEqual(st['status'], 'COMPLETE_FROZEN_LOCAL_SCHEDULE')
        self.assertEqual([(s['catalog_index'], s['action']) for s in st['steps']],
                         [(0, 'REPLAY'), (1, 'SKIPPED_CONFLICT'), (2, 'SKIPPED_CONFLICT')])
        self.assertFalse(st['steps'][0]['word_compatible_after'])
        self.assertIn('T1_local_H', r['reversed']['ledger']['stage_I_kill']['fired'])
        self.assertEqual(r['printed']['chronology']['ledger_SKIP']['status'], 'UNKNOWN_OWN_WORD_REMAINS_COMPATIBLE')


class GlobalBlock(unittest.TestCase):
    """481 GLOBAL-BLOCK: some terminal assembly has no non-seed tile at height h."""

    @staticmethod
    def column(h=3, rival=False):
        """Seed at (0,0) and a straight column to (0,h); rival=True adds a type R that also
        takes the seed's north glue and has no further port (a one-tile blocker)."""
        types = {'S': ['g0', None, None, None]}
        for y in range(1, h + 1):
            types['C%d' % y] = ['g%d' % y if y < h else None, None, 'g%d' % (y - 1), None]
        if rival:
            types['R'] = [None, None, 'g0', None]
        m = {'id': 'column', 'table_NESW': types, 'rank': {t: n for n, t in enumerate(types)},
             'seed': [[0, 0, 'S']], 'm': 1, 'h': h, 'ell2': 1, 'zone': {'kind': 'box', 'box': [-2, 2, -1, h + 1]}}
        return shift4_zs.system(m)

    def test_exact_no_on_forced_column(self):
        S = self.column()
        self.assertTrue(all(I.random_terminal(S, s)['reaches_h'] for s in range(5)))
        r = I.exact_global_block(S, node_cap=1000, seconds=5)
        self.assertEqual(r['status'], 'NO_COMPLETE_SEARCH')
        self.assertEqual(r['competing_sites'], 0)

    def test_exact_yes_with_rival_blocker(self):
        S = self.column(rival=True)
        r = I.exact_global_block(S, node_cap=1000, seconds=5)
        self.assertEqual(r['status'], 'YES_NOWHERE_H_TERMINAL')
        self.assertEqual(r['order'], [((0, 1), 'R')])
        v = I.verify_terminal(S, r['order'])
        self.assertEqual((v['producible'], v['terminal'], v['tile_at_h']), (True, True, False))

    def test_461_P1_random_blocker_verified(self):
        m, _ = I.knob_host('legal-rows/461-P1'); S = shift4_zs.system(m)
        r = I.random_terminal(S, 0)
        self.assertFalse(r['reaches_h'])
        v = I.verify_terminal(S, r['order'])
        self.assertEqual((v['producible'], v['terminal'], v['tile_at_h']), (True, True, False))
        self.assertEqual(r['order'][-1], ((5, 0), 'D'))


class AmbientObstructionsAndShortcut(unittest.TestCase):
    """482: GLOBAL-BLOCK on the abstract AMBIENT-BLOCK obstructions; SHORTCUT-GREEDY."""

    def test_fixtures_match_generator(self):
        for n in I.AMBIENT_HOSTS:
            self.assertEqual((ROOT / 'sim/fixtures/hosts/ambient-block' / (n + '.json')).read_text(),
                             I.fixture_text(I.ambient_obstruction(n)))

    def test_h2_global_block_no_and_h2vis_yes(self):
        m, _ = I.knob_host('ambient-block/AB-H2'); S = shift4_zs.system(m)
        c = ah.local_first_height(S, node_cap=10000, seconds=5, max_words=100)
        self.assertEqual((c['status'], c['word_count']), ('COMPLETE_LOCAL_H', 2))
        self.assertEqual(I.exact_global_block(S, node_cap=10000, seconds=5)['status'], 'NO_COMPLETE_SEARCH')
        m, _ = I.knob_host('ambient-block/AB-H2vis'); S = shift4_zs.system(m)
        r = I.exact_global_block(S, node_cap=10000, seconds=5)
        self.assertEqual(r['status'], 'YES_NOWHERE_H_TERMINAL')
        self.assertTrue(I.verify_terminal(S, r['order'])['terminal'])

    def test_shortcut_greedy_461_P1_and_no_rep_pair(self):
        r = I.shortcut_host('legal-rows/461-P1', runs=5)
        self.assertEqual(r['status'], 'SG-YES')
        self.assertEqual([x['shortcut'] for x in r['greedy']['rounds']], [[[5, 0], 'D']])
        r = I.shortcut_host('ambient-block/AB-H2', runs=5)
        self.assertEqual((r['status'], r['first_reason']), ('SG-FAIL', 'NO_REP_PAIR'))

    def test_483_labels_concordant_and_rechoice(self):
        r = I.shortcut_host('legal-rows/461-E2', runs=5)
        c = r['greedy']['label_counts']
        self.assertEqual(c['attempted'], {'CONCORDANT': 2})
        self.assertEqual(c['fixed_by_other_REP_pair'], {'CONCORDANT': 2})
        r = I.shortcut_host('legal-rows/473-I3', runs=5)
        self.assertEqual(r['greedy']['label_counts']['attempted'], {'CONCORDANT': 2, 'AVAILABLE': 1})


class ConfCall(unittest.TestCase):
    """486: T_cycle (485-pro-S312) reproduction and the random CONF-CALL search."""

    def test_t_cycle_fixture_and_facts(self):
        self.assertEqual((ROOT / 'sim/fixtures/hosts/conf-call/T_cycle.json').read_text(), I.fixture_text(I.t_cycle()))
        f = I.tcycle_check()
        self.assertEqual(f['label'], 'REPRODUCED')
        self.assertEqual(f['exists_good_call'], [False] * 4)
        self.assertEqual(f['own_words_block_any_call']['status'], 'NO')

    def test_search_smoke(self):
        r = I.confcall_search(60, 3, walled=True)
        self.assertEqual(sum(r['stages'].values()), 60)
        self.assertTrue(all(k['decision'] in ('YES', 'NO', 'UNKNOWN') for k in r['kept'] if k['stage'] == 'KEPT'))

    def test_486c_own_order(self):
        r = I.own_order_test('legal-rows/461-P1')
        self.assertEqual(r['status'], 'ORDER_BLOCKS')
        self.assertEqual(r['recorded_call_orders']['ALL']['blocking_orders'], [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]])
        self.assertEqual(I.own_order_test(model=I.t_cycle())['status'], 'NONE')

    def test_486d_leaf_order_and_separator(self):
        r = I.leaf_order_host('legal-rows/473-I3')
        self.assertEqual(r['status'], 'LEAF-ORDER_BLOCKS')
        self.assertEqual([m['leaf'] for m in r['members']], ['P8a', 'P8a', 'P4'])
        self.assertEqual((r['leaf_order'], r['printed_order'], r['printed_order_blocks']), ([1, 0, 2], [2, 1, 0], False))
        self.assertEqual(r['any_order']['blocking'], 4)
        self.assertEqual([m['blocks'] for m in r['conflict_matrix']], [[0, 1, 2], [0, 1, 2], [2]])
        cell = r['separator']['P4->P8a']
        self.assertEqual((set(r['separator']), cell['stops'], cell['violations'], cell['leaf_order_stops']), ({'P4->P8a'}, 4, 4, 0))
        self.assertEqual(I.leaf_order_host(model=I.t_cycle())['status'], 'NOT_ALL_GOOD')
        g = r['stop_graph']
        self.assertEqual((g['graph']['edges'], g['acyclic'], g['leaf_order_reverse_topological']), ([[2, 0], [2, 1]], True, True))
        self.assertEqual(g['ready_all_choices'], {'some_run_blocks': True, 'every_run_blocks': False, 'stuck_leaves': 1, 'nodes': 4})
        rr = r['rules']
        self.assertEqual(rr['wins'], {'LEAF-ORDER': True, 'K-ORDER': True, 'C-ORDER': False, 'C-ORDER/K': True, 'PRINTED': False})
        self.assertEqual((rr['c_distinct'], rr['k_distinct']), (False, False))
        self.assertEqual((rr['win_seed']['WIN'], rr['win_seed']['schedule'], rr['k'], rr['c']), (True, [0], [111, 111, 123], [124, 124, 124]))
        self.assertTrue(r['seed_below_h'])
        c = I.leaf_order_host('legal-rows/466-C4d')['stop_graph']
        self.assertEqual((c['acyclic'], c['graph']['shortest_cycle'], c['leaf_order_reverse_topological'], c['ready_leaf_pick']['blocks']),
                         (False, [0, 8], False, True))

    def test_493_code_exceptions_and_seed_cut(self):
        m, _ = I.knob_host('legal-rows/461-P1')
        self.assertEqual(sum(q[1] >= m['h'] for q in m['seed']), 17)
        mr, info = I.seed_cut_rooted(m, m['h'] - 1)
        self.assertEqual((info['components'], info['dropped_tiles']), (2, 23))
        mm = dict(m, code_exception_words=[m['paths']['P']])
        S = I.host_system(mm)
        from sim.mw17 import hosts
        self.assertEqual(S.code(hosts._word(m['paths']['P'])), (0,))
        self.assertGreater(S.code(hosts._word(m['paths']['O']))[0], 3)

    def test_486d_generators(self):
        m = I.leaf_order_mutate(2, 0, bases=('legal-rows/477-R1',))
        self.assertTrue(all(r['leaf_order_blocks'] for r in m['kept_rows']))
        sr = I.separator_random(40, 0, walled=True)
        self.assertEqual(sum(sr['stages'].values()), 40)
        sr2 = I.separator_random(40, 0, walled=True, gen=I.TWO_ROOT_GEN)
        self.assertEqual(sum(sr2['stages'].values()), 40)
        sr3 = I.separator_random(60, 0, walled='open_top')
        self.assertTrue(all(k == 'admissible' for k in sr3['rules']))
        p9 = I.force_p9(3, 0, bases=('legal-rows/477-R1',), blocker=True)
        self.assertIn('legal-rows/477-R1', p9['per_base'])
