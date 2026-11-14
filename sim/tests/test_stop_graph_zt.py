import unittest
from types import SimpleNamespace
from _support import ROOT
from sim.mw17 import stop_graph_zt as G


class StopGraph(unittest.TestCase):
    def test_reverse_order_is_required_by_literal_edge_direction(self):
        g = G.graph_structure(2, [(0, 1)])
        self.assertEqual(g['topological_order'], [0, 1])
        self.assertEqual(g['reverse_topological_order'], [1, 0])
        self.assertFalse(G.order_constraints([0, 1], [(0, 1)])['reverse_topological_constraints_satisfied'])
        self.assertTrue(G.order_constraints([1, 0], [(0, 1)])['reverse_topological_constraints_satisfied'])

    def test_shortest_cycle_is_literal_and_not_an_scc_label(self):
        g = G.graph_structure(4, [(0, 1), (1, 0), (1, 2), (2, 3), (3, 1)])
        self.assertFalse(g['DAG'])
        self.assertEqual(g['shortest_directed_cycle'], [0, 1, 0])
        self.assertEqual(g['SCCs'], [[0, 1, 2, 3]])

    def test_ready_includes_cutoff_but_not_later_wrong_owner(self):
        S = SimpleNamespace(types={t: {d: t + d for d in 'NESW'} for t in ('A', 'B')})
        P = [((0, 0), 'A')]
        E = [((0, 0), 'A'), ((1, 0), 'A'), ((2, 0), 'A')]
        self.assertFalse(G.readiness(S, {(1, 0): 'B'}, P, E, 1)['ready'])
        self.assertTrue(G.readiness(S, {(2, 0): 'B'}, P, E, 1)['ready'])
        self.assertEqual(G.readiness(S, {(0, 0): 'B'}, P, E, 1)['reason'], 'NATIVE_ALREADY_BLOCKED')

    def test_fulltype_alias_is_not_a_potential_stop(self):
        S = SimpleNamespace(types={t: {d: t + d for d in 'NESW'} for t in ('A', 'B', 'C')})
        S.types['Alias'] = dict(S.types['A'])
        words = [[((0, 0), 'B')], [((0, 0), 'C')]]
        calls = {0: {'E': [((0, 0), 'A')], 'k': 0, 'leaf': 'P4'},
                 1: {'E': [((0, 0), 'Alias')], 'k': 0, 'leaf': 'P9'}}
        self.assertEqual(G.potential_graph(S, words, calls)['edge_count'], 0)

    def test_READY_can_have_both_success_and_a_real_deadlock_choice(self):
        model = G.C.compile_host('literal-ready-test', {
            'P0': [((0, 0), 'A'), ((1, 0), 'B')],
            'P1': [((0, 0), 'A'), ((0, 1), 'X')],
            'E0': [((0, 0), 'A'), ((1, 0), 'C'), ((2, 0), 'D')],
            'E1': [((0, 0), 'A'), ((1, 0), 'Y'), ((1, 1), 'V'), ((0, 1), 'Z')]},
            {'P0': 0, 'P1': 0, 'E0': 0, 'E1': 0}, [((-1, 0), 'Seed')], [],
            {'m': 1, 'h': 5, 'ell2': 1, 'zone': {'kind': 'box', 'box': [-1, 4, -1, 5]}}, {}, designate=False)
        S = G.C.system(model)
        words = [G.hosts._word(model['paths'][n]) for n in ('P0', 'P1')]
        calls = {i: {'E': G.hosts._word(model['paths']['E' + str(i)]),
                     'leaf': ('P4', 'P9')[i], 'k': 0} for i in range(2)}
        own = {0: 1, 1: 3}
        dead = G.ready_schedule(S, words, calls, [0, 1], own, first=0)
        good = G.ready_schedule(S, words, calls, [0, 1], own, first=1)
        self.assertEqual(dead['status'], 'READY_DEADLOCK')
        self.assertEqual(dead['unprocessed'], [1])
        self.assertTrue(dead['all_processed_blocked'])
        self.assertEqual(good['status'], 'ALL_H_BLOCKED')
        allstates = G.explore_ready(S, words, calls, [0, 1], own, seconds=.5)
        self.assertEqual(allstates['status'], 'COMPLETE_COLLAPSED_READY_STATES')
        self.assertTrue(allstates['EXISTS_success'])
        self.assertFalse(allstates['ALL_choices_succeed'])


if __name__ == '__main__':
    unittest.main()
