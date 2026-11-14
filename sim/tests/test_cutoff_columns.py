"""Itemised Lemma 5.8 fields, cutoff-ray side cells, the cutoff column audit and the
realization preflight on the three equal-column fixtures (LOCAL-ONLY designed hosts)."""
import itertools
import json
import unittest
from _support import ROOT
from sim.mw17 import engine, hosts, observe, shift4_zs

FIX = ROOT / 'sim/fixtures/hosts'


def load(name):
    model = hosts.load_case3_host(FIX / ('equal_column_bridge_422_%s.json' % name))
    return model, shift4_zs.system(model)


class CutoffColumns(unittest.TestCase):
    def test_pair_fields_agree_with_rep_pairs(self):
        for name in ('C2', 'C3'):
            model, S = load(name)
            for key in ('O', 'P'):
                W = hosts._word(model['paths'][key])
                listed = {(q['i'], q['j']) for q in engine.rep_pairs(S, W, S.m)[0]}
                edges = [t for t, c, y, d in engine.hedges(W)]
                for i, j in itertools.combinations(edges, 2):
                    r = observe.pair_fields(S, W, i, j)
                    self.assertEqual(r['first_failed'] is None, (i, j) in listed, (name, key, i, j, r['first_failed']))

    def test_ray_side_cells(self):
        path = [((0, 0), 'A'), ((1, 0), 'A'), ((1, -1), 'A'), ((0, -1), 'A'), ((0, -2), 'A')]
        cells = observe.ray_side_cells(path, 0, lo=1)
        self.assertEqual(cells['col2'], 1)
        self.assertEqual(cells['west'], [3, 4])
        self.assertEqual(cells['east'], [2])

    def test_audit_on_the_c3_pump(self):
        model, S = load('C3')
        O, P = hosts._word(model['paths']['O']), hosts._word(model['paths']['P'])
        i, j = model['designated_pairs']['old']['i'], model['designated_pairs']['old']['j']
        Q = [engine.pump_word(O, i, j, n) for n in range(j + 2 * (j - i) + 1)]
        a = observe.cutoff_column_audit(S, P, Q, j, model['designated_pairs']['current']['i'])
        self.assertTrue(a['equal_column']); self.assertTrue(a['old_above'])
        self.assertFalse(a['old_visible_in_E'])
        self.assertEqual([Q[u][0] for u in a['E_continuation_priority_side']], [(4, -1), (4, -2), (4, -3)])
        self.assertTrue(a['fork_tile_priority_side'])
        seg = a['segment']
        self.assertEqual(len(seg['prefix_crossings']), 1)
        self.assertEqual(seg['sides_below_old_above_current'], ['V', 'U'])
        self.assertTrue(seg['parity_consistent'])

    def test_preflight_first_failed_fields(self):
        expected = {'C1': 'P_PATH', 'C3': 'OLD_PAIR:visible_i'}
        for name, field in expected.items():
            model, S = load(name)
            intended = json.loads((FIX / ('equal_column_bridge_422_%s.json' % name)).read_text())['intended_leaves']
            r = hosts.realization_preflight(model, intended_leaves=intended, node_cap=20000, seconds=10)
            self.assertEqual(r['first_failed'], field)
        model, S = load('C2')
        r = hosts.realization_preflight(model, intended_leaves={'old': 'P4'}, node_cap=20000, seconds=10)
        self.assertIsNone(r['first_failed'])
        self.assertEqual(r['fields']['OLD_CALL']['leaf'], 'P4')
        self.assertTrue(r['fields']['OLD_CALL']['native_loop']['simple'])
        self.assertFalse(r['fork']['SIDE_FP'])
        self.assertEqual(r['old_ray']['late_pairs'], [[52, 54]])
        self.assertEqual(r['cutoff_columns']['E_continuation_priority_side'], [])
        self.assertIn('CURRENT_REPLAY_BLOCKS_P', r['stage']['terminals'])
        self.assertFalse(r['stage']['stage_survives_local'])


if __name__ == '__main__':
    unittest.main()
