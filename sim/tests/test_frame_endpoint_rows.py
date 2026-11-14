"""Frame-preserving translation checks; no census in the default tests."""
import json
import unittest

from sim.mw17 import frame_endpoint_rows as F, harness, hosts, observe, shift4_zs


class FrameEndpointRowsTests(unittest.TestCase):
    def test_full_physical_translation_and_seed_row_obstruction(self):
        for variant in F.VARIANTS:
            source = json.loads(F.source_path(variant).read_text())
            model = F.build(variant)
            self.assertEqual(model['table_NESW'], source['table_NESW'])
            self.assertEqual(model['rank'], source['rank'])
            for y, lo, hi in [(-4, -4, 16), (6, -4, 10)]:
                self.assertEqual({x for x, yy, t in source['seed'] if yy == y}, set(range(lo, hi + 1)))
            self.assertEqual([(x - 4, y - 4, t) for x, y, t in model['seed']], [tuple(a) for a in source['seed']])
            for name in source['paths']:
                self.assertEqual([(x - 4, y - 4, t) for x, y, t in model['paths'][name]],
                                 [tuple(a) for a in source['paths'][name]])

    def test_actual_full_row_frame_and_positive_words(self):
        for variant in F.VARIANTS:
            model = F.build(variant)
            frame = observe.frame_checks(F.description(model))
            self.assertTrue(frame['holds'])
            self.assertTrue(frame['checks']['seed_stable_tau1'])
            self.assertTrue(frame['checks']['seed_cross_ok'])
            values = harness.plan_values(model['K'], 11)
            self.assertEqual((model['h'], model['ell2'], model['zone']['N']),
                             (values['h'], values['ell2'], values['N']))
            S = shift4_zs.system(model)
            self.assertTrue(all(p[1] < S.h for p in S.seed))
            for raw in model['paths'].values():
                A = hosts._word(raw)
                self.assertEqual(hosts.native_validation(S, A)['status'], 'MATCH')
                self.assertNotEqual(observe._first_h_membership(S, A)['status'], 'MATCH')

    def test_preserved_periods_fail_new_distance(self):
        for variant in F.VARIANTS:
            model = F.build(variant)
            for name, key, dx in [('O', 'old_pair_indices', 3), ('P', 'current_pair_indices', 6)]:
                A = model['paths'][name]
                i, j = model['design'][key]
                self.assertEqual(A[j][0] - A[i][0], dx)
                self.assertLess(dx, 3 * model['m'])


if __name__ == '__main__':
    unittest.main()
