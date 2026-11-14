"""Bounded construction checks only: no catalogs, raw calls or family census."""
import json
import unittest
from _support import ROOT
from sim.core import replay_literal
from sim.mw17 import early_stop_rows as E, hosts, observe, shift4_zs


FIXTURES = ROOT / 'sim/fixtures/hosts/carrier-rows'


def objects(variant):
    model = E.early_stop_host(variant)
    system = shift4_zs.system(model)
    paths = {key: hosts._word(word) for key, word in model['paths'].items()}
    old_ref = hosts._word(model['design']['nominal_old_reference_E'])
    cur_ref = hosts._word(model['design']['nominal_current_reference_E'])
    return model, system, paths, old_ref, cur_ref


class EarlyStopRows(unittest.TestCase):
    def test_literal_fixtures_and_static_resource_bound(self):
        for variant in E.VARIANTS:
            model = E.early_stop_host(variant)
            path = FIXTURES / (model['id'] + '.json')
            self.assertEqual(json.loads(path.read_text()), model)
            self.assertEqual(model['designated_pairs'], {})
            self.assertLessEqual(len(model['table_NESW']), 150)
            self.assertLessEqual(len(model['seed']), 40)
            self.assertTrue(all(len(w) <= 80 for w in model['paths'].values()))

    def test_original_words_and_nominal_references_are_positive(self):
        for variant in E.VARIANTS:
            model, system, paths, old_ref, cur_ref = objects(variant)
            for word in list(paths.values()) + [old_ref, cur_ref]:
                self.assertEqual(hosts.native_validation(system, word)['status'], 'MATCH', (variant, word))
            for word in paths.values():
                self.assertEqual([n for n, (p, _) in enumerate(word) if p[1] == system.h], [len(word)-1])

    def test_nominal_early_stop_is_not_a_fixed_call_certificate(self):
        for variant in E.VARIANTS:
            model, system, paths, old_ref, cur_ref = objects(variant)
            old = replay_literal(system.physical_system, old_ref)
            self.assertIsNone(old['stop'])
            current = replay_literal(system.physical_system, cur_ref, initial=old['assembly'])
            expected = model['design']['nominal_first_wrong_index']
            self.assertEqual(current['stop']['action'], 'WRONG_OWNER')
            self.assertEqual(current['stop']['index'], expected)
            self.assertTrue(observe._compatible(system, current['assembly'], paths['P']))
            fork = observe.aligned_geometric_fork(system, paths['P'], old_ref)
            self.assertTrue(fork['common_selected_edge'])
            self.assertTrue(fork['SIDE_FP'])
            self.assertEqual(fork['delta'], model['design']['nominal_fork_current_index'])
            self.assertLess(5, expected)
            self.assertLess(expected, fork['delta'])

    def test_inherited_pair_and_targeted_hider_obstruction(self):
        for variant in E.VARIANTS:
            _, system, paths, _, _ = objects(variant)
            early_O = observe.pair_fields(system, paths['O'], 1, 5)
            old_O = observe.pair_fields(system, paths['O'], 7, 10)
            self.assertIsNone(observe.pair_fields(system, paths['P'], 1, 5)['first_failed'])
            if variant == 'old-ray-repair':
                self.assertEqual(early_O['first_failed'], 'visible_j')
                self.assertEqual(old_O['first_failed'], 'visible_i')
                self.assertFalse(old_O['fields']['visible_i'])
                self.assertFalse(old_O['fields']['visible_j'])
                # The repair crosses the old ray before reaching the early ray.
                self.assertEqual(paths['O'][14][0], (8, -3))
                self.assertEqual(paths['O'][15][0], (7, -3))
                self.assertEqual(paths['O'][19][0], (3, -3))
                self.assertEqual(paths['O'][20][0], (2, -3))
            else:
                self.assertIsNone(early_O['first_failed'])
                self.assertIsNone(old_O['first_failed'])


if __name__ == '__main__':
    unittest.main()
