"""Small native/domain checks; canonical calls remain in the common audit."""
import unittest

from sim.core import seed_audit
from sim.mw17 import actual_history, engine, hosts, legal_early_rows, observe, shift4_zs


class LegalEarlyRowsTests(unittest.TestCase):
    def test_native_seed_and_nominal_interfaces(self):
        for variant in legal_early_rows.VARIANTS:
            with self.subTest(variant=variant):
                model = legal_early_rows.legal_early_host(variant)
                S = shift4_zs.system(model)
                self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
                self.assertLess(max(p[1] for p in S.seed), S.h)
                self.assertEqual(model['designated_pairs'], {})
                for word in model['paths'].values():
                    word = hosts._word(word)
                    self.assertEqual(hosts.native_validation(S, word)['status'], 'MATCH')
                    self.assertEqual(observe._first_h_membership(S, word)['status'], 'MATCH')
                for name in ('nominal_old_reference_E', 'nominal_current_reference_E'):
                    word = hosts._word(model['design'][name])
                    self.assertEqual(hosts.native_validation(S, word)['status'], 'MATCH')

    def test_domain_has_no_shortcut_word_without_rep(self):
        # Hard small caps: this regression cannot silently become a large census.
        for variant in legal_early_rows.VARIANTS:
            with self.subTest(variant=variant):
                S = shift4_zs.system(legal_early_rows.legal_early_host(variant))
                census = actual_history.local_first_height(S, node_cap=2000, seconds=.5, max_words=20)
                self.assertEqual(census['status'], 'COMPLETE_LOCAL_H')
                self.assertGreater(census['word_count'], 0)
                self.assertEqual(census['zone_cut_prefixes'], 0)
                for row in census['words']:
                    self.assertTrue(engine.rep_pairs(S, row['path'], S.m)[0])


if __name__ == '__main__':
    unittest.main()
