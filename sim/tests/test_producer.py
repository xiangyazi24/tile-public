"""Tiny producer contracts; local fixture outputs are not full-frame instances."""
import copy
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import engine, fixtures, observe, producer


def d8_context():
    S = fixtures.system('d8')
    data = fixtures.read('d8/certificate.json')
    paths = [[(tuple(p), t) for p, t in word] for word in data['complete_ordered_H']]
    pairs = [engine.rep_pairs(S, P, S.m)[0] for P in paths]
    return {'S': S, 'm': S.m, 'Hpaths': paths, 'pairs': pairs,
            'items': [(n, P, engine.ell_glue(P, S.ell2)) for n, P in enumerate(paths)],
            'coverage': {'H_complete': True}, 'zone_definition': fixtures.description('d8')['zone']}


class ProducerContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ctx = d8_context()

    def test_positive_loop_and_seed_intersection_are_not_original_paths(self):
        S = engine.System('loop', {
            'S': ['n', 'a', None, None], 'A': ['b', 'e', None, 'a'],
            'B': ['f', 'c', 'b', None], 'C': [None, None, 'd', 'c'],
            'D': ['d', None, None, 'e'], 'H': [None, None, 'f', None],
            'T': ['t', None, 'n', None], 'H2': [None, None, 't', None]},
            {(0, 0): 'S'}, 2, 1, box=(-4, 4, -4, 4))
        loop = [((1, 0), 'A'), ((1, 1), 'B'), ((2, 1), 'C'), ((2, 0), 'D'),
                ((1, 0), 'A'), ((1, 1), 'B'), ((1, 2), 'H')]
        seed_hit = [((1, 0), 'A'), ((0, 0), 'S'), ((0, 1), 'T'), ((0, 2), 'H2')]
        for word in (loop, seed_hit):
            chain = [((0, 0), 'S')] + word
            self.assertTrue(all(S.bonds(a, b) for a, b in zip(chain, chain[1:])))
            self.assertFalse(any(p[1] == S.h for p, _ in word[:-1]))
        with self.assertRaisesRegex(ValueError, 'repeats a position'):
            producer._validate_original(S, loop)
        with self.assertRaisesRegex(ValueError, 'intersects the full seed'):
            producer._validate_original(S, seed_hit)

    def test_all_pairs_are_recomputed_and_bound_to_original_seed(self):
        result = producer.build_producer_family(self.ctx, 0, 1)
        cov = result['coverage']
        self.assertEqual(cov['expected_pairs'], 3)
        self.assertEqual(len(cov['pair_outcomes']), 3)
        self.assertTrue(cov['complete'])
        self.assertEqual({r['status'] for r in cov['pair_outcomes']}, {'VALID_RECORD'})
        self.assertEqual(len(result['candidates']), 6)
        self.assertTrue(all(c['source_binding']['original_seed'] for c in result['candidates']))
        self.assertTrue(all(c['source_binding']['seed_sha256'] == result['source_binding']['seed_sha256']
                            for c in result['candidates']))
        self.assertEqual(cov['universal_producer_absence'], 'UNSUPPLIED')

    def test_omitted_context_pair_does_not_hide_from_catalog(self):
        ctx = dict(self.ctx, pairs=copy.deepcopy(self.ctx['pairs']))
        ctx['pairs'][0] = ctx['pairs'][0][:1]
        got = producer.build_producer_family(ctx, 0, 1)
        self.assertEqual(got['coverage']['expected_pairs'], 3)
        self.assertFalse(got['coverage']['context_catalog_consistent'])
        self.assertFalse(got['coverage']['complete'])

    def test_pair_candidate_word_and_raw_call_caps(self):
        pairs = producer.build_producer_family(self.ctx, 0, 1, max_pairs=0)
        self.assertFalse(pairs['coverage']['complete'])
        self.assertEqual({r['status'] for r in pairs['coverage']['pair_outcomes']}, {'CAPPED'})
        candidates = producer.build_producer_family(self.ctx, 0, 1, max_candidates=1)
        self.assertEqual(len(candidates['candidates']), 1)
        self.assertTrue(candidates['coverage']['omitted_candidates'])
        words = producer.build_producer_family(self.ctx, 0, 1, max_word_tiles=1)
        self.assertEqual(words['candidates'], [])
        self.assertFalse(words['coverage']['complete'])
        with patch.object(engine, 'lemma_510', return_value={'leaf': 'ESCAPE', 'reason': 'P1: pump exceeds declared period bound'}):
            guard = producer.build_producer_family(self.ctx, 0, 1)
        self.assertEqual({r['status'] for r in guard['coverage']['pair_outcomes']}, {'CAPPED'})
        self.assertFalse(guard['coverage']['complete'])

    def test_errors_invalid_calls_and_unproved_escape_remain_explicit(self):
        with patch.object(engine, 'lemma_510', side_effect=ValueError('injected call failure')):
            failed = producer.build_producer_family(self.ctx, 0, 1)
        self.assertEqual({r['status'] for r in failed['coverage']['pair_outcomes']}, {'ERROR'})
        self.assertFalse(failed['coverage']['complete'])
        with patch.object(engine, 'lemma_510', return_value={'leaf': 'P4'}):
            invalid = producer.build_producer_family(self.ctx, 0, 1)
        self.assertEqual({r['status'] for r in invalid['coverage']['pair_outcomes']}, {'INVALID_RECORD'})
        with patch.object(engine, 'lemma_510', return_value={'leaf': 'ESCAPE', 'reason': 'unverified output'}):
            escape = producer.build_producer_family(self.ctx, 0, 1)
        self.assertEqual({r['status'] for r in escape['coverage']['pair_outcomes']}, {'ESCAPE_UNVERIFIED'})
        self.assertFalse(escape['coverage']['complete'])

    def test_physical_blocker_does_not_supply_record_admission(self):
        S = engine.System('prefix', {'S': [None, 'a', None, None], 'A': [None, None, None, 'a'],
                                    'B': ['b', None, None, 'a']}, {(0, 0): 'S'}, 9, 1,
                          box=(-10, 10, -10, 10))
        P = [((1, 0), 'B')]
        candidate = {'id': 'block', 'word': [((1, 0), 'A')], 'base': 'alpha'}
        scan = observe.inspect_replay(S, dict(S.seed), candidate['word'], P,
                                      kind='other_aux', internal_computation=True)
        result = producer.assess_stage_admission(S, S.seed, P, candidate, scan,
                                                 mandatory_F=[], previous_paths=[])
        self.assertTrue(all(result['checks'].values()))
        self.assertEqual(result['status'], 'UNSUPPLIED')
        self.assertEqual(result['uncovered_new_positions'], [[1, 0]])
        wrong_record = producer.assess_stage_admission(S, S.seed, P, candidate, scan,
            mandatory_F=[], previous_paths=[], records=[{'record_id': 'wrong', 'retained_word': P}])
        self.assertEqual(wrong_record['uncovered_new_positions'], [[1, 0]])
        bad = producer.assess_stage_admission(S, S.seed, P, candidate, scan,
                                              mandatory_F=[((2, 0), 'A')], previous_paths=[])
        self.assertEqual(bad['status'], 'REJECTED')

    def test_registered_694_expression_vs_unbound_escape(self):
        S = fixtures.system('w2-201'); candidate = producer.registered_202_candidate()
        scan = observe.inspect_replay(S, S.seed, candidate['word'], [],
                                      kind='other_aux', internal_computation=True)
        checked = producer.assess_scfpe_expression(S, candidate, scan)
        self.assertEqual((checked['status'], checked['output'], checked['placements']), ('VERIFIED', 3, 694))
        self.assertEqual(checked['first_outside']['position'], [690, 4])
        self.assertFalse(checked['alpha_compatible'])
        self.assertEqual(checked['stage_admission'], 'UNSUPPLIED')
        unbound = dict(candidate); unbound.pop('expression_adapter')
        self.assertEqual(producer.assess_scfpe_expression(S, unbound, scan)['status'], 'UNSUPPLIED')
        changed = copy.deepcopy(candidate); changed['source_binding']['rep_pair']['i'] += 1
        self.assertEqual(producer.assess_scfpe_expression(S, changed, scan)['status'], 'REJECTED')


if __name__ == '__main__':
    unittest.main()
