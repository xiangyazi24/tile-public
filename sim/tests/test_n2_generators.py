"""N2 physical constructor regressions; local raw calls are scoped diagnostics."""
import copy
import random
import unittest
from _support import ROOT
from sim.mw17 import engine, generators as G, harness, mutate, observe


def word(triples):
    return [((x, y), t) for x, y, t in triples]


class N2Generators(unittest.TestCase):
    def test_named_families_have_actual_final_frame(self):
        models = list(G.n2_generator_population(local_controls=False))
        self.assertEqual(len(models), 7)
        self.assertEqual({d['generator']['family'] for d in models}, set(G.N2_FAMILIES))
        for d in models:
            self.assertTrue(observe.frame_checks(d)['holds'])
            S = harness.from_json(d)
            A = word(d['generator']['geometry']['A'])
            self.assertEqual(A[-1][0][1], d['h'])
            self.assertTrue(all(S.bonds(a, b) for a, b in zip(A, A[1:])))
            self.assertEqual(len(A), len({p for p, t in A}))
            self.assertEqual(d['generator']['admission_status'], 'NOT_ESTABLISHED')

    def test_folded_and_diagonal_raw_calls_use_real_geometry(self):
        for family, dy in [('folded-west', 1), ('diagonal-rep', -1)]:
            d = G.n2_path_family(family, frame=False)
            S = harness.from_json(d)
            A = word(d['generator']['geometry']['A'])
            pair = d['generator']['geometry']['pair']
            pairs, g = engine.rep_pairs(S, A, d['m'])
            self.assertTrue(any(p['i'] == pair['i'] and p['j'] == pair['j'] for p in pairs))
            self.assertEqual(pair['delta'][1], dy)
            self.assertTrue(any(engine.heading(a[0], b[0]) == 'W'
                                for a, b in zip(A[pair['i']:pair['j']], A[pair['i']+1:pair['j']+1])))
            cert = engine.lemma_510(S, [A], A, pair, g)
            self.assertEqual(cert['leaf'], 'P4')
            self.assertEqual(cert['k'], pair['j'])
            self.assertTrue(cert['EC'])
            self.assertFalse(observe.frame_checks(d)['holds'])

    def test_p8a_target_does_not_force_k(self):
        d = G.n2_path_family('p8a-target', frame=False)
        S = harness.from_json(d)
        geo = d['generator']['geometry']
        A, P = word(geo['A']), word(geo['P'])
        cert = engine.lemma_510(S, [A, P], A, geo['pair'], engine.ell_glue(A, S.ell2))
        self.assertEqual((cert['leaf'], cert['k']), ('P4', geo['pair']['j']))
        self.assertNotEqual(cert['k'], cert['i'])
        self.assertEqual(d['generator']['leaf_status'], 'NOT_RUN')

    def test_frame_stem_has_a_literal_escape_and_no_complete_H_claim(self):
        d = G.n2_path_family('diagonal-rep')
        S = harness.from_json(d)
        # The east stem can be repeated beyond the actual true-zone boundary.
        boundary = d['m'] * (d['zone']['N'] + 3)
        run = [((x, 0), 'Run') for x in range(1, boundary+1)]
        self.assertTrue(all(S.bonds(a, b) for a, b in zip([((0,0),'Seed')]+run, run)))
        self.assertFalse(S.inbox(run[-1][0]))
        with self.assertRaisesRegex(RuntimeError, 'census cap'):
            S.census(cap=100, stop_on_zone_exit=False)
        self.assertEqual(d['generator']['geometry']['complete_H'], 'UNSUPPLIED')

    def test_two_seed_roots_are_physical(self):
        d = G.n2_path_family('different-roots')
        S = harness.from_json(d)
        self.assertTrue(observe.frame_checks(d)['checks']['seed_stable_tau1'])
        roots = {p for p, node in S.seed_starts()}
        self.assertEqual(roots, {(0,0),(0,1)})

    def test_new_mutations_change_ports_and_invalidate_geometry(self):
        d = G.n2_path_family('inward-private')
        original = copy.deepcopy(d)
        for op in (mutate.op_private_contact, mutate.op_remove_reentry):
            result = mutate.mutate(d, random.Random(4), op=op, tries=50)
            self.assertIsNotNone(result)
            child, _ = result
            self.assertNotEqual(child['types'], d['types'])
            self.assertTrue(observe.frame_checks(child)['holds'])
            self.assertEqual(child['generator']['geometry']['status'], 'INVALIDATED_BY_MUTATION')
        self.assertEqual(d, original)

    def test_near_miss_contact_edit_changes_actual_native_family(self):
        from sim.mw17.frozen_adapter import load_frozen
        conversion = load_frozen(ROOT/'sim/fixtures/n2-repair/near-miss-d3.json')
        original = conversion.engine_system()
        variants = list(G.n2_near_miss_variants(conversion.legacy))
        expected = [10, 5, 5, 0, 0, 6, 6]
        for d, count in zip(variants, expected):
            S = engine.System(d['name'], d['types'], original.seed,
                              d['h'], d['ell2'], rank=d['rank'],
                              zone=original.zone, m=d['m'])
            H, escapes, dead, prefixes, support = S.census(
                cap=20000, stop_on_zone_exit=False)
            self.assertEqual(len(H), count, d['name'])
            self.assertFalse(escapes)
        # A one-sided private port changes the S3/Ub physical bond.
        changed = variants[1]
        self.assertNotEqual(changed['types']['S3'][0], changed['types']['Ub'][2])
        self.assertEqual(conversion.legacy['types']['S3'][0],
                         conversion.legacy['types']['Ub'][2])

    def test_d8_control_has_actual_complete_H_P8a_and_k_equals_i(self):
        from sim.mw17 import history
        d = G.n2_p8a_control()
        S = harness.from_json(d)
        physical, escapes, _, _, _ = S.census(cap=20000, stop_on_zone_exit=False)
        self.assertEqual(len(physical), 6)
        self.assertFalse(escapes)
        ctx = history.prepare(S, d['m'], census_cap=20000)
        self.assertEqual(ctx['H'], physical)
        calls = [history._cert(ctx, n, p) for n, pairs in enumerate(ctx['pairs'])
                 for p in range(len(pairs))]
        self.assertEqual(len(calls), 13)
        self.assertEqual(sum(c['leaf']=='P8a' for c in calls), 6)
        cert = history._cert(ctx, 2, 0)
        self.assertEqual((cert['leaf'], cert['i'], cert['j'], cert['k']),
                         ('P8a',44,55,44))
        self.assertEqual(tuple(cert['delta']), (10,1))
        self.assertTrue(cert['EC'])
        self.assertFalse(observe.frame_checks(d)['holds'])


if __name__ == '__main__':
    unittest.main()
