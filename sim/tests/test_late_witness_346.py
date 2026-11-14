"""346 literal transcription and its first invalid premises; no pair census."""
import json
import unittest

from _support import ROOT
from sim.core import replay_literal, seed_audit
from sim.mw17 import engine, hosts


CASE = json.loads((ROOT / 'sim/fixtures/hosts/late_witness_346.json').read_text())


class LateWitness346Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seed = {(x, y): t for x, y, t in CASE['seed']}
        cls.S = engine.System(CASE['id'], CASE['table_NESW'], cls.seed,
            h=CASE['h'], ell2=CASE['ell2'], box=tuple(CASE['local_box']),
            rank=CASE['rank'], m=CASE['m'])
        cls.O, cls.P = (hosts._word(CASE['displayed_first_h_words'][k]) for k in ('old', 'current'))
        cls.E0, cls.E1 = (hosts._word(CASE[k]) for k in ('retained_reference_E0', 'retained_reference_E1'))

    def test_full_table_seed_and_scope(self):
        self.assertEqual(len(CASE['table_NESW']), 2043)
        self.assertEqual(len({tuple(r) for r in CASE['table_NESW'].values()}), CASE['K'])
        self.assertEqual((len(self.seed), len(CASE['seed_tree_edges'])), (788, 787))
        self.assertTrue(seed_audit(self.S.physical_system)['seed_stable'])
        self.assertIsNone(CASE['N'])
        self.assertEqual(CASE['zone_status'], 'SOURCE_UNSUPPLIED')
        self.assertEqual(CASE['ell2'], -999)
        self.assertEqual(CASE['table_NESW']['A1'], ['o_N', 'p_E', 'a_2', 'q_o'])
        self.assertEqual(CASE['table_NESW']['B1'], [None, 'p_c', 'b_2', 'q_c'])
        self.assertEqual(CASE['table_NESW']['K_o'], [None, 'k_o_in', None, None])
        self.assertEqual(CASE['table_NESW']['K_c'], ['k_c_in', None, None, None])

    def test_literal_lengths_indices_and_internal_paths(self):
        self.assertEqual((len(self.O), len(self.P), len(self.E0), len(self.E1)), (553, 1220, 529, 1335))
        for word in (self.O, self.P, self.E0, self.E1):
            self.assertTrue(all(self.S.bonds(a, b) for a, b in zip(word, word[1:])))
            self.assertTrue(all(self.S.inbox(p) for p, _ in word))
        for word in (self.O, self.E0):
            self.assertEqual(len({p for p, _ in word}), len(word))
        def repeats(word):
            seen, found = {}, []
            for i, (p, _) in enumerate(word):
                if p in seen:
                    found.append((seen[p], i, p))
                else:
                    seen[p] = i
            return found
        # The access already repeats the common corridor. The copied branch
        # introduces a second repeated position in both source-claimed arcs.
        self.assertEqual(repeats(self.P), [(200, 978, (-300, 0))])
        expected = [(200, 978, (-300, 0)), (524, 1314, (10, 8))]
        self.assertEqual(repeats(self.E1), expected)
        self.assertEqual(repeats(hosts._word(CASE['retained_word_F1'])), expected)
        self.assertNotEqual(self.P[200][1], self.P[978][1])
        self.assertNotEqual(self.E1[524][1], self.E1[1314][1])
        self.assertEqual(self.P[987], ((-300, 9), 'I_c'))
        self.assertEqual(self.P[1203], ((-100, 9), 'J_c'))
        self.assertEqual(self.O[516], ((9, 1), 'O_N'))
        self.assertEqual(self.P[516], ((10, 0), 'P_E'))
        self.assertEqual(self.E0[516], ((9, -1), 'A2'))
        for word in (self.O, self.P):
            self.assertEqual(engine.ell_glue(word, self.S.ell2), CASE['selected_ell'])
            self.assertEqual(word[-1][0][1], 20)
            self.assertTrue(all(p[1] < 20 for p, _ in word[:-1]))

    def test_current_word_first_full_seed_collision(self):
        self.assertEqual(hosts.native_validation(self.S, self.O)['status'], 'MATCH')
        native = hosts.native_validation(self.S, self.P)
        self.assertEqual(native['status'], 'UNSUPPLIED')
        self.assertFalse(native['checks']['simple'])
        self.assertFalse(native['checks']['seed_clear'])
        hits = [(i, p, t, self.seed[p]) for i, (p, t) in enumerate(self.P) if p in self.seed]
        self.assertEqual(hits, [(632, (40, -2), 'P_access_40_m2', 'Seed_40_m2')])
        result = replay_literal(self.S.physical_system, self.P)
        self.assertEqual(len(result['retained_word']), 632)
        stop = result['stop']
        self.assertEqual((stop['action'], stop['index'], stop['position'], stop['requested_type'], stop['owner_type']),
            ('WRONG_OWNER', 632, (40, -2), 'P_access_40_m2', 'Seed_40_m2'))

    def test_old_literal_pump_and_current_actual_stop(self):
        old = replay_literal(self.S.physical_system, self.E0)
        self.assertIsNone(old['stop'])
        stopped = replay_literal(self.S.physical_system, self.E0 + [((17, 0), 'A1')])
        self.assertEqual((stopped['stop']['position'], stopped['stop']['owner_type']), ((17, 0), 'K_o'))
        current = replay_literal(self.S.physical_system, self.E1, initial=old['assembly'])
        self.assertEqual((current['stop']['index'], current['stop']['position'], current['stop']['owner_type']),
                         (632, (40, -2), 'Seed_40_m2'))
        claimed = hosts._word(CASE['retained_word_F1'])
        self.assertEqual(len(claimed), 1325)
        self.assertEqual(claimed[-1][0], (15, 3))
        self.assertEqual(self.E1[1325][0], (15, 2))
        self.assertEqual(self.E0[525], ((15, 2), 'A11'))

    def test_current_designated_pair_is_geometrically_hidden(self):
        self.assertTrue(engine.visible(self.O, 500) and engine.visible(self.O, 514))
        self.assertFalse(engine.visible(self.P, 514))
        self.assertFalse(engine.visible(self.P, 987))
        self.assertFalse(engine.visible(self.P, 1203))
        # The source's private access adds blockers beyond the shared corridor.
        self.assertEqual(engine.ray_hit(-599, 9, self.P), [200, 973])
        self.assertEqual(engine.ray_hit(-199, 9, self.P), [400, 773])


if __name__ == '__main__':
    unittest.main()
