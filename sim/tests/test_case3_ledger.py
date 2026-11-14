"""Case-3 ledger: shared call/T1/geometry/splice functions and the host fixtures.

Geometry cases are exact coordinate checks (421p Claims 6.1-6.2 skeletons for the
visibility line). Fixture cases pin measurements of the 418-L2 host that the
earlier support oracle recorded (418-support/summary.txt): old designated call P8a
over complete local H, legal strict current P4, an earlier compatible local-H word
first differing at index 47, and an old-family member in the closure.
"""
import types
import unittest
from _support import ROOT
from sim.mw17 import c3_ledger, engine, history, hosts, observe, rep_choice_zo3, shift4_zs, splice_closure

HOSTS = ROOT / 'sim/fixtures/hosts/case3-ledger'


def toy(rows):
    return types.SimpleNamespace(types={t: dict(zip('NESW', r)) for t, r in rows.items()})


def word(points, t='A'):
    return [((x, y), t) for x, y in points]


class Geometry(unittest.TestCase):
    def test_point_in_closed_curve(self):
        square = [(0, 0), (2, 0), (2, 2), (0, 2)]
        self.assertEqual(observe.point_in_closed_curve(square, (1, 1)), 'INSIDE')
        self.assertEqual(observe.point_in_closed_curve(square, (2, 1)), 'BOUNDARY')
        self.assertEqual(observe.point_in_closed_curve(square, (3, 1)), 'OUTSIDE')
        self.assertEqual(observe.point_in_closed_curve(square, (0.5, 1.5)), 'INSIDE')

    def test_native_loop_and_ray_edges(self):
        E = word([(0, 0), (1, 0), (1, 1), (0, 1)])
        loop = observe.native_loop(E, ((0, 0), 'A'), 2)
        self.assertTrue(loop['simple'] and loop['native']); self.assertEqual(loop['owner_index'], 0)
        self.assertIsNone(observe.native_loop(E, ((5, 5), 'A'), 2))
        self.assertEqual(observe.loop_edges_on_south_ray(loop['vertices'], 1, 3), [0, 2])
        self.assertEqual(observe.loop_edges_on_south_ray(loop['vertices'], 1, 1), [0])

    def test_late_pair_needs_entry_then_exit_after_contact(self):
        P = word([(2, 5), (2, 4), (2, 3), (2, 2), (1, 2), (1, 1), (2, 1), (3, 1), (3, 2)])
        rays = observe.old_ray_crossings(P, 3, 3, 1, +1)
        self.assertEqual([r['direction'] for r in rays['crossings']], ['W', 'E'])
        self.assertTrue(rays['LATE'])
        self.assertFalse(observe.old_ray_crossings(P, 3, 3, 9, +1)['LATE'])
        self.assertFalse(observe.old_ray_crossings(P, 3, 3, 1, -1)['LATE'])

    def test_visibility_line_421p_claims_6_1_and_6_2(self):
        pts = [(-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4)] + [(7, y) for y in range(5, 12)]
        P = word(pts)
        p, k = 0, 9
        s = observe.visibility_line_sides(P, p, k, [(2, 0), (3, 0), (6, 0), (6, 1), (2, 4)])
        self.assertEqual(s['status'], 'MEASURED')
        self.assertEqual(s['sides'], ['V', 'V', 'U', 'U', 'ON'])

    def test_contacts_bigons_and_fork_side(self):
        S = toy({'A': ['a', 'a', 'a', 'a'], 'B': ['b', 'b', 'b', 'b']})
        F = word([(0, 0), (1, 0), (2, 0), (3, 0)])
        P = word([(0, 0), (1, 0), (1, 1), (2, 1), (2, 0), (3, 0)])
        self.assertEqual(observe.typed_contacts(S, P, F), [(0, 0), (1, 1), (4, 2), (5, 3)])
        runs, bigons = observe.contact_bigons(S, P, F)
        self.assertEqual(len(runs), 2); self.assertEqual(bigons[0]['order'], 'FORWARD')

    def test_branch_departures(self):
        S = toy({'A': ['a', 'a', 'a', 'a']})
        E = word([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)])
        z = ((5, 0), 'A')
        owner = word([(0, 0), (1, 0), (2, 0), (3, 0), (3, 1)])
        d = observe.branch_departures(S, word([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]), E, 1, 4, z, +1)
        self.assertEqual(d['first']['kind'], 'OWNER_STEP')
        north = observe.branch_departures(S, owner, E, 1, 4, z, +1)
        south = observe.branch_departures(S, word([(0, 0), (1, 0), (2, 0), (3, 0), (3, -1)]), E, 1, 4, z, +1)
        self.assertEqual({north['last']['kind'], south['last']['kind']}, {'PRIORITY', 'STRICT_NONPRIORITY'})


class Splices(unittest.TestCase):
    def test_pieces_and_forms(self):
        S = toy({'A': ['a', 'a', 'a', 'a'], 'N': ['n', 'n', 'n', 'n']})
        P = word([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)])
        F = word([(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)])
        lens = P[:2] + F[2:5] + P[3:]
        pieces = splice_closure.word_pieces(S, lens, {'P': P, 'F_O': F})
        self.assertEqual(pieces, [('P', 0, 1), ('F_O', 2, 4), ('P', 3, 5)])
        self.assertEqual(splice_closure.splice_form(pieces, 1), 'ONE_CONTACT_SPLICE')
        self.assertEqual(splice_closure.splice_form(pieces, 0), 'TWO_CONTACT_LENS')
        self.assertEqual(splice_closure.splice_form([('P', 0, 3), ('shift:P-Delta_O', 2, 4)], 1), 'PERIOD_SHIFT')
        new = splice_closure.word_pieces(S, P[:2] + [((9, 9), 'N')], {'P': P})
        self.assertEqual(new[-1], ('NEW', None, None))


class Calls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.model = hosts.load_case3_host(HOSTS / '418-L2.json')
        cls.S = shift4_zs.system(cls.model)
        cls.O, cls.P = (hosts._word(cls.model['paths'][k]) for k in 'OP')
        cls.pair = engine.rep_pairs(cls.S, cls.O, cls.S.m)[0][0]

    def test_bounded_call_delegation(self):
        a = history.lemma_510_bounded(self.S, [self.O, self.P], self.O, self.pair)
        b = rep_choice_zo3.call_with_bounds(self.S, [self.O, self.P], self.O, self.pair)
        self.assertEqual(a[1], b[1]); self.assertEqual(a[0]['leaf'], b[0]['leaf']); self.assertEqual(a[0]['leaf'], 'P4')

    def test_old_call_changes_over_complete_local_H(self):
        c, log, added = history.call_at_complete_local_H(self.S, self.O, self.pair, [self.O, self.P])
        self.assertEqual(c['call_scope'], 'COMPLETE_LOCAL_H'); self.assertEqual(c['leaf'], 'P8a'); self.assertEqual(len(added), 1)
        self.assertEqual(log[-1]['status'], 'EXHAUSTED')

    def test_family_search_exhausts_an_empty_family(self):
        c, _ = history.lemma_510_bounded(self.S, [self.O, self.P], self.P, engine.rep_pairs(self.S, self.P, self.S.m)[0][-1])
        st, w, stats = history.family_member_search(self.S, c['Q'], c['z_Q'], c['j'], engine.ell_glue(self.P, self.S.ell2), c['eps'])
        self.assertEqual(st, 'EXHAUSTED'); self.assertIsNone(w)

    def test_period_shift_splices_are_proper_rooted_words(self):
        found, first, capped = splice_closure.period_shift_splices(self.S, self.P, tuple(self.pair['delta']))
        self.assertFalse(capped)
        self.assertGreaterEqual(first, 1)
        self.assertTrue(any(w['first_seam'] == [46, 67] for w in found))
        for w in found:
            self.assertTrue(splice_closure.admit(self.S, w['word'])['admitted'])
            self.assertNotEqual([n[0] for n in w['word']], [n[0] for n in self.P])

    def test_earlier_compatible_word(self):
        c, _ = history.lemma_510_bounded(self.S, [self.O, self.P], self.O, self.pair)
        alpha, installed, rows = c3_ledger.build_stage(self.S, ['O', 'P'], {'O': self.O, 'P': self.P}, {'O': c})
        st, w, stats = history.earlier_compatible_word(self.S, self.P, alpha)
        self.assertEqual(st, 'FOUND'); self.assertEqual(stats['first_difference'], 47); self.assertTrue(stats['order_H_W_first'])
        self.assertTrue(observe._compatible(self.S, alpha, w))


class Fixtures(unittest.TestCase):
    def test_every_host_fixture_loads(self):
        paths = hosts.case3_host_paths()
        self.assertGreaterEqual(len(paths), 25)
        for path in paths:
            model = hosts.load_case3_host(path)
            self.assertIn('O', model['paths']); self.assertIn('P', model['paths'])
            shift4_zs.system(model)

    def test_ledger_record_of_418_L2(self):
        rec = c3_ledger.evaluate(hosts.load_case3_host(HOSTS / '418-L2.json'))
        # The index-47 period-shift word also precedes O (history order) and differs before the fork,
        # so T1_post_fork stays clear: the 418 T1 is a pre-fork word, not a stage-specific terminal.
        self.assertEqual(rec['kill']['fired'], ['R_old_leaf_changes', 'R_history_order', 'T1_local_H', 'T1_period_shift', 'T2_old_family'])
        self.assertIs(rec['fields']['T1_post_fork']['fires'], False)
        self.assertEqual(rec['fields']['T1_period_shift']['value']['terminal'][0]['first_seam'], [46, 67])
        self.assertIn('A_P_blocked', rec['kill']['actual_stage_fired'])
        self.assertEqual(rec['fields']['G_cell']['value'], 'COMPLETE_NON_NESTED')
        self.assertEqual(rec['fields']['G_first_departure']['value'], 'OWNER_STEP')

    def test_matrix_cover_and_universal(self):
        F = c3_ledger.FIELDS
        def row(i, fired):
            return {'id': i, 'kill': {'cell': 'X', 'survivor_stage_I': not fired, 'fired': fired},
                    'fields': {n: {'fires': n in fired, 'status': 'MEASURED'} for n, g, d in F}}
        mx = c3_ledger.matrix([row('a', ['T1_lens', 'R_P_blocked']), row('b', ['T1_lens']), row('c', ['T3_conflict'])])
        self.assertEqual(mx['universal_fields']['all_hosts'], [])
        self.assertEqual(mx['minimum_cover']['size'], 2); self.assertIn(['T1_lens', 'T3_conflict'], mx['minimum_cover']['covers'])
        self.assertEqual(c3_ledger.matrix([row('a', [])])['survivors'], ['a'])


if __name__ == '__main__':
    unittest.main()
