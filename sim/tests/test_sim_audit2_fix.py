"""Regressions for the N2-SIM-AUDIT-2 defects D1 (Lemma 5.10 endpoint turn) and D2 (Case-3 guard)."""
import unittest
from _support import ROOT
from sim.mw17 import engine as E
from sim.mw17 import case3_events, case3_literal

HOOK = {
    's0': (None, None, 'a0', None),
    't0': ('a0', 'a1', None, None), 't1': ('a2', None, None, 'a1'), 't2': (None, 'g', 'a2', None),
    't3': ('a4', None, None, 'g'), 't4': ('a14', None, 'a4', 'a5'), 't5': ('a6', 'a5', None, None),
    't6': (None, 'a7', 'a6', None), 't7': (None, 'a8', None, 'a7'), 't8': (None, 'a9', None, 'a8'),
    't9': (None, None, 'a10', 'a9'), 't10': ('a10', None, 'a11', None), 't11': ('a11', 'g', None, None),
    't14': ('a15', None, 'a14', None), 't15': (None, None, 'a15', None)}
A9 = [((0, -1), 't0'), ((1, -1), 't1'), ((1, 0), 't2'), ((2, 0), 't3'), ((2, 1), 't4'), ((1, 1), 't5'),
      ((1, 2), 't6'), ((2, 2), 't7'), ((3, 2), 't8'), ((4, 2), 't9'), ((4, 1), 't10'), ((4, 0), 't11'),
      ((5, 0), 't3'), ((5, 1), 't4'), ((5, 2), 't14'), ((5, 3), 't15')]


def hook_system():
    return E.System('hook', {k: list(v) for k, v in HOOK.items()}, {(0, 0): 's0'}, h=3, ell2=1,
                    box=(-3, 9, -3, 3), m=1, rank={k: n for n, k in enumerate(HOOK)})


class EndpointTurnD1(unittest.TestCase):
    """MW17 L1502-1503: P4's R ranges over j < r <= |Q|-1; the turn at Q's last tile is a member."""

    def setUp(self):
        self.S = hook_system()
        H, *_ = self.S.census(cap=100000, stop_on_zone_exit=False)
        self.H = [r['path'] for r in H]
        self.g = E.ell_glue(A9, 1)
        self.cert = E.lemma_510(self.S, self.H, A9, {'i': 2, 'j': 11, 'delta': (3, 0)}, self.g, box_periods=50)

    def test_pump_geometry(self):
        self.assertEqual(self.cert['Q_len'], 14)
        self.assertEqual(self.cert['z_Q'], ((4, 1), 't5'))

    def test_native_departs_at_last_tile_and_is_in_R(self):
        self.assertGreater(self.cert['Rplus_size'], 0)
        self.assertTrue(any(rec.get('departure_index') == 13 and rec.get('at_end_of_E')
                            for rec in self.cert['Rplus_records']))

    def test_leaf_is_not_p4_and_no_false_conclusion_2_certificate(self):
        self.assertNotEqual(self.cert['leaf'], 'P4')
        self.assertNotIn('E', self.cert)  # P5/P6 (Conclusion 1) issues no enclosing-branch word

    def test_end_to_end_run_issues_no_p4_holds(self):
        d = {'name': 'hook', 'h': 3, 'ell2': 1, 'm': 1, 'note': 'audit KA9',
             'types': {k: list(v) for k, v in HOOK.items()}, 'seed': {'0,0': 's0'},
             'rank': {k: n for n, k in enumerate(HOOK)}, 'zone': {'kind': 'box', 'box': [-3, 9, -3, 3]}}
        out = case3_literal.run(d)
        leaves = [(c['certificate'] or {}).get('leaf') for c in out['E_per_native']]
        self.assertNotIn('P4', leaves)

    def test_any_p4_leaf_blocks_its_native(self):
        # Theorem 5.11 on the simulator's own output: whenever a P4 certificate is issued, E conflicts with A.
        if self.cert['leaf'] == 'P4':
            self.assertTrue(self.cert['E_conflicts_A'])

    def test_conclusion_2ii_checks_the_last_tile_turn(self):
        src = (ROOT / 'sim/mw17/premise_construction.py').read_text()
        self.assertIn('r>len(E)-1', src.replace(' ', ''))
        self.assertNotIn('r>=len(E)-1', src.replace(' ', ''))


class Case3GuardD2(unittest.TestCase):
    """MW17 L1943-1946: if P^{n+1} conflicts with F^{n+1} the step is finished before the case split."""

    def build(self, En):
        W = lambda pts: [(p, 'X') for p in pts]
        Pk = W([(0, 1), (1, 1), (2, 1), (2, 2), (2, 3), (2, 4)])
        Fk = W([(0, 1), (1, 1), (2, 1)]) + [((2, 2), 'Z')]
        Hn = W([(0, 1), (1, 1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)])
        S = E.System('X12', {'X': ['x', 'x', 'x', 'x'], 'Z': ['x', 'x', 'x', 'y']}, {(0, 0): 'X'}, h=4, ell2=1,
                     box=(-20, 20, -20, 20), rank={'X': 0, 'Z': 1})
        alpha = {(0, 0): 'X'}
        alpha.update(dict(Fk))
        return case3_events.inspect_event(S, Hn, En, alpha, [{'stage': 0, 'F': Fk, 'native': Pk}], stage=1)

    def test_conflict_with_F_next_is_not_a_case3_antecedent(self):
        W = lambda pts: [(p, 'X') for p in pts]
        En = W([(0, 1), (1, 1)]) + [((1, 0), 'Z'), ((2, 0), 'X'), ((2, 1), 'Z')]
        ev = self.build(En)
        self.assertEqual(ev['status'], 'NOT_CASE3')
        self.assertFalse(ev['checks']['P_next_not_conflicting_with_F_next'])

    def test_guard_passes_without_the_conflict(self):
        W = lambda pts: [(p, 'X') for p in pts]
        En = W([(0, 1), (1, 1), (1, 0), (2, 0)]) + [((2, 1), 'Z')]
        ev = self.build(En)
        self.assertTrue(ev['checks']['P_next_not_conflicting_with_F_next'])


if __name__ == '__main__':
    unittest.main()
