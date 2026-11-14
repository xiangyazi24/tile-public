"""Regressions for the ROOT-MEET truth tests (O's P5 continuation meets H's root)."""
import unittest

from _support import ROOT
from sim.mw17 import n2_root_meet as R


def cached(factory):
    cache = {}

    def get():
        if 'v' not in cache:
            cache['v'] = R.run(factory())
        return cache['v']
    return get


D1 = cached(lambda: R.l1(name='D1'))
D2 = cached(lambda: R.l1(name='D2', xc=26))
D3 = cached(lambda: R.l1(name='D3', xc=27, tb='dep16', xb=29))
D5 = cached(lambda: R.l1(name='D5', N=11, xc=34, xb=33))
D7 = cached(lambda: R.l1(name='D7', equal_meet=True, xb=27))
D9 = cached(lambda: R.l2(name='D9'))


class RootMeet(unittest.TestCase):
    def test_d1_configuration_is_realized_and_premises_hold_except_simulation(self):
        row = D1()
        self.assertEqual(row['zone_gate'], 'YES')
        a = R.analyse(row)
        self.assertEqual(a['premises'], dict(
            zone='HOLDS', **{'complete-H': 'HOLDS'}, pair='HOLDS', ell='RELAXED', arm='RELAXED',
            **{'E-construction': 'HOLDS'}, seed='HOLDS', order='HOLDS', simulation='FAILS'))
        self.assertEqual([n['root_tail'] for n in a['natives']], [('O', 'Tb'), ('H', 'Tb'), ('O', 'Ta')])
        self.assertEqual(row['selector_status'], 'COHERENT')

    def test_d1_R_O_meets_H_root_with_unequal_tiles_and_leaves_H_family(self):
        ex, div = R.extremal_probe(D1())
        self.assertEqual([(e['Rplus_size'], e['A_R_tags']) for e in ex],
                         [(2, ('O', 'Ta')), (1, ('H', 'Tb')), (2, ('O', 'Ta'))])
        meet = ex[0]['meets'][0]
        self.assertEqual((meet['tags'], sorted(meet['positions']), meet['equal_types']),
                         (('H', 'Tb'), [(1, 3), (2, 3)], [False, False]))
        self.assertEqual(ex[1]['meets'], [])

    def test_d1_returns_differ_at_the_departure_and_H_is_killed_by_E_O(self):
        row = D1()
        div = R.suffix_divergence(row)[(0, 1)]
        self.assertEqual(div['first_difference_from_class'], 47)
        self.assertEqual([t for _, t in div['tiles']], ['Ta@20,0', 'Tb@21,1'])
        a = R.analyse(row)
        self.assertEqual([n['action'] for n in a['natives']], ['REPLAY', 'SKIP', 'SKIP'])
        self.assertEqual(a['natives'][1]['killer']['position'], [14, 1])
        self.assertEqual(a['natives'][1]['killer']['owner_type'], 'Ta@24,2')
        pair = a['carrier_pairs'][0]
        self.assertEqual((pair['H_live'], pair['b'], pair['mu_H']), (False, 55, 57))
        self.assertEqual(R.conflicts_between(row, 0, 1), [])
        self.assertEqual(R.conflicts_between(row, 1, 2), [(1, 3), (2, 3), (24, 1), (25, 5)])

    def test_P3_is_cut_by_the_common_return_leg_not_by_the_roots(self):
        for x in R.p3_probe(D1()):
            self.assertEqual(x['z_Q'], ((20, 2), 'U6'))
            self.assertFalse(x['z_Q_in_own_root'])

    def test_d2_and_d5_move_the_conflict_with_the_climb_column(self):
        for row, tile in ((D2(), [16, 1]), (D5(), [24, 1])):
            a = R.analyse(row)
            self.assertEqual(a['natives'][1]['action'], 'SKIP')
            self.assertEqual(a['natives'][1]['killer']['position'], tile)
        self.assertEqual(R.analyse(D5())['natives'][0]['E_tail'][-1], ((24, 3), 'Ta@34,4'))

    def test_d3_earlier_departing_tail_beats_R_O_so_the_returns_coincide(self):
        ex, _ = R.extremal_probe(D3())
        self.assertEqual([e['A_R_tags'] for e in ex], [('O', 'Tb'), ('O', 'Tb'), ('H', 'Tb')])
        self.assertTrue(all(not e['meets'] for e in ex))
        self.assertEqual(set(R.suffix_divergence(D3()).values().__iter__().__next__()['tiles']), {None})

    def test_zone_gate_rejects_the_escaping_variants(self):
        for factory in (lambda: R.l1(name='D4', N=11, xc=34, xb=36),
                        lambda: R.l1(name='D6', mimic='U10'),
                        lambda: R.l1(name='D8', equal_meet=True, periodic_row5=True, xb=27),
                        R.l2_nested):
            row = R.run(factory())
            self.assertEqual(row['zone_gate'], 'NO')
            self.assertFalse(row['admitted'])

    def test_d7_equal_tile_meeting_creates_an_unpaired_earlier_native(self):
        row = D7()
        a = R.analyse(row)
        self.assertEqual(a['premises']['pair'], 'FAILS')
        z = [n for n in a['natives'] if n['class']['y'] == 5]
        self.assertEqual(len(z), 2)
        self.assertTrue(all(n['pair'] is None for n in z))
        h = next(n['pos'] for n in a['natives'] if n['root_tail'] == ('H', 'Tb'))
        for n in z:
            self.assertEqual(R.conflicts_between(row, n['pos'], h), [])

    def test_d9_root_walls_cut_P3_at_different_tiles_then_roots_collide(self):
        row = D9()
        p3 = R.p3_probe(row)
        self.assertEqual([(x['Q_len'], x['z_Q'], x['z_Q_in_own_root']) for x in p3],
                         [(75, ((22, 2), 'U9'), True), (68, ((19, 2), 'U6'), True)])
        a = R.analyse(row)
        self.assertEqual([n['action'] for n in a['natives']], ['REPLAY', 'SKIP'])
        self.assertEqual(a['natives'][1]['killer']['position'], [22, 4])

    def test_no_design_enters_the_class(self):
        for name, factory, _ in R.DESIGNS:
            rec = R.record(factory())
            self.assertEqual(rec['literal_class_count'], 0, name)
        self.assertLessEqual(len(R.DESIGNS), 12)


if __name__ == '__main__':
    unittest.main()
