"""Physical source checks for the round-two shared-tail constructions."""
import unittest
from _support import ROOT
from sim.mw17 import harness
from sim.mw17.n2_m2_round2 import (
    analytic_shared_tail, folded_shared_tail, load_base, merge_junctions,
    physical_word_check, share_fold_junction)


class RoundTwoConstructionTests(unittest.TestCase):
    def test_low_analytic_tail_preserves_actual_source_native(self):
        base=load_base()
        d=analytic_shared_tail(base,low=True)
        self.assertEqual(d['seed'],base['seed'])
        self.assertEqual(d['generator']['displayed_Y_validation']['status'],'MATCH')
        word=d['generator']['displayed_Y_word']
        self.assertEqual(word[-1][0],(204,120))
        points={p for p,t in word}
        self.assertNotIn((132,-9),points)
        self.assertNotIn((132,-10),points)
        self.assertIn((133,-10),points)
        self.assertIn((134,-10),points)

    def test_upper_analytic_control_has_detected_source_repeat(self):
        d=analytic_shared_tail(load_base())
        self.assertEqual(d['generator']['displayed_Y_validation']['status'],'INVALID')
        self.assertEqual(d['generator']['displayed_Y_validation']['stop']['index'],639)

    def test_receiver_is_same_full_tile_at_both_pair_edges(self):
        d=analytic_shared_tail(load_base(),low=True)
        word=d['generator']['tail']
        at={tuple(p):t for p,t in word}
        self.assertEqual(at[(96,-8)],at[(132,-8)])
        row=d['types'][at[(96,-8)]]
        self.assertIsNotNone(row[1])
        self.assertIsNotNone(row[2])
        self.assertEqual(row[3],'R2Arepeat')

    def test_southern_guard_has_positive_simple_first_height_native(self):
        d=analytic_shared_tail(load_base(),guard=True,low=True,guard_south=True)
        self.assertEqual(d['generator']['displayed_Y_validation']['status'],'MATCH')
        self.assertEqual(d['generator']['displayed_Z_validation']['status'],'MATCH')
        Z=d['generator']['displayed_Z_word']
        self.assertEqual(Z[-1][0],(212,120))
        self.assertEqual(sum(p[1]==120 for p,t in Z),1)

    def test_fold_junction_unifies_approach_and_has_geometric_fork(self):
        d=share_fold_junction(folded_shared_tail(load_base()))
        first,second=d['generator']['repeat_indices']
        length=d['generator']['common_straight_length']
        fork=d['types'][f'R2T{first+length}']
        self.assertIsNotNone(fork[0])
        self.assertIsNotNone(fork[1])
        self.assertNotIn(f'R2T{second+length}',d['types'])

    def test_incompatible_union_is_rejected(self):
        with self.assertRaises(ValueError):
            merge_junctions(load_base(),[('G014','G025')])


if __name__=='__main__':
    unittest.main()
