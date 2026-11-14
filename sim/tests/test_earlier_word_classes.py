"""Tiny literal tables for the four earlier-word labels (473 step 1)."""
import unittest
from _support import ROOT
from sim.mw17 import earlier_word_classes as C, shift4_zs, hosts
from sim.mw17.copied_period import compile_host

FRAME = {'m': 1, 'h': 3, 'ell2': 1, 'zone': {'kind': 'box', 'box': [-2, 6, -2, 4]}}


def host(words, edit=None):
    m = compile_host('tiny', words, {n: 0 for n in words}, [((0, 0), 'Sd')], [], FRAME, {}, designate=False)
    if edit:
        edit(m['table_NESW'])
    S = shift4_zs.system(m)
    return S, C.NamedIndex(S, {n: hosts._word(w) for n, w in m['paths'].items()})


class EarlierWordClasses(unittest.TestCase):
    def test_chord_uses_only_one_path(self):
        N = [((1, 0), 'A'), ((1, 1), 'B'), ((2, 1), 'C'), ((2, 0), 'D'), ((3, 0), 'E')]
        def chord(t):
            t['A'][1] = 'chord'; t['D'][3] = 'chord'
        S, ix = host({'N': N}, chord)
        r = C.classify_word(S, ix, [N[0], N[3], N[4]])
        self.assertEqual(r['label'], 'CHORD')
        self.assertEqual(r['shortcut_bonds'], [{'index': 0, 'path_indices': [0, 3]}])
        self.assertTrue(r['all_shortcuts_nonconsecutive'])

    def test_port_leak_from_other_occurrence(self):
        N1 = [((1, 0), 'A'), ((2, 0), 'T'), ((2, 1), 'U')]
        N2 = [((1, 0), 'A'), ((1, 1), 'B'), ((1, 2), 'T'), ((2, 2), 'V')]
        S, ix = host({'N1': N1, 'N2': N2})
        r = C.classify_word(S, ix, [((1, 0), 'A'), ((2, 0), 'T'), ((3, 0), 'V')])
        self.assertEqual(r['label'], 'PORT_LEAK')
        self.assertEqual((r['leak_side'], r['leak_face_dir'], r['leak_site']), ('from', 'E', [2, 0]))
        self.assertEqual(r['donor_offsets'], [[1, -2]])

    def test_pump_is_translated_copy_of_same_path_pair(self):
        N = [((1, 0), 'T'), ((2, 0), 'B'), ((3, 0), 'T'), ((3, 1), 'C')]
        S, ix = host({'N': N})
        r = C.classify_word(S, ix, [((1, 0), 'T'), ((1, 1), 'C')])
        self.assertEqual(r['label'], 'PUMP')
        self.assertEqual(r['pump']['translation'], [-2, 0])
        self.assertEqual(r['pump']['pair'], [0, 2])

    def test_native_splice_is_other(self):
        N1 = [((1, 0), 'A'), ((1, 1), 'B'), ((1, 2), 'C')]
        N2 = [((1, 0), 'A'), ((2, 0), 'D'), ((2, 1), 'E'), ((1, 1), 'B'), ((0, 1), 'F')]
        S, ix = host({'N1': N1, 'N2': N2})
        r = C.classify_word(S, ix, [((1, 0), 'A'), ((1, 1), 'B'), ((0, 1), 'F')])
        self.assertEqual((r['label'], r['detail']), ('OTHER', 'NATIVE_SPLICE'))
        self.assertEqual(r['non_native_bonds'], [])


if __name__ == '__main__':
    unittest.main()
