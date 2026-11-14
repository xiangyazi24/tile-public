"""Fixed explicit table/words/portal checks, not closure or policy science."""
import json
import unittest
from collections import Counter
from _support import ROOT
from sim.mw17 import shift4_zs as shift,engine,hosts,observe,rep_choice_zo3 as choices
from sim.core import replay_literal


class Shift4Fixture(unittest.TestCase):
    def load(self):
        case=json.loads((ROOT/'sim/fixtures/hosts/shift4_postfork_zs.json').read_text())
        return case,shift.system(case),{k:hosts._word(v) for k,v in case['paths'].items()}

    def test_fixture_matches_compiler_and_only_declared_type_identifications(self):
        case,S,words=self.load();self.assertEqual(case,shift.make_fixture())
        self.assertEqual(len(case['table_NESW']),case['K'])
        at=lambda name,pos:next(t for p,t in words[name] if p==pos)
        self.assertEqual(at('O',(1,0)),at('O',(7,0)))
        self.assertEqual(at('O',(5,-1)),at('P',(11,-1)))
        self.assertNotEqual(at('O',(9,0)),at('P',(9,0)))
        self.assertEqual(case['table_NESW']['T'],[None,'e','s','a'])
        self.assertTrue(all(case['table_NESW']['Portal'][n] for n in (0,2)))

    def test_native_words_first_height_box_and_internal_selected_edge(self):
        case,S,words=self.load()
        for A in words.values():
            self.assertEqual(hosts.native_validation(S,A)['status'],'MATCH')
            self.assertEqual(observe._first_h_membership(S,A)['status'],'MATCH')
            self.assertTrue(all(S.inbox(p) for p,t in A))
            g=engine.ell_glue(A,S.ell2)
            self.assertEqual([A[g['index']][0],A[g['index']+1][0]],[(-3,6),(-2,6)])
            self.assertEqual(g['sign'],1)

    def test_old_REP_and_literal_one_step_shift_vertical_failure(self):
        case,S,words=self.load();O=words['O'];pair=case['designated_pairs']['old']
        pairs,g=engine.rep_pairs(S,O,S.m)
        self.assertEqual([(p['i'],p['j']) for p in pairs],[(pair['i'],pair['j'])])
        shifted=choices.six_properties(S,O,{'i':pair['i']+1,'j':pair['j']+1})
        self.assertEqual(next(n for n,v in enumerate(shifted['checks'].values(),1) if not v),4)
        self.assertEqual(engine.heading(O[pair['i']+1][0],O[pair['i']+2][0]),'S')
        self.assertEqual(engine.heading(O[pair['j']+1][0],O[pair['j']+2][0]),'E')
        repeats=Counter((direction,S.port(O[n][1],direction)) for n,col,y,direction in engine.hedges(O))
        self.assertEqual([(key,count) for key,count in repeats.items() if count>1],[(('E','a'),2)])

    def test_literal_old_pump_is_compatible_through_typed_portal(self):
        case,S,words=self.load();O,P=words['O'],words['P'];pair=case['designated_pairs']['old'];i,j=pair['i'],pair['j']
        E=[engine.pump_word(O,i,j,n) for n in range(j+8)]
        self.assertEqual(E[-1][0],(12,-1));self.assertEqual(engine.pump_word(O,i,j,j+8)[0],(12,0))
        self.assertEqual(hosts.native_validation(S,E)['status'],'MATCH')
        replay=replay_literal(S.physical_system,E)
        self.assertIsNone(replay['stop']);self.assertEqual(len(replay['retained_word']),len(E))
        self.assertFalse(observe._compatible(S,replay['assembly'],O))
        self.assertTrue(observe._compatible(S,replay['assembly'],P))
        self.assertIn(((11,-1),'Portal'),E)
        U=next(t for p,t in O if p==(8,0))
        self.assertIn(((2,0),U),list(S.successors(((1,0),'T'))))


if __name__=='__main__':unittest.main()
