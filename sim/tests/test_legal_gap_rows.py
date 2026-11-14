"""Construction-only tests for the two authorized singleton-seed repairs."""
import json
import unittest
from _support import ROOT
from sim.mw17 import legal_gap_rows as L, gap_exit, hosts, shift4_zs, observe
from sim.mw17.copied_period import fixture_text


class LegalGapRows(unittest.TestCase):
    def test_exact_seed_frame_and_native_words(self):
        for v in ('C1','C2'):
            m=L.build(v);S=shift4_zs.system(m)
            self.assertEqual(m['seed'],[[0,0,'SingletonSeed']])
            self.assertEqual(m['ell2'],3)
            self.assertEqual(m['designated_pairs'],{})
            self.assertTrue(m['design']['seed_cross_ok'])
            self.assertEqual(m['design']['seed_to_ell_gap'],1.5)
            self.assertEqual(m['design']['required_seed_to_ell_gap'],4*m['K']+1)
            self.assertTrue(all(2*x<m['ell2'] for x,y,t in m['seed']))
            for n,w in m['paths'].items():
                self.assertEqual(hosts.native_validation(S,hosts._word(w))['status'],'MATCH', (v,n))
            original=(gap_exit.p8a_words_g4 if v=='C1' else gap_exit.p8a_words_g5)()
            for n in ('O','AR','P'):
                self.assertEqual(m['paths'][n],[[x+4,y,t] for (x,y),t in original[n]])

    def test_forced_fulltype_contact_and_private_prelude(self):
        for v in ('C1','C2'):
            m=L.build(v);S=shift4_zs.system(m)
            W={tuple(q[:2]):q[2] for q in m['paths']['W']}
            for n in ('O','P'):
                t=next(t for x,y,t in m['paths'][n] if (x,y)==(-2,5))
                self.assertEqual(S.types[W[(-2,5)]],S.types[t])
            self.assertEqual(sum(t.startswith('CW') for x,y,t in m['paths']['W'][:10]),9)

    def test_literal_fixtures(self):
        for v in ('C1','C2','C3'):
            p=ROOT/'sim/fixtures/hosts/legal-rows'/('461-'+v+'.json')
            self.assertEqual(p.read_text(),fixture_text(L.build(v)))

    def test_C3_gap_and_positive_missing_ell_member(self):
        from sim.mw17 import engine
        from sim.core import replay_literal
        m=L.build('C3');S=shift4_zs.system(m);w=L.short_approach_word(m)
        self.assertEqual(m['seed'],[[0,0,'SingletonSeed']])
        self.assertTrue(m['design']['seed_cross_ok'])
        self.assertGreaterEqual(m['design']['seed_to_ell_gap'],4*m['K']+1)
        for name,path in m['paths'].items():
            self.assertEqual(hosts.native_validation(S,hosts._word(path))['status'],'MATCH',name)
        self.assertEqual(hosts.native_validation(S,w)['status'],'MATCH')
        self.assertEqual(observe._first_h_membership(S,w)['status'],'MATCH')
        self.assertTrue(all(S.inbox(p) for p,t in w))
        self.assertIsNone(engine.ell_glue(w,S.ell2))
        self.assertIsNone(replay_literal(S.physical_system,w,initial=dict(S.seed))['stop'])
