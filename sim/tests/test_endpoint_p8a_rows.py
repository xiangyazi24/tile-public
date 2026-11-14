"""Literal routes/ports for the fixed endpoint attempts, without family search."""
import json
import unittest
from _support import ROOT
from sim.mw17 import copied_period,endpoint_p8a_rows as rows,engine,hosts,observe,shift4_zs
from sim.core import seed_audit


class EndpointAttempts(unittest.TestCase):
    def test_materialized_models_match_constructor(self):
        for x in (12,13,14):
            p=ROOT/'sim/fixtures/hosts/carrier-rows'/('460-P%d.json'%x)
            self.assertEqual(json.loads(p.read_text()),rows.endpoint_host(x))

    def test_native_paths_seed_and_frame_scope(self):
        for x in (12,13,14):
            model=rows.endpoint_host(x);S=shift4_zs.system(model)
            for r in rows.native_fields(model).values():
                self.assertEqual(r['native']['status'],'MATCH')
                self.assertEqual(r['first_h']['status'],'MATCH')
            self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
            self.assertIn((15,-3),S.seed)
            self.assertGreater(max(p[1] for p in S.seed),S.h)
            self.assertEqual(model['designated_pairs'],{})

    def test_current_pair_and_old_hider_fields(self):
        for x in (12,13,14):
            m=rows.endpoint_host(x);S=shift4_zs.system(m);O=hosts._word(m['paths']['O']);P=hosts._word(m['paths']['P'])
            i=next(n for n,(p,t) in enumerate(P) if p==(4,0));j=next(n for n,(p,t) in enumerate(P) if p==(10,-2))
            self.assertIsNone(observe.pair_fields(S,P,i,j)['first_failed'])
            oldj=next(n for n,(p,t) in enumerate(O) if p==(7,0))
            self.assertFalse(engine.visible(P,oldj))
            self.assertLess(i,oldj);self.assertGreaterEqual(j,12)

    def test_receiver_alias_and_backward_collision_coordinates(self):
        for x in (12,13,14):
            m=rows.endpoint_host(x);P=hosts._word(m['paths']['P']);source=next(n for n,(p,t) in enumerate(P) if p==(5,0));receiver=next(n for n,(p,t) in enumerate(P) if p==(11,-2))
            self.assertEqual(P[source][1],P[receiver][1])
            self.assertEqual(engine.sub((x,0),(6,-2)),(x-6,2))
            self.assertIn((x-6,0),[p for p,t in P[:13]])

    def test_backward_full_P_contact_is_not_a_GROW_blocker(self):
        for x in (12,13):
            m=rows.endpoint_host(x);S=shift4_zs.system(m);P=hosts._word(m['paths']['P'])
            i=next(n for n,(p,t) in enumerate(P) if p==(4,0))
            j=next(n for n,(p,t) in enumerate(P) if p==(10,-2))
            tail=[(engine.sub(p,(6,-2)),t) for p,t in P[j+1:]]
            W,stop=engine.grow(S,P[:i+1],tail,engine.ell_glue(P,S.ell2))
            self.assertIn((x-6,0),[p for p,t in W])
            self.assertNotIn((x-6,0),[p for p,t in P[:i+1]])
            self.assertEqual((stop['kind'],stop['with'],stop['tile'][0]),('collision','seed',(x-6,1)))


if __name__=='__main__':unittest.main()
