"""Literal connected-blocker construction checks, without a census or family query."""
import json
import unittest
from _support import ROOT
from sim.mw17 import hosts,legal_endpoint_rows as rows,shift4_zs
from sim.core import replay_literal,seed_audit


class LegalEndpointRows(unittest.TestCase):
    def test_materialized_variants_and_seed_geometry(self):
        for n,variant in enumerate(rows.VARIANTS,1):
            model=rows.repair_host(variant)
            self.assertEqual(json.loads((ROOT/'sim/fixtures/hosts/legal-rows'/('461-P%d.json'%n)).read_text()),model)
            self.assertEqual(model['designated_pairs'],{})
            self.assertEqual(model['design']['added_seed_chain'][0],[15,-4])
            self.assertEqual(model['design']['added_seed_chain'][-1],[16,-2 if n==1 else 4])

    def test_old_positive_faces_and_native_full_types_preserved(self):
        base=json.loads(rows.BASE.read_text())
        for variant in rows.VARIANTS:
            model=rows.repair_host(variant)
            for typ,faces in base['table_NESW'].items():
                for d,glue in enumerate(faces):
                    if glue is not None:self.assertEqual(model['table_NESW'][typ][d],glue)
            for word in base['paths'].values():
                for x,y,typ in word:self.assertEqual(model['table_NESW'][typ],base['table_NESW'][typ])

    def test_stable_full_seed_and_positive_native_words(self):
        for variant in rows.VARIANTS:
            model=rows.repair_host(variant);S=shift4_zs.system(model)
            self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
            self.assertTrue(all(S.inbox(p) for p in S.seed))
            self.assertIn((16,-2),S.seed)
            self.assertEqual(S.h,5)
            self.assertGreater(max(p[1] for p in S.seed),S.h)
            for A in model['paths'].values():self.assertEqual(hosts.native_validation(S,hosts._word(A))['status'],'MATCH')

    def test_saved_escape_is_blocked_at_first_seed_intersection(self):
        base=json.loads(rows.BASE.read_text());B=shift4_zs.system(base)
        self.assertIsNone(replay_literal(B.physical_system,rows.saved_east_ray(base))['stop'])
        for variant in rows.VARIANTS:
            model=rows.repair_host(variant);S=shift4_zs.system(model)
            replay=replay_literal(S.physical_system,rows.saved_east_ray(model))
            self.assertEqual((replay['stop']['action'],replay['stop']['index'],replay['stop']['position']),('WRONG_OWNER',25,(16,-2)))
            self.assertEqual(len(replay['retained_word']),25)
            self.assertIn(replay['stop']['position'],S.seed)

    def test_private_seed_bonds_do_not_add_free_positive_roots(self):
        baseline=shift4_zs.system(json.loads(rows.BASE.read_text()))
        roots=lambda S:{(p,tuple(S.types[t][d] for d in 'NESW')) for parent,(p,t) in S.seed_starts()}
        for variant in rows.VARIANTS:self.assertEqual(roots(shift4_zs.system(rows.repair_host(variant))),roots(baseline))

    def test_boundary_continues_past_original_h_and_checks_exit_before_sentinel(self):
        S=rows.engine.System('north-exit',{'Seed':[None,'a',None,None],
            'Root':['b',None,None,'a'],'End':[None,None,'b',None]},
            {(0,0):'Seed'},h=0,ell2=1,box=(0,2,0,0))
        result=rows.path_boundary(S,node_cap=20,seconds=.5)
        self.assertEqual(result['status'],'CHECKED_PATH_EXIT')
        self.assertEqual(result['first_outside_word'][-1][0],(1,1))
        self.assertEqual(result['observer_sentinel_h'],1)
        self.assertEqual(result['path_census']['word_count'],0)
        self.assertEqual(S.h,0)
        self.assertTrue(result['physical_system_identity_same'])

    def test_boundary_complete_dead_paths_are_not_first_height_words(self):
        S=rows.engine.System('dead',{'Seed':[None,'a',None,None],
            'Root':[None,'b',None,'a'],'End':[None,None,None,'b']},
            {(0,0):'Seed'},h=0,ell2=1,box=(0,2,0,0))
        result=rows.path_boundary(S,node_cap=20,seconds=.5)
        self.assertEqual(result['status'],'COMPLETE_PATH_BOUNDARY_NO_EXIT')
        self.assertEqual(result['path_census']['zone_cut_prefixes'],0)
        self.assertEqual(result['path_census']['dead_ends'],1)
        self.assertEqual(result['original_h'],0)

    def test_boundary_cap_never_certifies_no_exit(self):
        S=rows.engine.System('capped',{'Seed':[None,'a',None,None],'Run':[None,'a',None,'a']},
            {(0,0):'Seed'},h=0,ell2=1,box=(0,3,0,0))
        result=rows.path_boundary(S,node_cap=1,seconds=.5)
        self.assertEqual(result['status'],'UNKNOWN_PATH_BOUNDARY_CAP')
        self.assertNotIn('production_boundary_verdict',result)


if __name__=='__main__':unittest.main()
