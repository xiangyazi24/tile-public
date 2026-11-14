import unittest
from _support import ROOT
from sim.mw17 import n2_m1_round2 as M, harness, engine, premises, n2_pair_exhaust as E
from sim.mw17.zone_admission import FlippedLZone, check_simple_path_zone_admission


class M1RoundTwo(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.designs=list(M.designs())
        cls.by_name={d['name']:(d,w) for d,w in cls.designs}

    def test_straight_return_repairs_intersect_opposite_old_segment(self):
        for tag,point in [('west-return-above',(32,-4)),('east-return-above',(40,-1))]:
            d,w=self.by_name['M1R2-'+tag];S=harness.from_json(d)
            report=M.displayed_check(S,w['H'])
            self.assertEqual(report['status'],'REJECTED')
            self.assertIn(point,[tuple(r['position']) for r in report['repeated_sites']])
            pairs,_=engine.rep_pairs(S,w['H'],S.m)
            self.assertEqual(len(pairs),1)

    def test_lower_west_return_hides_repeated_edges(self):
        d,w=self.by_name['M1R2-wide-west-return-below'];S=harness.from_json(d)
        pairs,_=engine.rep_pairs(S,w['H'],S.m)
        self.assertEqual(pairs,[])

    def test_seed_rooted_cap_is_globally_admitted_not_just_displayed(self):
        d,w=self.by_name['M1R2-fold-cap-y14-x111'];S=harness.from_json(d)
        ad=check_simple_path_zone_admission(S.physical_system,FlippedLZone(8,16),path_states_cap=30000,seconds=5)
        self.assertEqual(ad['status'],'YES')
        ctx=E.prepare(d,admission=ad,census_cap=None)
        self.assertTrue(ctx['complete']);self.assertEqual(len(ctx['items']),1)
        for mode in (True,False):
            result=E.exhaust(ctx,skip=mode)
            self.assertEqual(result['status'],'COMPLETE');self.assertEqual(result['assignment_count'],1)
            self.assertFalse(result['target_exists'])
        restored=M.restore_prepared(d,dict(name=d['name'],census=dict(count=1,reasons=[]),pair_calls=E.raw_calls(ctx),admission=ad))
        self.assertTrue(restored['complete']);self.assertEqual(len(restored['calls']),1)
        self.assertEqual(E.exhaust(restored,skip=False)['assignment_count'],1)
        table=E.premise_table(ctx)
        for key in ('zone','complete-H','E-construction','seed','order'):
            self.assertEqual(table[key]['status'],'HOLDS')
        # DB61 pair row / MW17 L1196-1205,1315-1316: unequal receivers are allowed.
        self.assertEqual(table['pair']['status'],'HOLDS')
        self.assertEqual(table['pair']['extra_restrictions'],[])
        self.assertFalse(premises.receiver_profiles_match(
            S.physical_system,ctx['items'][0][1],ctx['domains'][0][0]))
        self.assertTrue(all(all(p['checks'].values()) for p in table['pair']['pairs']))
        self.assertEqual(table['simulation']['status'],'FAILS')

    def test_admitted_graft_empty_domains_never_become_negative_exhaustion(self):
        d,w=self.by_name['M1R2-graft-entry-upper-fold'];S=harness.from_json(d)
        ad=check_simple_path_zone_admission(S.physical_system,FlippedLZone(8,16),path_states_cap=30000,seconds=5)
        self.assertEqual(ad['status'],'YES')
        ctx=E.prepare(d,admission=ad,census_cap=None)
        self.assertEqual(len(ctx['items']),12)
        self.assertEqual(sum(not domain for domain in ctx['domains']),5)
        for mode in (True,False):
            report=E.exhaust(ctx,skip=mode)
            self.assertEqual(report['status'],'INCOMPLETE')
            self.assertIsNone(report['target_exists'])

    def test_grafted_visible_owners_are_simple_first_h(self):
        for d,w in self.designs:
            if not d['name'].startswith('M1R2-graft-'):continue
            with self.subTest(name=d['name']):
                S=harness.from_json(d)
                self.assertEqual(M.displayed_check(S,w['H'])['status'],'MATCH')
                self.assertEqual(w['H'][-1][0][1],S.h)
                self.assertTrue(all(p[1]!=S.h for p,t in w['H'][:-1]))
                pairs,_=engine.rep_pairs(S,w['H'],S.m)
                self.assertTrue(pairs)

    def test_bent_underflow_adds_left_shortcut_even_when_owner_simple(self):
        d,w=self.by_name['M1R2-bent-K-simple-undercut'];S=harness.from_json(d)
        self.assertEqual(M.displayed_check(S,w['H'])['status'],'MATCH')
        q=next(i for i,(a,b) in enumerate(zip(w['H'],w['K'])) if a!=b)
        c=M.contact_shortcuts(S,w['H'],w['K'],after=q)
        self.assertTrue(c['left_count']);self.assertFalse(c['all_right'])
        self.assertTrue(any(w['H'][r['first_difference']-1][0]==(112,7)
                            and w['H'][r['end_H']][0]==(120,-8)
                            for r in c['shortcuts'] if r['side']=='LEFT'))

    def test_opposite_outgoing_steps_have_definite_turn_order(self):
        H=M.walk([(0,0),(2,0),(2,1),(4,1),(4,0),(5,0)])
        K=M.walk([(0,0),(2,0),(2,-1),(4,-1),(4,0),(5,0)])
        d,w=M.compile_paths('opposite-forks',H,K,{})
        c=M.contact_shortcuts(harness.from_json(d),w['H'],w['K'])
        self.assertTrue(c['all_right'])
        self.assertTrue(any(r['turn'].get('incoming')=='E'
                            and r['turn'].get('H_out')=='N'
                            and r['turn'].get('shortcut_out')=='S'
                            and r['turn']['H_rank']==0 and r['turn']['shortcut_rank']==2
                            for r in c['shortcuts']))
        shared=next(t for p,t in w['K'] if p==(2,0))
        d['types']['physical-alias']=list(d['types'][shared]);d['rank']['physical-alias']=len(d['rank'])
        aliased=[(p,'physical-alias' if p==(2,0) else t) for p,t in w['K']]
        c=M.contact_shortcuts(harness.from_json(d),w['H'],aliased)
        self.assertTrue(c['all_right'])

    def test_vertical_displacement_variants_retain_literal_visible_pair(self):
        for tag,dy in [('rising-H-period',1),('falling-H-period',-1)]:
            d,w=self.by_name['M1R2-graft-'+tag];S=harness.from_json(d)
            pairs,_=engine.rep_pairs(S,w['H'],S.m)
            self.assertTrue(any(engine.sub(w['H'][p['j']][0],w['H'][p['i']][0])==(24,dy) for p in pairs))


if __name__=='__main__':unittest.main()
