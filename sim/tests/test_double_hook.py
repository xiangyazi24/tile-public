# 5AA2 PREMISE-CHANGE: DB61 Printed ell; MW17 L1196-1198,1786-1788. Frozen bytes retained.
"""DOUBLE-HOOK-25 (S-P189, 321) fixture, frame, displayed words, and the 322 sec.13 hybrid-owner record."""
import json
import unittest
from _support import ROOT
from sim.mw17 import hosts,harness,observe,engine

CASE=json.loads((ROOT/'sim/fixtures/hosts/double_hook_25_321.json').read_text())
WORDS={k:hosts._word(w) for k,w in CASE['displayed_first_h_words'].items()}


class DoubleHookFixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.d=hosts._description(CASE);cls.S=harness.from_json(cls.d)

    def test_frame_seed_cross(self):
        fc=observe.frame_checks(self.d)
        self.assertEqual((fc['K_final'],fc['m'],fc['N'],fc['h'],fc['ell2']),(25,2,520,20,361))
        self.assertEqual(fc['ell2']/2,180.5)
        self.assertFalse(fc['holds'])
        self.assertEqual([k for k,v in fc['checks'].items() if not v], ['ell2_ok'])
        from sim.mw17 import premises
        from sim.mw17.zone_admission import FlippedLZone
        ell = premises.check_ell(self.S.physical_system, FlippedLZone(2, fc['N']), self.S.ell2, {'status':'UNKNOWN'})
        self.assertEqual(ell['status'], 'RELAXED')
        self.assertEqual(ell['required_ell2'], self.S.ell2 - 4)
        self.assertTrue(fc['checks']['seed_stable_tau1'] and fc['checks']['seed_cross_ok'])
        self.assertEqual(len(CASE['table_NESW']),25)

    def test_displayed_words_legal_simple_first_height_in_Z(self):
        for name,expected in (('old',1068),('current',1070),('W_dot_S52',1068)):
            P=WORDS[name];self.assertEqual(len(P),expected)
            self.assertEqual(hosts.native_validation(self.S,P)['status'],'MATCH')
            self.assertEqual(len({p for p,t in P}),len(P))
            self.assertTrue(all(self.S.inbox(p) for p,t in P))
            self.assertEqual(P[-1][0][1],self.S.h);self.assertTrue(all(p[1]<self.S.h for p,t in P[:-1]))
            g=engine.ell_glue(P,self.S.ell2);self.assertEqual((g['index'],g['y'],g['sign']),(179,0,1))

    def test_key_sites(self):
        old,cur=WORDS['old'],WORDS['current']
        self.assertEqual(old[495],((488,0),'OldTail'));self.assertEqual(cur[497],((488,0),'Target'))
        self.assertEqual(old[494],((487,0),'G1'));self.assertEqual(cur[496],((487,0),'G1'))

    def test_hybrid_owner_record_on_displayed_stage(self):
        S=self.S;old,cur=WORDS['old'],WORDS['current']
        g=engine.ell_glue(old,S.ell2)
        c_old=engine.lemma_510(S,[old,cur],old,{'i':192,'j':494,'delta':(295,-1)},g)
        c_cur=engine.lemma_510(S,[old,cur],cur,{'i':221,'j':496,'delta':(265,0)},g)
        for c in (c_old,c_cur):self.assertEqual(c['leaf'],'P4')
        E=c_old['E'];self.assertEqual(len(E),496);self.assertEqual(E[495],((488,0),'Target'))
        alpha=dict(S.seed);alpha.update(dict(E))
        stop={'position':[488,0],'owner_type':'Target','index':497,'requested_type':'B1'}
        self.assertEqual(c_cur['E'][497],((488,0),'B1'))
        rec=observe.hybrid_owner_record(S,stage=1,item_pos=1,old_record_id=['ORD2',0,0],old_call_id='c0',P=cur,E=E,F=E,
            kappa=c_old['k'],z=c_old['z'],g=g,stop=stop,alpha=alpha,scope={'H_scope':'DISCOVERED_SUBSET'})
        s=rec['stop']
        self.assertEqual((s['owner_class'],s['a_P_index'],s['r_old_reference_index'],s['kappa'],s['r_minus_kappa']),
                         ('AGREES_WITH_P',497,495,494,1))
        self.assertTrue(s['owner_equals_P_at_a'])
        cl=rec['clearance']
        self.assertEqual(cl['global_last_contact'],{'a_star':497,'r_star':495});self.assertEqual(cl['r_star_minus_kappa'],1)
        self.assertEqual(cl['later_intersections_P_after_a_with_E_to_r'],[])
        self.assertTrue(cl['literal_W_simple'] and cl['last_contact_W_simple'])
        cb=rec['candidate_branch']
        self.assertEqual((cb['incoming'],cb['reference_outgoing'],cb['P_outgoing']),('E','N','E'))
        self.assertTrue(cb['strict_epsilon_later'] and cb['lowest_ell_match'] and cb['first_height'] and cb['in_Z'])
        self.assertEqual(cb['cutoff_ray_crossing_count'],0)
        self.assertTrue(cb['candidate_of_old_call_family'] and cb['scfpe1_local'])
        kb=rec['kernel_branch']
        self.assertEqual(kb['endpoint_t'],498);self.assertTrue(kb['alpha_compatible'] and kb['support_subset'])
        self.assertTrue(kb['conditions_K1_K7']['seed_anchored_positive_simple_nowhere_h'])
        self.assertEqual(kb['JJ_witness_status'],'UNSUPPLIED')
        self.assertEqual(rec['scope'],{'H_scope':'DISCOVERED_SUBSET'})
        self.assertEqual(list(rec),['identity','stop','clearance','candidate_branch','kernel_branch','status','scope'])

    def test_disconnected_translated_hybrid_is_not_seed_anchored(self):
        S=self.S;old,cur=WORDS['old'],WORDS['current']
        g=engine.ell_glue(old,S.ell2)
        cert=engine.lemma_510(S,[old,cur],old,{'i':192,'j':494,'delta':(295,-1)},g)
        shift=lambda w:[((p[0]+10,p[1]),t) for p,t in w]
        P,E=shift(cur),shift(cert['E']);z=shift([cert['z']])[0]
        alpha=dict(S.seed);alpha.update(E)
        rec=observe.hybrid_owner_record(S,stage=1,item_pos=1,old_record_id='translated',old_call_id=None,
            P=P,E=E,F=E,kappa=cert['k'],z=z,g=engine.ell_glue(shift(old),S.ell2),
            stop={'position':[498,0],'owner_type':'Target','index':497,'requested_type':'B1'},alpha=alpha)
        R=E[:496]+[P[498]]
        self.assertEqual(len({p for p,t in R}),len(R))
        self.assertTrue(all(S.bonds(a,b) for a,b in zip(R,R[1:])))
        self.assertTrue(all(p[1]!=S.h for p,t in R))
        self.assertFalse(any(S.bonds(parent,R[0]) for parent in S.seed.items()))
        self.assertFalse(rec['kernel_branch']['conditions_K1_K7']['seed_anchored_positive_simple_nowhere_h'])
        self.assertFalse(rec['kernel_branch']['scfpe2_local'])

    def test_off_P_owner_gives_no_contact(self):
        S=self.S;old,cur=WORDS['old'],WORDS['current']
        g=engine.ell_glue(old,S.ell2)
        E=old[:496]
        rec=observe.hybrid_owner_record(S,stage=1,item_pos=1,old_record_id=None,old_call_id=None,P=cur,E=E,F=E,
            kappa=494,z=old[496],g=g,stop={'position':[0,5],'owner_type':'Seed','index':3,'requested_type':'Run'},alpha=dict(S.seed))
        self.assertEqual(rec['stop']['owner_class'],'OFF_P');self.assertEqual(rec['status'],'NO_AGREEING_OWNER_CONTACT')


if __name__=='__main__':
    unittest.main()
