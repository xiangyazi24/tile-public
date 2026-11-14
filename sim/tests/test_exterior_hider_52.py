# 5AA2 PREMISE-CHANGE: DB61 Printed ell; MW17 L1196-1198,1786-1788. Frozen bytes retained.
"""Literal S58 support data and small replay expressions, no canonical audit."""
import hashlib
import json
import unittest
from _support import ROOT
from sim.mw17 import exterior_hider_52 as host,hosts,harness,observe,engine


class ExteriorHider52(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path=ROOT/'sim/fixtures/hosts/exterior_hider_52_91b.json'
        cls.raw=json.loads(cls.path.read_text());cls.case=host.literal_case(cls.raw)
        cls.S=harness.from_json(hosts._description(cls.case))
        cls.O,cls.P,cls.V=(hosts._word(cls.raw['paths'][k]) for k in ('O','P','V'))

    def test_published_bytes_and_literal_frame_rank(self):
        self.assertEqual(hashlib.sha256(self.path.read_bytes()).hexdigest(),host.SOURCE['literal_host_sha256'])
        self.assertEqual((len(self.S.types),self.case['N'],self.S.h,self.S.ell2),(52,1060,20,739))
        frame=observe.frame_checks(hosts._description(self.case))
        self.assertFalse(frame['holds'])
        self.assertEqual([k for k,v in frame['checks'].items() if not v], ['ell2_ok'])
        from sim.mw17 import premises
        from sim.mw17.zone_admission import FlippedLZone
        ell=premises.check_ell(self.S.physical_system,FlippedLZone(2,1060),739,{'status':'UNKNOWN'})
        self.assertEqual((ell['status'],ell['required_ell2']),('RELAXED',735))
        self.assertEqual((self.S.rank['Wrong'],self.S.rank['U'],self.S.rank['Actual']),(11,12,13))
        self.assertIsNone(self.S.types['Seed']['N'])

    def test_words_and_genuine_selected_edge_geometry(self):
        for word,index,count in ((self.O,368,2206),(self.P,370,2246),(self.V,368,2206)):
            self.assertEqual(len(word),count)
            self.assertEqual(hosts.native_validation(self.S,word)['status'],'MATCH')
            self.assertEqual(observe._first_h_membership(self.S,word)['status'],'MATCH')
            self.assertTrue(all(self.S.inbox(p) for p,t in word))
            self.assertEqual(engine.ell_glue(word,self.S.ell2),{'index':index,'y':0,'sign':1,'col2':739})

    def test_literal_replay_reverse_side_and_two_q_definitions(self):
        E0=[engine.pump_word(self.O,389,519,n) for n in range(531)]
        E1=[engine.pump_word(self.P,415,507,n) for n in range(533)]
        owners={p:{'kind':'seed'} for p in self.S.seed}
        old,alpha,owners,F0=observe._scan(self.S,self.S.seed,E0,self.O,owners,'stage_F')
        current,beta,owners,F1=observe._scan(self.S,alpha,E1,self.P,owners,'stage_F')
        self.assertEqual((len(F0),len(F1),len(beta)),(531,532,543))
        self.assertEqual(current['new_placements'],11)
        self.assertEqual((current['stop']['index'],current['stop']['owner_type']),(532,'U'))
        stage={'O':self.O,'P':self.P,'old_F':F0,'current_F':F1,'alpha':alpha,'p':370,'f':368,'cutoff':519}
        side=observe.side_relation(self.S,stage,internal_computation=True)
        self.assertEqual(side['original']['status'],'TYPE_PRIORITY')
        self.assertEqual(side['retained']['status'],'GEOMETRIC_TURN')
        self.assertEqual(side['retained']['epsilon_priority_side'],'PRIORITY')
        package=observe.intersection_package(self.S,stage,internal_computation=True)
        self.assertEqual((package['q_original'],package['q_retained']),(532,523))
        self.assertEqual((package['primary']['largest_agreement']['current_index'],package['primary']['largest_agreement']['older_index']),(532,530))
        H=package['primary']['Q']
        self.assertEqual(len(H),2244);self.assertFalse(package['primary']['fields']['ORD2_earlier'])
        self.assertEqual(engine.ray_hit(909,0,H),[551,555])
        self.assertEqual(H[555:557],[((454,-2),'PLowH'),((455,-2),'PLowH')])


if __name__=='__main__':unittest.main()
