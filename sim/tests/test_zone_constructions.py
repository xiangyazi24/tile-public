"""The enlargement preserves physical edges; geometric rejection stays explicit."""
import copy
import json
import unittest
from _support import ROOT
from sim.mw17 import engine, harness
from sim.mw17.zone_constructions import (enlarge_frozen, transform_word,
                                         construction_pilot, replay_exit)


class ZoneConstructions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = json.loads((ROOT/'sim/fixtures/n2-repair/near-miss-d3.json').read_text())

    def test_inventory_not_metadata_scaling(self):
        before = copy.deepcopy(self.source)
        d,tr = enlarge_frozen(self.source,12)
        self.assertEqual(self.source,before)
        self.assertGreater(len(d['types']),len(self.source['tiles']))
        self.assertEqual(d['zone']['N'],10*len({tuple(r) for r in d['types'].values()}))
        self.assertEqual(d['h'],120)
        self.assertEqual(d['seed'],{'0,11':'seed'})
        P=transform_word([((0,0),'seed'),((1,0),'c1'),((2,0),'c2')],tr)
        self.assertEqual(len(P),9)
        r=replay_exit(d,P[1:],seed_parent=P[0])
        self.assertTrue(r['legal'])
        self.assertIsNone(r['first_exit'])
        # Reverse traversal must use the same physical intermediate inventory.
        Q=transform_word([((2,0),'c2'),((1,0),'c1'),((0,0),'seed')],tr)
        self.assertEqual(Q,list(reversed(P)))

    def test_visible_pair_pass_does_not_hide_geometric_exit(self):
        r=construction_pilot(self.source,12)
        self.assertEqual(r['source_H_count'],10)
        self.assertFalse(r['enlarged_H_complete'])
        self.assertEqual(r['global_status'],'REJECTED')
        O=r['source_derived_words'][0]
        self.assertTrue(O['replay']['legal'])
        self.assertTrue(O['replay']['endpoint_h'])
        self.assertEqual(O['replay']['first_exit']['node'][0],(136,24))
        self.assertGreater(O['REP_count'],0)
        self.assertTrue(all(all(c['fields'].values()) for c in O['pair_checks']))
        self.assertTrue(any(w['REP_count']==0 for w in r['source_derived_words']))
        self.assertEqual(r['target_activated'],'UNMEASURED')

    def test_replay_does_not_cut_off_at_zone_wall(self):
        d={'name':'exit','types':{'S':[None,'g',None,None],
           'T':[None,'g',None,'g']},'seed':{'0,0':'S'},'m':8,'h':80,'ell2':3,
           'zone':{'kind':'flippedL','m':8,'N':20}}
        P=[((x,0),'T') for x in range(1,187)]
        r=replay_exit(d,P,seed_parent=((0,0),'S'))
        self.assertTrue(r['legal'])
        self.assertEqual(r['first_exit']['node'][0],(184,0))
        bad=P[:3]+[P[0]]
        self.assertFalse(replay_exit(d,bad,seed_parent=((0,0),'S'))['legal'])


if __name__=='__main__':
    unittest.main()
