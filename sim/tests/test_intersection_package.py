"""Finite intersections/splices are distinct from actual Case-3 stage premises."""
import unittest
from _support import ROOT
from sim.mw17 import engine,observe


class IntersectionPackage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        O=[(0,0),(1,0),(1,1),(2,1),(2,2),(2,3)]
        P=[(0,0),(1,0),(2,0),(2,1),(3,1),(3,2),(2,2),(2,3)]
        coords=list(dict.fromkeys([(0,-1)]+O+P));ids={p:'T'+str(n) for n,p in enumerate(coords)}
        rows={t:[None]*4 for t in ids.values()};edges={}
        for path in ([(0,-1)]+O,[(0,-1)]+P):
            for a,b in zip(path,path[1:]):
                d='NESW'.index(engine.heading(a,b));label=edges.setdefault((a,b),'g'+str(len(edges)))
                rows[ids[a]][d]=label;rows[ids[b]][(d+2)%4]=label
        cls.S=engine.System('intersection',rows,{(0,-1):ids[(0,-1)]},3,1,box=(-1,4,-1,3))
        cls.O=[(p,ids[p]) for p in O];cls.P=[(p,ids[p]) for p in P]

    def stage(self,F):
        alpha=dict(self.S.seed);alpha.update(F)
        return {'P':self.P,'O':self.O,'old_F':F,'p':0,'f':0,'alpha':alpha}

    def test_largest_agreement_splice_fields_and_scope(self):
        r=observe.intersection_package(self.S,self.stage(self.O[:5]),internal_computation=True)
        self.assertEqual((r['q_original'],r['q_retained']),(2,2))
        self.assertEqual([(a['current_index'],a['older_index']) for a in r['primary']['agreements']],[(3,3),(6,4)])
        self.assertEqual(r['primary']['largest_agreement']['current_index'],6)
        self.assertEqual(r['primary']['Q'],self.O)
        f=r['primary']['fields']
        for key in ('positive_adjacent_chain','position_simple','seed_anchored','seed_clear','grows_from_original_seed','first_height','alpha_compatible','ORD2_earlier'):
            self.assertTrue(f[key],key)
        self.assertTrue(r['all_Q_fields']);self.assertEqual(r['actual_scope'],'UNSUPPLIED')
        self.assertIsNone(r['admitted_INV_contradiction'])

    def test_retained_exhaustion_distinct_and_no_suffix_intersection(self):
        r=observe.intersection_package(self.S,self.stage(self.O[:2]),internal_computation=True)
        self.assertEqual(r['q_original'],2);self.assertIsNone(r['q_retained'])
        self.assertTrue(r['divergence_retained']['older_exhausted'])
        self.assertFalse(r['agreement_exists']);self.assertIsNone(r['primary']['Q'])
        self.assertEqual(r['alternate_retained']['status'],'UNSUPPLIED')
        self.assertEqual(observe.intersection_package(self.S,{},internal_computation=True)['status'],'UNSUPPLIED')

    def test_identical_splice_not_earlier_and_alias_fulltype_agreement(self):
        r=observe.intersection_package(self.S,self.stage(self.P[:-1]),internal_computation=True)
        self.assertEqual(r['primary']['Q'],self.P)
        self.assertFalse(r['primary']['fields']['ORD2_earlier'])
        rows={t:tuple(r[d] for d in 'NESW') for t,r in self.S.types.items()}
        rows['alias']=rows[self.O[3][1]]
        S=engine.System('alias-intersection',rows,self.S.seed,3,1,box=self.S.box)
        F=list(self.O[:5]);F[3]=(F[3][0],'alias')
        stage=self.stage(F)
        r=observe.intersection_package(S,stage,internal_computation=True)
        self.assertEqual(r['primary']['agreements'][0]['older_type'],'alias')
        self.assertTrue(r['primary']['fields']['physical_identity_unambiguous'])
        canonical=observe.intersection_package(S,self.stage(self.O[:5]),internal_computation=True)
        self.assertEqual(r['primary']['fields']['ORD2_earlier'], canonical['primary']['fields']['ORD2_earlier'])


if __name__=='__main__':unittest.main()
