"""Literal fixed-table recipe and frame regressions; no production census."""
import copy
import json
import random
import unittest
from _support import ROOT
from sim.mw17 import generators as G, harness, mutate, observe, search


class GeneratorContract(unittest.TestCase):
    def test_five_recipes_final_K_and_geometry(self):
        for name,K in zip('ABCDE',[24,21,25,29,37]):
            d=G.inverse_recipe(name)
            self.assertEqual((d['K_final'],d['zone']['N'],d['h'],d['ell2']),
                             (K,20*(K+1),20,14*K+7))
            self.assertTrue(observe.frame_checks(d)['holds'])
            self.assertEqual(d['generator']['history_status'],'UNSUPPLIED')
            S=harness.from_json(d)
            geo=d['generator']['geometry']
            for field in ('cap_word','older_cap','later_cap','connector'):
                triples=geo.get(field,[])
                word=[((x,y),t) for x,y,t in triples]
                self.assertTrue(all(S.bonds(a,b) for a,b in zip(word,word[1:])),(name,field))
        a=G.inverse_recipe('A')
        self.assertEqual(a['generator']['geometry']['I'],173)
        self.assertEqual(a['generator']['geometry']['I'], (a['ell2']+3)//2)
        self.assertEqual(a['generator']['geometry']['cap_word'][2],[176,2,'TS_B'])

    def test_rank_orders_leave_full_system_unchanged(self):
        a,b=G.inverse_recipe('A',fork_order=0),G.inverse_recipe('A',fork_order=1)
        self.assertEqual((a['types'],a['seed']),(b['types'],b['seed']))
        self.assertLess(a['rank']['TS_B'],a['rank']['TS_C'])
        self.assertGreater(b['rank']['TS_B'],b['rank']['TS_C'])

    def test_370_exact_new_profiles(self):
        models=list(G.two_face_extensions())
        self.assertEqual(len(models),370)
        rows={tuple(d['types']['N2_CAP']) for d in models}
        self.assertEqual(len(rows),370)
        base=G.host_185()
        for d in models:
            self.assertEqual(d['seed'],base['seed'])
            self.assertEqual(d['K_final'],18)
            self.assertEqual(sum(x is not None for x in d['types']['N2_CAP']),2)
            self.assertTrue(all(d['types'][t]==r for t,r in base['types'].items()))

    def test_201_regenerated_at_final_frame(self):
        d=G.host_201()
        geo=G.geometry_201(d)
        self.assertEqual((geo['I'],geo['D'],geo['R']),(145,148,840))
        self.assertEqual((geo['I'],geo['D'],geo['R']),
                         ((d['ell2']+3)//2,(d['ell2']+3)//2+3,2*d['zone']['N']))
        self.assertEqual((len(geo['A']),len(geo['Q']),len(geo['P'])),(866,300,1162))
        S=harness.from_json(d)
        for key in ('A','P'):
            word=[((0,0),'Seed')]+[((x,y),t) for x,y,t in geo[key]]
            self.assertTrue(all(S.bonds(a,b) for a,b in zip(word,word[1:])))
            self.assertEqual(len({p for p,t in word}),len(word))
        golden=json.loads((ROOT/'sim/fixtures/mw17/w2-201/model.json').read_text())
        # Frozen old-line geometry is retained, not a literal-plan oracle.
        self.assertEqual(golden['ell_twice'], d['ell2']+4)
        self.assertNotEqual(geo['A'],golden['A'])
        self.assertNotEqual(geo['P'],golden['P'])

    def test_mutation_reframes_and_invalidates_coordinates(self):
        d=G.inverse_recipe('B')
        saved=copy.deepcopy(d)
        def add_private(parent,rng):
            c=copy.deepcopy(parent)
            c['types']['unused']=['private_new',None,None,None]
            c['rank']['unused']=len(c['rank'])
            return c,'test:add'
        child,_=mutate.mutate(d,random.Random(1),op=add_private,tries=1)
        self.assertEqual(d,saved)
        self.assertEqual(child['K_final'],22)
        self.assertEqual(child['zone']['N'],460)
        self.assertEqual(child['generator']['geometry']['status'],'INVALIDATED_BY_MUTATION')
        def alias(parent,rng):
            c=copy.deepcopy(parent);c['types']['alias']=list(c['types']['H0']);c['rank']['alias']=99
            return c,'test:alias'
        self.assertIsNone(mutate.mutate(d,random.Random(1),op=alias,tries=1))

    def test_fitness_does_not_promote_auxiliary_stops(self):
        self.assertGreater(search.fitness({'admitted_case3_count':1}),
                           search.fitness({'auxiliary_stop_count':100000}))


if __name__=='__main__':unittest.main()
