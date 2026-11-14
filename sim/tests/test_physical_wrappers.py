"""Bounded live-wrapper comparisons against archived test-only predecessors."""
import importlib.machinery
import importlib.util
import random
import sys
import types
import unittest
from _support import ROOT
from sim.reference.policies import select


def load(name,path):
    loader=importlib.machinery.SourceFileLoader(name,str(path))
    spec=importlib.util.spec_from_loader(name,loader)
    module=importlib.util.module_from_spec(spec)
    sys.modules[name]=module
    loader.exec_module(module)
    return module


def tileviz(name,frozen):
    package=types.ModuleType(name)
    package.__path__=[str(ROOT/'tileviz/tileviz')]
    sys.modules[name]=package
    load(name+'.manifest',ROOT/'tileviz/tileviz/manifest.py')
    return load(name+'.atam',ROOT/('sim/fixtures/core/tileviz-atam.py.txt' if frozen else 'tileviz/tileviz/atam.py'))


OLD=tileviz('_frozen_tileviz_test',True)
NEW=tileviz('_live_tileviz_test',False)
OLD_C3=load('_frozen_c3_test',ROOT/'sim/fixtures/core/c3-unified-core.py.txt')
C3_PATH = ROOT / '.tilecc/rebuild/tables/c3_unified_core.py'
NEW_C3 = load('_live_c3_test', C3_PATH) if C3_PATH.is_file() else None


def tv_run(module,rows,seed,temperature=1,dim=2,rng=7):
    tiles=[module.tile(name,**faces) for name,faces in rows]
    system=module.System(tiles,{p:tiles[i] for p,i in seed},temperature,dim)
    return module.Run(system,rng=random.Random(rng))


def tv_choices(run):
    return [(p,t.name,tuple((d,t.glue(d).label,t.glue(d).strength) for d in ('E','W','N','S','U','D')))
            for p,t in run.frontier()]


def c3_objects(module,rows,placed):
    ts=[module.TileType(tuple(r)) for r in rows]
    inv=module.Inventory('fixture',tuple((t,'role') for t in ts))
    manifest=module.Manifest.from_occurrences(module.Occurrence(p,ts[i],'role') for p,i in placed)
    return ts,inv,manifest


def c3_frontier(frontier):
    return [(cell.position,[t.faces for t in cell.candidates]) for cell in frontier.cells]


class CompatibilityWrappers(unittest.TestCase):
    def test_tileviz_all_choices_aliases_names_and_rng_order(self):
        rows=[('seed',{'E':('a',1),'N':('b',1)}),('same',{'W':('a',1)}),
              ('alias',{'W':('a',1)}),('same',{'S':('b',1)})]
        a,b=[tv_run(m,rows,[((0,0,7),0)]) for m in (OLD,NEW)]
        self.assertEqual(tv_choices(a),tv_choices(b))
        for _ in range(3):
            self.assertEqual(a.step(),b.step())
            self.assertEqual(a.history,b.history)
            self.assertEqual(tv_choices(a),tv_choices(b))
        self.assertTrue(b.seed_validation['seed_stable'])

    def test_tileviz_tau2_strength_mismatch_and_chooser(self):
        # Same textual label, unequal strengths coexist and do not bond.
        rows=[('left',{'E':('g',2)}),('right',{'W':('bad',1)}),
              ('good',{'W':('g',2),'E':('different',1)}),('weak',{'W':('g',1)})]
        a,b=[tv_run(m,rows,[((-1,0,0),0),((1,0,0),1)],temperature=2) for m in (OLD,NEW)]
        self.assertEqual(tv_choices(a),tv_choices(b))
        self.assertEqual(a.strength((0,0,0),a.system.tiles[2]),2)
        self.assertEqual(b.strength((0,0,0),b.system.tiles[2]),2)
        self.assertFalse(b.seed_validation['seed_stable'])
        self.assertEqual(b.seed_validation['compatibility_mode'],'legacy-exploratory')
        a.chooser=b.chooser=lambda choices:choices[0]
        self.assertEqual(a.step(),b.step())
        self.assertEqual(a.history,b.history)
        b.system.seed_mode='stable'
        with self.assertRaises(ValueError):NEW.Run(b.system)

    def test_tileviz_cooperation_3d_and_plane_guard(self):
        rows=[('S',{'E':('a',1)}),('U',{'D':('b',1)}),
              ('T',{'W':('a',1),'U':('b',1)})]
        for dim,seed in [(3,[((-1,0,0),0),((0,0,1),1)])]:
            a,b=[tv_run(m,rows,seed,temperature=2,dim=dim) for m in (OLD,NEW)]
            self.assertEqual(tv_choices(a),tv_choices(b))
            self.assertEqual(len(b.frontier()),1)
            self.assertEqual(b.strength((0,0,0),b.system.tiles[2]),2)
        with self.assertRaises(ValueError):
            tv_run(NEW,rows,[((0,0,0),0),((0,0,1),0)],dim=2)

    @unittest.skipIf(NEW_C3 is None, 'Private C3 compatibility wrapper is not distributed; core and tileviz checks remain active')
    def test_c3_complete_incremental_and_parents(self):
        rows=[(None,'a',None,None,None,None),('a','b',None,None,None,None),
              ('b',None,None,None,None,None),(None,None,None,None,None,None)]
        old,new=[c3_objects(m,rows,[((0,0,0),0),((1,1,0),3)]) for m in (OLD_C3,NEW_C3)]
        data=[]
        for m,(ts,inv,before) in zip((OLD_C3,NEW_C3),(old,new)):
            F=m.Frontier.complete(before,inv)
            occurrence=m.Occurrence((1,0,0),ts[1],'role')
            parents=m.positive_parents(occurrence,before)
            after=before.place(occurrence)
            FF=F.after_placement(before,after,occurrence,inv)
            self.assertEqual(c3_frontier(FF),c3_frontier(m.Frontier.complete(after,inv)))
            data.append((c3_frontier(F),parents,c3_frontier(FF)))
        self.assertEqual(data[0],data[1])

    @unittest.skipIf(NEW_C3 is None, 'Private C3 compatibility wrapper is not distributed; core and tileviz checks remain active')
    def test_c3_singleton_and_divergence_policy(self):
        for competing in (False,True):
            rows=[(None,'a',None,None,None,None),('a',None,None,None,None,None)]
            if competing:rows.append(('a',None,None,'z',None,None))
            results=[]
            for m in (OLD_C3,NEW_C3):
                ts,inv,initial=c3_objects(m,rows,[((0,0,0),0)])
                class Adapter:
                    inventory=inv
                    def initial_manifest(self,payload):return initial
                    def schedule(self,payload):return [m.Step('phase',m.Occurrence((1,0,0),ts[1],'role'))]
                result=m.Simulator().run(Adapter(),())
                results.append(([e.kind for e in result.events],len(result.final_state.manifest.occurrences)))
            self.assertEqual(results[0],results[1])
            self.assertEqual(results[1][0],['divergence' if competing else 'attachment'])

    @unittest.skipIf(NEW_C3 is None, 'Private C3 compatibility wrapper is not distributed; core and tileviz checks remain active')
    def test_c3_empty_query_does_not_invent_seed(self):
        for m in (OLD_C3,NEW_C3):
            t=m.TileType((None,)*6)
            inv=m.Inventory('empty-query',((t,'role'),))
            manifest=m.Manifest(())
            self.assertEqual(c3_frontier(m.Frontier.complete(manifest,inv)),[])
            self.assertEqual(m.positive_parents(m.Occurrence((0,0,0),t,'role'),manifest),())

    def test_policies_do_not_change_candidate_legality(self):
        candidates=[3,1]
        outcomes={mode:select(candidates,mode,expected=1) for mode in
                  ('retain_all','fail_fast','choose_min_and_log','expected_singleton')}
        self.assertEqual({r['status'] for r in outcomes.values()},
                         {'RETAIN_ALL','POLICY_ABORT','SELECTED','DIVERGENCE'})
        self.assertTrue(all(r['legal_choices']==candidates for r in outcomes.values()))
        self.assertTrue(all(not r['physical_illegality_claim'] for r in outcomes.values()))
        self.assertEqual(outcomes['choose_min_and_log']['selected'],[1])


if __name__=='__main__':unittest.main()
