"""Small default scope: PC1 full path census; D8 capped path parity; fixed words.

The thirteen long G3 fixtures are deliberately NOT run by this local suite.
"""
import json
import unittest
from unittest.mock import patch
from _support import ROOT, oracle
from sim.mw17 import engine, harness, history, ord2, ssselect, _g3_builder, fixtures
from sim.core import validate_word


def old_system(source, old):
    return old.System(source.name,{n:tuple(row[s] for s in 'NESW') for n,row in source.types.items()},
                      source.seed,source.h,source.ell2,box=source.box,rank=source.rank,
                      note=source.note,zone=source.zone,m=source.m)


def clean(value):
    if isinstance(value,dict):return {k:clean(v) for k,v in value.items() if k not in {'seconds','_provenance'}}
    if isinstance(value,(list,tuple)):return [clean(v) for v in value]
    return value


class LegacyParity(unittest.TestCase):
    def test_engine_source_policy_unchanged(self):
        # The frozen engine2 order is explicit legacy; printed order is tested separately.
        import ast
        old=oracle()
        a=ast.parse((ROOT/'sim/fixtures/mw17/oracle/engine2.py.txt').read_text())
        b=ast.parse((ROOT/'sim/mw17/engine.py').read_text())
        funcs=lambda t:{n.name:ast.dump(n,include_attributes=False) for n in t.body if isinstance(n,ast.FunctionDef)}
        # DB61 repairs intentionally change policy; keep the frozen geometry kernels
        # bit-for-bit, and test changed contracts behaviorally below (not sourcehash self-comparison).
        untouched_names=('add','sub','heading','turn_rank','hedges','visible','ray_hit',
                         'ell_glue','later','maximum','grow','pump_word','gamma_edges',
                         'reachable','availability','one_seam_diagnostic','analyse_residual',
                         'base_words_of','summarise','dump')
        for name in untouched_names:
            self.assertEqual(funcs(a)[name],funcs(b)[name],name)
        legacy=next(n for n in b.body if isinstance(n,ast.FunctionDef) and n.name=='legacy_order_H')
        legacy.name='order_H'
        frozen=next(n for n in a.body if isinstance(n,ast.FunctionDef) and n.name=='order_H')
        self.assertEqual(ast.dump(frozen,include_attributes=False),ast.dump(legacy,include_attributes=False))
        ca=next(n for n in a.body if isinstance(n,ast.ClassDef));cb=next(n for n in b.body if isinstance(n,ast.ClassDef))
        # census has an explicit opt-in outside-zone mode. Default ordering and
        # return data are compared against the oracle here and in test_hosts.
        untouched=lambda c:{n.name:ast.dump(n,include_attributes=False) for n in c.body if isinstance(n,ast.FunctionDef) and n.name not in {'__init__','bonds','successors','seed_starts','census','canonical_word','port','code','global_zone_admission'}}
        self.assertEqual(untouched(ca),untouched(cb))
        self.assertIs(history.X.replay,engine.replay)
        self.assertIs(ord2.X.replay,engine.replay)
        self.assertIs(ssselect.X.replay,engine.replay)

    def test_pc1_full_census_and_history(self):
        old=oracle();S=_g3_builder.PC1();O=old_system(S,old)
        self.assertEqual(S.census(cap=2000),O.census(cap=2000))
        with patch.object(engine,'order_H',engine.legacy_order_H):
            repaired=engine.run_instance(S,m=1,census_cap=2000)
            frozen=old.run_instance(O,m=1,census_cap=2000)
        # First-h enumeration is not global containment (DB61 zone row), and
        # a missing record halts SOURCE_EVERY_E (MW17 1865-1878,1936-1968).
        for key in ('prefixes','H_count','escape_paths','dead_ends','producible_positions'):
            self.assertEqual(repaired['census'][key],frozen['census'][key])
        self.assertIsNone(repaired['census']['globally_confined'])
        self.assertEqual(repaired['census']['global_status'],'UNKNOWN')
        self.assertEqual(repaired['schedule'],'SOURCE_EVERY_E')
        self.assertEqual(repaired['history_status'],'UNAVAILABLE')
        self.assertEqual(repaired['history'],[{'stage':0,'no_record':True,'status':'UNAVAILABLE'}])
        self.assertEqual(repaired['paths'][0]['REP_pairs_count'],0)
        self.assertEqual(repaired['paths'][1]['REP_pairs_first'],
                         [{'i':1,'j':18,'delta':(3,0),'label':'g','extra_restrictions':[]}])

    def test_d8_bounded_census_and_matching_orders(self):
        # A cap comparison is not a completeness assertion for arbitrary systems.
        old=oracle();S=fixtures.system('d8');O=old_system(S,old)
        self.assertEqual(S.census(cap=400),O.census(cap=400))
        self.assertEqual(list(S.seed_starts()),list(O.seed_starts()))
        for p,t in list(S.seed.items()):self.assertEqual(list(S.successors((p,t))),list(O.successors((p,t))))

    def test_plan_distinct_profiles_and_legacy_aliases(self):
        d={'types':{'A':[None,'g',None,None],'B':[None,'g',None,None]},'seed':{'0,0':'A'},
           'rank':{'A':1,'B':0},'m':2,'h':20,'ell2':39,'zone':{'kind':'flippedL','m':2,'N':'plan'}}
        legacy=harness.from_json(d);self.assertEqual(legacy.rank,{'A':0})
        d['plan']=True;harness.apply_plan(d)
        self.assertEqual(d['ell2'],21);self.assertEqual(harness.resolve(d)['zone']['N'],40)
        self.assertFalse(harness.plan_constants(d)['full_row_identity']['injective'])
        with self.assertRaises(ValueError):harness.from_json(d)
        d['plan']=False;d['types']['A'][0]=0
        with self.assertRaises(ValueError):harness.from_json(d)

    def test_202_deletion_word(self):
        S=fixtures.system('w2-201');d=fixtures.read('w2-201/deletion-result-202.json')['literal_SCFPE3']
        word=fixtures.word(d['word']);parent=next(iter(S.seed.items()))
        validate_word(S.physical_system,parent,word)
        self.assertEqual(len(word),694);self.assertEqual(word[-1],((690,4),'UpV'))
        self.assertTrue(all(S.inbox(p) for p,t in word[:-1]));self.assertFalse(S.inbox(word[-1][0]))

    def test_302_first_owner(self):
        S=fixtures.system('w2-201');d=fixtures.read('w2-201/model.json')
        A=fixtures.word(d['A'])
        Q=fixtures.word(d['Q'])
        P=fixtures.word(d['P'])
        e,c,u,r,q=303,303,148,148,452;v=(150,-1)
        U=[((x-v[0],y-v[1]),t) for (x,y),t in P[e+1:]]
        B=U[r::-1]+Q[u:c+1]+P[e+1:q+1]
        self.assertEqual(B[0][1],B[-1][1]);self.assertEqual(B[-1][0],P[q][0])
        initial=dict(S.seed)
        for p,t in Q+P[:q+1]:
            self.assertIn(initial.get(p,t),[t]);initial[p]=t
        placed=[];previous=P[q];stop=None
        for (x,y),t in B[1:]:
            proposal=((x+v[0],y+v[1]),t)
            self.assertTrue(S.bonds(previous,proposal),(previous,proposal))
            if proposal[0] in initial and initial[proposal[0]]!=t:
                stop=(proposal,initial[proposal[0]]);break
            if proposal[0] not in initial:initial[proposal[0]]=t;placed.append(proposal)
            previous=proposal
        self.assertEqual(stop,(((298,1),'C'),'DownLeft'));self.assertEqual(placed,[])

if __name__=='__main__':unittest.main()
