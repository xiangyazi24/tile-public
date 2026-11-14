"""Tiny 314 policy boundaries; no large fixture or catalogue census."""
import unittest
from _support import oracle
from sim.mw17 import engine
from sim.core import validate_trace


class PathPolicy(unittest.TestCase):
    def pair(self,types,seed,h=1,box=(-3,3,-3,3),rank=None):
        args=('policy-control',types,seed,h,-1)
        return engine.System(*args,box=box,rank=rank),oracle().System(*args,box=box,rank=rank)

    def test_seedparent_same_word_multiplicity(self):
        types={'L':[None,'g','l',None],'B':['h',None,None,'b'],
               'C':['l','b',None,None],'T':[None,'e','h','g'],
               'U':['n',None,None,'e'],'V':[None,None,'n',None]}
        S,O=self.pair(types,{(-1,0):'L',(0,-1):'B',(-1,-1):'C'})
        H=S.census(cap=50)[0]; legacy=O.census(cap=50)[0]
        self.assertEqual(len(H),1)  # MW17 416-437: paths, not seed-parent witnesses.
        self.assertEqual(len(legacy),2)
        self.assertEqual(H[0]['path'],legacy[0]['path'])
        self.assertEqual(legacy[0]['path'],legacy[1]['path'])
        self.assertNotEqual(legacy[0]['seed_parent'],legacy[1]['seed_parent'])

    def test_exact_capped_dfs_prefix_and_alias_rank_policy(self):
        types={'S':[None,'g',None,None],'A':[None,'g',None,'g'],'Alias':[None,'g',None,'g']}
        S,O=self.pair(types,{(0,0):'S'},h=1,box=(0,4,-1,1),rank={'S':2,'A':1,'Alias':0})
        # Frozen symbolic implementation is an oracle only after explicit physical
        # quotienting; alias multiplicity is the defect, not a DFS invariant.
        O=oracle().System(S.name,{t:tuple(r[d] for d in 'NESW') for t,r in S.types.items()},
                          S.seed,S.h,S.ell2,box=S.box,rank=S.rank)
        import inspect
        sinbox,oinbox=S.inbox,O.inbox
        for cap in (1,2,3,5,12):
            traces=[[],[]]
            def wrap(original,log):
                def inbox(p):
                    frame=inspect.currentframe().f_back
                    log.append((frame.f_locals['parent'],tuple(frame.f_locals['path'])))
                    return original(p)
                return inbox
            S.inbox,O.inbox=wrap(sinbox,traces[0]),wrap(oinbox,traces[1])
            def result(system):
                try:return ('RETURN',system.census(cap=cap))
                except RuntimeError as error:return ('CAP',str(error))
            self.assertEqual(result(S),result(O));self.assertEqual(traces[0],traces[1])
        S.inbox,O.inbox=sinbox,oinbox
        self.assertEqual(S.rank,O.rank)
        alpha={(0,0):'S',(1,0):'Alias'}
        self.assertEqual(engine.replay(S,alpha,[((1,0),'A')]),
                         ([((1,0),'A')],{(0,0):'S',(1,0):'A'}))

    def test_outside_before_h_and_dead_end(self):
        S,O=self.pair({'S':[None,'g',None,None],'T':[None,None,None,'g']},{(0,0):'S'},h=0,box=(0,0,0,0))
        r=S.census(cap=20);self.assertEqual(r,O.census(cap=20))
        self.assertEqual(len(r[0]),0);self.assertEqual(len(r[1]),1)
        D,DO=self.pair({'S':[None,'g',None,None],'T':[None,None,None,'g']},{(0,0):'S'},h=2)
        self.assertEqual(D.census(cap=20),DO.census(cap=20));self.assertEqual(len(D.census(cap=20)[2]),1)

    def test_agree_then_birth_and_wrong_owner_zero(self):
        S,O=self.pair({'S':[None,'a',None,None],'A':[None,'b',None,'a'],
                      'B':[None,None,None,'b'],'Wrong':['inert',None,None,'a']},{(0,0):'S'})
        word=[((1,0),'A'),((2,0),'B')];alpha={(0,0):'S',(1,0):'A'}
        self.assertEqual(engine.replay(S,alpha,word),oracle().replay(O,alpha,word))
        self.assertEqual(validate_trace(S.physical_system,word,initial=alpha,allow_agree=True)['actions'],['AGREE','GROW'])
        bad={(0,0):'S',(1,0):'Wrong'}
        self.assertEqual(engine.replay(S,bad,word)[0],[])

    def test_position_repeat_remains_path_rejection(self):
        types={'S':['d','a',None,None],'A':['b',None,None,'a'],
               'B':[None,None,'b','c'],'C':[None,'c','d',None]}
        S,O=self.pair(types,{(0,0):'S'},h=3)
        r=S.census(cap=50);self.assertEqual(r,O.census(cap=50))
        self.assertEqual(len(r[0]),0);self.assertEqual(len(r[1]),0)
        self.assertTrue(all(len({p for p,t in z})==len(z) for z in r[2]))
