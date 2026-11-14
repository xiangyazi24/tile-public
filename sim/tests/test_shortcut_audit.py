"""Literal trace/shortcut scope controls, not a population search."""
import unittest
from _support import ROOT
from sim.mw17 import shortcut_audit as A,engine


class ShortcutAudit(unittest.TestCase):
    def test_seed_height_exclusion_and_agree_not_fresh_birth(self):
        S=engine.System('tiny',{'S':(None,'g',None,'g'),'T':(None,None,None,'g')},
                        [((0,0),'S'),((1,0),'S')],0,1,box=(-1,4,-1,1))
        r,alpha=A.checked_trace(S,[((2,0),'T'),((2,0),'T')])
        self.assertEqual(r['fresh_births'],1);self.assertEqual(r['agree_entries'],1)
        self.assertEqual(len(r['seed_at_h']),2);self.assertEqual(r['nonseed_at_h'],[(2,0)])
        self.assertFalse(r['no_nonseed_h'])
        r,_=A.checked_trace(S,[])
        self.assertTrue(r['no_nonseed_h']);self.assertFalse(r['all_assembly_no_h'])

    def test_equal_pair_glue_does_not_imply_shortcut_is_terminal(self):
        # The alternative receiver binds, but its east port admits another tile.
        S=engine.System('tiny',{'S':(None,'p',None,None),'A':(None,'q',None,'p'),
                                'B':(None,'r',None,'p'),'C':(None,None,None,'r')},
                        [((0,0),'S')],5,1,box=(-1,8,-1,6))
        r,_=A.checked_trace(S,[((1,0),'B')])
        self.assertEqual(r['status'],'MATCH');self.assertFalse(r['terminal'])
        self.assertTrue(any(x['position']==(2,0) and x['type']=='C' for x in r['global_frontier']))

    def test_model_normalization_only_excludes_descriptive_fields(self):
        base={'seed':[[0,0,'S']],'table_NESW':{'S':[None,'g',None,None]},'h':5}
        annotated=dict(base,design={'note':'annotation'},schema_version='format1')
        self.assertTrue(A.models_equal(base,annotated))
        self.assertFalse(A.models_equal(base,dict(annotated,seed=[[1,0,'S']])))
        self.assertFalse(A.models_equal(base,dict(annotated,table_NESW={'S':[None,'other',None,None]})))
        self.assertFalse(A.models_equal(base,dict(annotated,h=6)))
