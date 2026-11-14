"""Fixed tiny path-descendant scan controls, never full assembly closure."""
import unittest
from _support import ROOT
from sim.mw17 import engine, free_face_scan as scan


class FreeFaceScan(unittest.TestCase):
    def test_exit_witness_and_E_F_dedup_unmatched_face(self):
        S=engine.System('free-face',{'seed':('up','unmatched',None,None),
            'ray':('up',None,'up',None)}, {(0,0):'seed'},5,1,box=(0,0,0,1))
        result=scan.scan_free_faces(S,{'E':[],'F':[]},seconds=1)
        self.assertEqual(len(result['bases']),1);self.assertEqual(result['bases'][0]['labels'],['E','F'])
        self.assertEqual(result['counts'],{'ESCAPE':1,'BLOCKED':1,'UNKNOWN':0})
        north=next(r for r in result['faces'] if r['direction']=='N')
        self.assertEqual(north['first_outside'],((0,2),'ray'))
        self.assertEqual(north['new_tiles'],2);self.assertEqual(north['witness_validation'],'MATCH')
        self.assertEqual(len(north['new_tile_path']),2)
        east=next(r for r in result['faces'] if r['direction']=='E')
        self.assertEqual(east['expanded_states'],0)

    def test_top_cut_and_caps_never_blocked_outside_first(self):
        types={'seed':('up',None,None,None),'ray':('up',None,'up',None)}
        S=engine.System('unbounded',types,{(0,0):'seed'},5,1,zone=lambda p:p[0]==0)
        top=scan.scan_free_faces(S,{'O':[]},seconds=1)
        self.assertEqual(top['faces'][0]['status'],'UNKNOWN')
        self.assertIn('IN_ZONE_TOP_FRONTIER',top['faces'][0]['truncations'])
        self.assertFalse(top['complete_face_scan'])
        capped=scan.scan_free_faces(S,{'O':[]},node_cap=1,seconds=1)
        self.assertIn('FACE_STATE_CAP',capped['faces'][0]['truncations'])
        S.inbox=lambda p:p[1]<=1
        outside=scan.scan_free_faces(S,{'O':[]},seconds=1)
        self.assertEqual(outside['faces'][0]['status'],'ESCAPE')
        self.assertEqual(outside['faces'][0]['first_outside'][0],(0,2))

    def test_full_original_base_growth_and_history_caps(self):
        S=engine.System('base',{'seed':('a',None,None,None),'base':('b',None,'a',None),
            'tip':(None,None,'b',None)}, {(0,0):'seed'},4,1,box=(0,0,0,1))
        result=scan.scan_free_faces(S,{'O':[[0,1,'base']]},seconds=1)
        self.assertEqual(result['faces'][0]['status'],'ESCAPE')
        self.assertEqual(result['faces'][0]['new_tile_path'],(((0,2),'tip'),))
        with self.assertRaises(ValueError):
            scan.scan_free_faces(S,{'bad':[[2,1,'base']]},seconds=1)
        S.inbox=lambda p:True
        blocked=scan.scan_free_faces(S,{'O':[[0,1,'base']]},seconds=1)
        self.assertEqual(blocked['faces'][0]['status'],'BLOCKED')
        unknown=scan.scan_free_faces(S,{'O':[]},seconds=1,history_entry_cap=1)
        self.assertEqual(unknown['faces'][0]['status'],'UNKNOWN')
        self.assertIn('OCCUPIED_HISTORY_MEMORY_BUDGET',unknown['faces'][0]['truncations'])

    def test_square_keeps_both_occupied_histories(self):
        S=engine.System('square',{'seed':('a','f',None,None),
            's1':(None,'g',None,'f'),'s2':('h',None,None,'g'),
            's3':('i',None,'h',None),'s4':(None,None,'i',None),
            'root':('d','b','a',None),'east':('c',None,None,'b'),
            'ne':(None,None,'c','e'),'north':(None,'e','d',None)},
            {(0,-1):'seed',(1,-1):'s1',(2,-1):'s2',(2,0):'s3',(2,1):'s4'},4,1,box=(0,2,-1,1))
        r=scan.scan_free_faces(S,{'O':[]},seconds=1)
        self.assertEqual(r['counts'],{'ESCAPE':0,'BLOCKED':1,'UNKNOWN':0})
        # root + two length-three alternatives; typed-position-only visited
        # would incorrectly merge two distinct occupied predecessor histories.
        self.assertEqual(r['faces'][0]['expanded_states'],7)


if __name__=='__main__':unittest.main()
