import unittest
from _support import ROOT
from sim.mw17 import n2_m1_construct as M, harness, engine
from sim.mw17.zone_admission import FlippedLZone
from sim.core import validate_word
class M1Construction(unittest.TestCase):
    def test_arithmetic_both_signs(self):
        z=FlippedLZone(4,16)
        for x in range(64,76):
            for dx in (-13,-12,12,13):
                for dy in (-12,0,12):
                    r=M.high_tail_obstruction(z,(x,20),(dx,dy))
                    self.assertTrue(r['hypotheses']);self.assertTrue(r['outside']);self.assertTrue(r['implication'])
    def test_threshold_material(self):
        r=M.high_tail_obstruction(FlippedLZone(4,16),(64,7),(-12,0))
        self.assertFalse(r['hypotheses']);self.assertFalse(r['outside'])
    def test_physical_prefix_motif_has_no_native_credit(self):
        d,w=M.build(extra_contact=False);s=harness.from_json(d)
        self.assertEqual(validate_word(s.physical_system,((0,0),s.seed[(0,0)]),w['H'])['status'],'MATCH')
        ps,_=engine.rep_pairs(s,w['H'],s.m);gs=[M.geometry(s,w['H'],w['O'],p) for p in ps]
        self.assertEqual(ps,[])
        self.assertNotEqual(w['H'][-1][0][1],s.h)
    def test_prefix_not_native(self):
        d,w=M.build(extra_contact=False);s=harness.from_json(d);ps,_=engine.rep_pairs(s,w['H'],s.m)
        self.assertEqual(ps,[]);self.assertNotEqual(w['H'][-1][0][1],s.h)
    def test_visibility_repair_crosses_earlier_entry(self):
        d,w=M.build(extra_contact=False,return_above=True);s=harness.from_json(d)
        ps,_=engine.rep_pairs(s,w['H'],s.m)
        self.assertTrue(ps)
        with self.assertRaises(ValueError):
            validate_word(s.physical_system,((0,0),s.seed[(0,0)]),w['H'])
    def test_entire_splice_is_validated(self):
        s=engine.System('linear',{'S':[None,'g',None,None],'R':[None,'g',None,'g']},{(0,0):'S'},40,3,box=(0,9,-4,40),m=4)
        h=[((1,0),'R'),((2,0),'R'),((3,0),'R')]
        good=M.translated_hybrid(s,h,h,0,0,1,(1,0),seed_parent=((0,0),'S'))
        self.assertEqual(good['status'],'MATCH')
        bad=M.translated_hybrid(s,[h[0],h[1],h[0]],h,0,0,1,(1,0),seed_parent=((0,0),'S'))
        self.assertEqual(bad['status'],'REJECTED')
    def test_seam_required(self):
        d,w=M.build();s=harness.from_json(d)
        r=M.translated_hybrid(s,w['H'],w['O'],0,0,1,(12,0),seed_parent=((0,0),s.seed[(0,0)]))
        self.assertEqual(r['reason'],'typed translation seam')
if __name__=='__main__':unittest.main()
