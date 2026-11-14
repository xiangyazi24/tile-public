# 5AA2 DEFECT-ENCODED: DB61 Conflict / type identity; MW17 L316-318,441-444.
"""C9 local turn comparison; never a global side or curve certificate."""
import unittest
from _support import ROOT
from sim.mw17 import engine,observe


class SideRelation(unittest.TestCase):
    def make(self,O,P):
        coords=list(dict.fromkeys([(0,-1)]+O+P));names={p:'T'+str(n) for n,p in enumerate(coords)}
        rows={t:[None]*4 for t in names.values()};edges={}
        for path in ([(0,-1)]+O,[(0,-1)]+P):
            for a,b in zip(path,path[1:]):
                d='NESW'.index(engine.heading(a,b));label=edges.setdefault((a,b),'g'+str(len(edges)))
                rows[names[a]][d]=label;rows[names[b]][(d+2)%4]=label
        S=engine.System('side',rows,{(0,-1):names[(0,-1)]},5,1,box=(-3,5,-1,5))
        return S,[(p,names[p]) for p in O],[(p,names[p]) for p in P]

    def test_retained_side_opposite_original_and_witness_not_carried(self):
        S,O,P=self.make([(0,0),(1,0),(1,1),(2,1)],[(0,0),(1,0),(2,0),(2,1)])
        stage={'P':P,'O':O,'old_F':P,'current_F':O,'p':0,'f':0,'cutoff':1}
        r=observe.side_relation(S,stage,internal_computation=True)
        self.assertEqual(r['original']['status'],'GEOMETRIC_TURN')
        self.assertEqual(r['original']['geometric_side_of_old_relative_to_current'],'LEFT')
        self.assertEqual(r['retained']['geometric_side_of_old_relative_to_current'],'RIGHT')
        self.assertFalse(r['priority_relations_agree']);self.assertFalse(r['geometric_sides_agree'])
        self.assertEqual(r['original_witness']['older_successor_index'],2)
        self.assertEqual(r['original_witness']['relation_to_cutoff'],'AFTER')
        self.assertFalse(r['original_witness']['old_F_carries_witness_window'])
        self.assertFalse(r['original_witness']['old_F_carries_full_prefix_through_witness'])
        self.assertEqual(r['global_side_relation'],'UNSUPPLIED')
        self.assertTrue(r['selected_ell']['original_checks']['same_positioned_fulltype_endpoints'])

    def test_opposite_outgoing_has_priority_side_despite_zero_cross(self):
        # Shared selected edge E, then N incoming; old W versus current E.
        S,O,P=self.make([(0,0),(1,0),(1,1),(0,1)],[(0,0),(1,0),(1,1),(2,1)])
        r=observe.side_relation(S,{'P':P,'O':O,'old_F':O,'current_F':P,'p':0,'f':0,'cutoff':3},internal_computation=True)
        d=r['original'];self.assertEqual(d['raw_outgoing_cross_current_old'],0)
        self.assertEqual(d['turns_relative_to_incoming'],{'older':'LEFT','current':'RIGHT'})
        self.assertEqual(d['geometric_side_of_old_relative_to_current'],'LEFT')
        self.assertEqual(d['epsilon_priority_side'],'NON_PRIORITY');self.assertTrue(r['priority_relations_agree'])
        self.assertEqual(r['original_witness']['relation_to_cutoff'],'AT')
        self.assertTrue(r['original_witness']['old_F_carries_witness_window'])

    def test_type_priority_alias_exhaustion_and_invalid(self):
        S,O,P=self.make([(0,0),(1,0),(1,1)],[(0,0),(1,0),(1,1)])
        rows={t:tuple(r[d] for d in 'NESW') for t,r in S.types.items()};row=list(rows[O[-1][1]]);row[0]='private'
        rows['different']=tuple(row);rows['alias']=rows[O[-1][1]]
        S=engine.System('types',rows,S.seed,5,1,box=S.box)
        P=list(O);P[-1]=(P[-1][0],'different')
        r=observe.side_relation(S,{'P':P,'O':O,'old_F':O,'current_F':P,'p':0,'f':0},internal_computation=True)
        self.assertEqual(r['original']['status'],'TYPE_PRIORITY')
        self.assertIsNone(r['original']['geometric_side_of_old_relative_to_current'])
        self.assertEqual(r['original']['right_priority_old_vs_current'], 1)  # canonical full-profile rank
        P[-1]=(P[-1][0],'alias')
        r=observe.side_relation(S,{'P':P,'O':O,'old_F':O,'current_F':P,'p':0,'f':0},internal_computation=True)
        self.assertEqual(r['original']['status'],'EXHAUSTION')
        self.assertIsNone(r['priority_relations_agree'])
        self.assertEqual(observe.side_relation(S,{},internal_computation=True)['status'],'UNSUPPLIED')


if __name__=='__main__':unittest.main()
