"""Small geometry/order controls; no census or saved population audit."""
import unittest
from _support import ROOT
from sim.mw17 import engine
from sim.mw17 import printed_case3_audit as A


class PrintedCase3Audit(unittest.TestCase):
    def system(self):
        return engine.System('tiny', {'T': ('a','a','a','a'), 'U': ('b','b','b','b')},
                             [((0,0),'T')], 5, 1, box=(-9,9,-9,9))

    def test_printed_order_changes_with_sign_not_geometric_turn(self):
        S=self.system()
        P=[((0,0),'T'),((1,0),'T'),((1,-1),'T')]
        Q=[((0,0),'T'),((1,0),'T'),((1,1),'T')]
        self.assertFalse(A.printed_before(S,P,Q)['before'])
        # Reflection reverses both sign and handedness, preserving formal order.
        S.ell2=-1
        reflect=lambda W:[((-p[0],p[1]),t) for p,t in W]
        self.assertFalse(A.printed_before(S,reflect(P),reflect(Q))['before'])

    def test_native_conflict_does_not_follow_from_retained_compatibility(self):
        S=self.system(); P=[((0,0),'T'),((1,0),'T')]
        native=[((0,0),'T'),((1,0),'U')]; retained=native[:1]
        self.assertFalse(A.conflicts(S,P,dict(retained)))
        self.assertEqual(A.conflicts(S,P,dict(native))[0]['index'],1)

    def test_last_contact_splice_orientation_and_fulltype(self):
        S=self.system(); P=[((0,0),'T'),((1,0),'T'),((2,0),'T')]
        F=[((0,0),'T'),((0,1),'T'),((1,0),'U')]
        c=[r for r in A.contacts(S,P,F) if r['fulltype_equal']]
        last=max(c,key=lambda r:r['P_index'])
        self.assertEqual((last['P_index'],last['F_index']),(0,0))
        Q=F[:last['F_index']+1]+P[last['P_index']+1:]
        self.assertEqual(Q,P)

    def test_rational_curve_location_and_nonadjacent_touch(self):
        square=[(0,0),(8,0),(8,8),(0,8),(0,0)]
        self.assertTrue(A.polygon_checks(square)['simple'])
        self.assertEqual(A.location(square,(4,4)),'INSIDE')
        self.assertEqual(A.location(square,(8,4)),'BOUNDARY')
        self.assertEqual(A.location(square,(12,4)),'OUTSIDE')
        touch=[(0,0),(8,0),(8,8),(4,0),(0,8),(0,0)]
        self.assertFalse(A.polygon_checks(touch)['simple'])
