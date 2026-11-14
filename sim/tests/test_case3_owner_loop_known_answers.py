"""2DE6 Q0 hand-derived local Case-3 owner/prefix controls.

These fixtures audit detector control flow only. They are not zone-certified,
complete-H or enclosing-branch instances and contribute no scouting count.
Paper: Section 6 pre-split guard, arbitrary conflicting k, and undefined q,g
when aligned suffixes exhaust without a distinct tile.
"""
import unittest
from _support import ROOT
from sim.mw17 import engine, case3_events as events
from sim.core import replay_literal


def hand_words(prefix=False):
    S = engine.System('Q0-owner-prefix',
                      {'A': ('g',)*4, 'B': ('g','h','g','g')},
                      {(-1,0): 'A'}, 10, 1, box=(-2,6,-2,12), m=1)
    A = lambda points: [(p, 'A') for p in points]
    # Printed native order: y=1 crossing, then y=0 north fork, then H's east fork.
    upper = A([(-1,1),(0,1),(1,1),(2,1),(3,1)])
    lower = A([(0,0),(1,0),(1,1),(2,1),(3,1)])
    H = A([(0,0),(1,0),(2,0),(3,0)] + [(3,y) for y in range(1,11)])
    north_tail = A([(3,y) for y in range(2,11)])
    n_upper = upper[:-1] + [((3,1),'B')] + north_tail
    n_lower = lower[:-1] + [((3,1),'B')] + north_tail
    if prefix:
        lower = H[:5]  # F ends at (3,1); its aligned suffix is a strict H prefix.
        E = H[:4] + [((3,1),'B')]
    else:
        E = A([(0,0),(1,0),(2,0),(2,1)]) + [((3,1),'B')]
    alpha = dict(S.seed)
    for F in (upper, lower):
        for p,t in F:
            if p in alpha:
                assert alpha[p] == t
            alpha[p] = t
    records = [{'stage':0,'F':upper,'native':n_upper},
               {'stage':1,'F':lower,'native':n_lower}]
    return S,H,E,alpha,records


class OwnerLoopKnownAnswers(unittest.TestCase):
    def assert_physical_control(self, S, H, E, alpha, records):
        for P in [H, E] + [r[k] for r in records for k in ('F','native')]:
            self.assertIsNone(replay_literal(S.physical_system,P)['stop'])
        # Actual chronological retained-carrier replay builds exactly alpha.
        assembly = dict(S.seed)
        for r in records:
            replay = replay_literal(S.physical_system,r['F'],initial=assembly)
            self.assertIsNone(replay['stop'])
            assembly = replay['assembly']
        self.assertEqual(assembly, alpha)
        self.assertTrue(events.compatible(S,alpha,H))
        self.assertTrue(all(not events.compatible(S,alpha,r['native']) for r in records))
        ordered = engine.order_H(S,[{'path':r['native']} for r in records]+[{'path':H}])
        self.assertEqual([row[0] for row in ordered],[0,1,2])

    def test_any_owner_finds_later_literal_candidate(self):
        S,H,E,alpha,records = hand_words()
        self.assert_physical_control(S,H,E,alpha,records)
        row = events.inspect_event(S,H,E,alpha,records,stage=2)
        self.assertEqual(row['status'],'LITERAL_CASE3_ANTECEDENT')
        self.assertEqual(row['actual_owner']['stage'],1)
        self.assertEqual((row['p'],row['f'],row['q'],row['g']),(0,0,2,2))

    def test_single_owner_prefix_is_unknown_without_invented_fork(self):
        S,H,E,alpha,records = hand_words(prefix=True)
        self.assert_physical_control(S,H,E,alpha,records)
        alpha = replay_literal(S.physical_system,records[1]['F'])['assembly']
        row = events.inspect_event(S,H,E,alpha,records[1:],stage=2)
        self.assertEqual(row['status'],'UNKNOWN')
        self.assertTrue(row['case3_shared_glue'])
        self.assertIsNone(row['q'])
        self.assertIsNone(row['g'])

    def test_multiple_owners_with_prefix_remain_unknown(self):
        S,H,E,alpha,records = hand_words(prefix=True)
        self.assert_physical_control(S,H,E,alpha,records)
        row = events.inspect_event(S,H,E,alpha,records,stage=2)
        self.assertEqual(row['status'],'UNKNOWN')
        self.assertIsNone(row['q'])
        self.assertIsNone(row['g'])

    def test_different_visible_crossing_is_case2_not_unknown(self):
        # Section 6 Case 2 is decided by different visible crossing positions.
        # Clause A orders the y=1 native before H at y=0; Clause B's
        # suffix-turn comparator has no role when the crossing positions differ.
        S,H,E,alpha,records = hand_words()
        self.assert_physical_control(S,H,E,alpha,records)
        alpha = replay_literal(S.physical_system,records[0]['F'])['assembly']
        self.assertTrue(events.compatible(S,alpha,H))
        self.assertFalse(events.compatible(S,alpha,records[0]['native']))
        row = events.inspect_event(S,H,E,alpha,records[:1],stage=1)
        self.assertEqual(row['status'],'NOT_CASE3')
        self.assertFalse(row['checks']['same_visible_crossing_and_sign'])


if __name__ == '__main__':
    unittest.main()
