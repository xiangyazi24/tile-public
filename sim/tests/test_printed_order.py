"""Printed equal-suffix tie policy; no REP catalogs or scientific calls."""
from types import SimpleNamespace
import json
import unittest
from _support import ROOT
from sim.mw17 import engine,harness,hosts,two_copy_31
from sim.mw17.order_audit_zo2 import declared_91b


class PrintedOrder(unittest.TestCase):
    def words(self,P,Q,ell2=1):
        coords=list(dict.fromkeys(P+Q));types={p:'T'+str(n) for n,p in enumerate(coords)}
        rows={t:dict(zip('NESW',(t,None,None,None))) for t in types.values()}
        S=SimpleNamespace(types=rows,rank={t:n for n,t in enumerate(rows)},ell2=ell2)
        S.code=lambda A:tuple((p[0],p[1],S.rank[t]) for p,t in A)
        return S,[(p,types[p]) for p in P],[(p,types[p]) for p in Q]

    def test_90x_endpoint_is_printed_earlier_legacy_later(self):
        case=two_copy_31.build_fixture();S=harness.from_json(hosts._description(case))
        O,P=(hosts._word(case['displayed_first_h_words'][k]) for k in ('old','current'))
        Q=O[:560]+P[562:];gq,gp=engine.ell_glue(Q,S.ell2),engine.ell_glue(P,S.ell2)
        self.assertEqual(Q[gq['index']:],P[gp['index']:]);self.assertEqual(len(Q[gq['index']:]),1095)
        self.assertEqual(engine.order_H(S,[{'path':Q},{'path':P}])[0][0],0)
        self.assertEqual(engine.legacy_order_H(S,[{'path':Q},{'path':P}])[0][0],1)
        detail=engine.equal_suffix_priority(S,Q,P)
        self.assertEqual(detail['priority'],1)
        self.assertEqual((detail['anchors'][0]['P_anchor'],detail['anchors'][0]['Q_anchor'],detail['anchors'][0]['P_divergence']),(0,0,2))

    def test_later_opposite_bubble_does_not_replace_first_divergence(self):
        S,P,Q=self.words([(0,0),(1,0),(2,0),(2,1),(3,1),(3,2),(4,2),(4,3)],
                         [(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(4,3)])
        r=engine.equal_suffix_priority(S,P,Q)
        self.assertEqual(r['priority'],1);self.assertEqual(len(r['anchors']),1)
        self.assertEqual(r['anchors'][0]['P_divergence'],2);self.assertEqual(r['discarded_later_runs'],1)

    def test_nonzero_offset_pair_and_ordinary_right_priority_at_negative_ell(self):
        S,P,Q=self.words([(0,0),(1,0),(2,0),(3,0),(3,1),(3,2)],
                         [(-1,0),(0,0),(1,0),(1,1),(2,1),(3,1),(3,2)])
        r=engine.equal_suffix_priority(S,P,Q)
        self.assertEqual(r['priority'],1);self.assertEqual((r['anchors'][0]['P_anchor'],r['anchors'][0]['Q_anchor']),(0,1))
        S,P,Q=self.words([(5,0),(6,0),(7,0),(7,-1),(6,-1),(5,-1),(4,-1),(3,-1),(3,0),(3,1),(3,2)],
                         [(5,0),(6,0),(6,1),(7,1),(8,1),(8,0),(8,-1),(7,-1),(6,-1),(5,-1),(4,-1),(3,-1),(3,0),(3,1),(3,2)],ell2=7)
        self.assertEqual(engine.ell_glue(P,S.ell2)['sign'],-1)
        self.assertEqual(engine.equal_suffix_priority(S,P,Q)['priority'],1)
        self.assertEqual(engine.order_H(S,[{'path':P},{'path':Q}])[0][0],0)

    def test_no_deciding_shared_pair_lexical_and_identical_physical_alias(self):
        S,P,Q=self.words([(0,0),(1,0),(2,0)],[(0,1),(1,1),(2,1)])
        self.assertIsNone(engine.equal_suffix_priority(S,P,Q)['priority'])
        aliases=[]
        for p,t in P:
            S.types[t+'_alias']=S.types[t].copy();S.rank[t+'_alias']=len(S.rank);aliases.append((p,t+'_alias'))
        self.assertEqual(engine.equal_suffix_priority(S,P,aliases)['priority'],0)

    def test_declared_S59_factors_preserve_three_originals_without_closure_run(self):
        raw=json.loads((ROOT/'sim/fixtures/hosts/exterior_hider_52_91b.json').read_text())
        O,P,V=(hosts._word(raw['paths'][k]) for k in ('O','P','V'))
        F=[engine.pump_word(O,389,519,n) for n in range(531)]
        I12=F+P[533:];words=declared_91b(O,P,V,I12)
        self.assertEqual(len(words),16)
        for name,word in (('O',O),('P',P),('V',V),('I12',I12)):
            self.assertEqual(words[name]['word'],word)
        self.assertEqual(words['I13']['word'],I12[:535]+O[535:])


if __name__=='__main__':unittest.main()
