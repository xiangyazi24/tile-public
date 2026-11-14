"""Formal-word fields and paid prefix escapes; no canonical scientific audit."""
import json
import unittest
from _support import ROOT
from sim.mw17 import engine,observe,hosts,harness,exterior_hider_52,two_copy_31


class StageInternalCandidates(unittest.TestCase):
    def toy(self):
        O=[(0,0),(1,0),(2,0),(2,1),(3,1),(3,2),(3,3)]
        P=[(0,0),(1,0),(1,1),(2,1),(3,1),(3,2),(3,3)]
        EP=[(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(5,2),(5,1),(5,0),(4,0),(3,0),(2,0)]
        coords=list(dict.fromkeys([(0,-1)]+O+P+EP));ids={p:'T'+str(n) for n,p in enumerate(coords)}
        rows={t:[None]*4 for t in ids.values()};labels={}
        for path in ([(0,-1)]+O,[(0,-1)]+P,[(0,-1)]+EP):
            for a,b in zip(path,path[1:]):
                d='NESW'.index(engine.heading(a,b));lab=labels.setdefault(frozenset((a,b)),'g'+str(len(labels)))
                rows[ids[a]][d]=lab;rows[ids[b]][(d+2)%4]=lab
        word=lambda points:[(p,ids[p]) for p in points]
        O,P,EP=map(word,(O,P,EP));F=O[:-1]
        S=engine.System('finite-tuple',rows,{(0,-1):ids[(0,-1)]},3,1,box=(0,4,-1,3))
        alpha=dict(S.seed);alpha.update(F)
        # Synthetic expression tuple only, not asserted to be an actual REP call.
        oc={'leaf':'P4','i':0,'j':1,'k':1,'delta':(1,0),'eps':1,'E':F,'Q':F,'z':O[-1]}
        pc={'leaf':'P4','i':0,'j':2,'k':2,'delta':(1,1),'eps':1,'E':EP,'Q':EP,'z':word([(2,1)])[0]}
        return S,{'O':O,'P':P,'old_F':F,'current_F':EP[:5],'old_E':F,'current_E':EP,
                  'old_cert':oc,'current_cert':pc,'alpha':alpha,'p':0,'f':0,'cutoff':1}

    def test_recontact_can_repeat_and_lose_priority_fields_independent(self):
        S,stage=self.toy();r=observe.stage_internal_candidates(S,stage,internal_computation=True)
        y=r['candidates']['Y_0'];last=r['candidates']['Y_last_contact']
        self.assertFalse(y['P4']['P4_A_after_cutoff'])
        self.assertTrue(y['P4']['P4_B_priority_departure'])
        self.assertIsInstance(y['P4']['P4_C_cutoff_visible'],bool)
        self.assertEqual(r['Y_last_contact_indices']['s'],12)
        self.assertTrue(last['P4']['P4_A_after_cutoff'])
        self.assertFalse(last['P4']['P4_B_priority_departure'])
        self.assertFalse(last['position_simple']);self.assertEqual(last['first_repeat']['index'],13)
        self.assertFalse(last['admitted_finite_P4_candidate'])

    def test_paid_escape_prefix_distinct_from_repeating_whole_walk(self):
        S,stage=self.toy();r=observe.stage_internal_candidates(S,stage,internal_computation=True)
        last=r['candidates']['Y_last_contact']
        self.assertFalse(last['position_simple'])
        self.assertEqual(last['formal_first_outside']['tile'][0],(5,2))
        self.assertTrue(last['outside_prefix_is_escape'])
        self.assertLess(last['formal_first_outside']['index'],last['first_repeat']['index'])
        self.assertEqual(last['literal_first_height_index'],last['tiles']-1)
        self.assertEqual(last['endpoint_y'],3)
        self.assertEqual(observe.stage_internal_candidates(S,{},internal_computation=True)['status'],'UNSUPPLIED')

    def test_91b_exact_formulas_and_endpoint90x_ABC(self):
        raw=json.loads((ROOT/'sim/fixtures/hosts/exterior_hider_52_91b.json').read_text())
        S=harness.from_json(hosts._description(exterior_hider_52.literal_case(raw)))
        O,P=(hosts._word(raw['paths'][k]) for k in ('O','P'))
        EO=[engine.pump_word(O,389,519,n) for n in range(531)];EP=[engine.pump_word(P,415,507,n) for n in range(533)]
        oc={'leaf':'P4','i':389,'j':519,'k':519,'delta':(64,0),'eps':1,'E':EO,'Q':EO,'z':engine.pump_word(O,389,519,531)}
        pc={'leaf':'P4','i':415,'j':507,'k':507,'delta':(30,0),'eps':1,'E':EP,'Q':EP,'z':engine.pump_word(P,415,507,533)}
        alpha=dict(S.seed);alpha.update(EO)
        stage={'O':O,'P':P,'old_E':EO,'current_E':EP,'old_F':EO,'current_F':EP[:532],
               'old_cert':oc,'current_cert':pc,'alpha':alpha,'p':370,'f':368,'cutoff':519}
        r=observe.stage_internal_candidates(S,stage,internal_computation=True)
        expected=O[:390]+[(engine.sub(pos,(64,0)),t) for pos,t in EO[520:531]+P[533:]]
        self.assertEqual(r['candidates']['B_minus']['word'],expected)
        self.assertEqual(r['Y_0_indices'],{'s':522,'t':520,'r_star':530,'a_star':532})
        self.assertEqual(r['candidates']['Y_0']['word'],EP[:523]+EO[521:531]+P[533:])
        case=two_copy_31.build_fixture();S=harness.from_json(hosts._description(case));A,B=(hosts._word(case['displayed_first_h_words'][k]) for k in ('old','current'))
        E=A[:559]+[((544,0),'Target'),((544,1),'CopyC')];G=B[:561]+[((544,0),'B1'),((544,1),'U1')]
        alpha=dict(S.seed);alpha.update(E)
        old={'leaf':'P4','i':242,'j':558,'k':558,'delta':(300,0),'eps':1,'E':E,'Q':E,'z':((544,2),'OldTopCorner')}
        current={'leaf':'P4','i':348,'j':560,'k':560,'delta':(200,0),'eps':1,'E':G,'Q':G,'z':((544,2),'MidN')}
        stage={'O':A,'P':B,'old_E':E,'current_E':G,'old_F':E,'current_F':B[:561],
               'old_cert':old,'current_cert':current,'alpha':alpha,'p':223,'f':221,'cutoff':558}
        q=observe.stage_internal_candidates(S,stage,internal_computation=True)['candidates']['Q_end']
        self.assertEqual(q['tiles'],1316)
        for name in ('P4_A_after_cutoff','P4_B_priority_departure','P4_C_cutoff_visible'):
            self.assertTrue(q['P4'][name],name)


if __name__=='__main__':unittest.main()
