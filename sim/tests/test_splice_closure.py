"""Small exact operator checks; no large fixture census or pair audit."""
import json
import unittest
from _support import ROOT
from sim.mw17 import engine,splice_closure,splice_closure_zo


class SpliceClosure(unittest.TestCase):
    def toy(self):
        O=[(0,0),(1,0),(2,0),(3,0),(3,1),(3,2)]
        P=[(0,0),(0,1),(1,1),(1,0),(2,0),(2,1),(2,2)]
        coords=list(dict.fromkeys([(0,-1)]+O+P));ids={p:'T'+str(n) for n,p in enumerate(coords)}
        rows={t:[None]*4 for t in ids.values()};labels={}
        for path in ([(0,-1)]+O,[(0,-1)]+P):
            for a,b in zip(path,path[1:]):
                d='NESW'.index(engine.heading(a,b));lab=labels.setdefault(frozenset((a,b)),'g'+str(len(labels)))
                rows[ids[a]][d]=lab;rows[ids[b]][(d+2)%4]=lab
        S=engine.System('splice-toy',rows,{(0,-1):ids[(0,-1)]},2,1,box=(-1,4,-1,2))
        word=lambda coords:tuple((p,ids[p]) for p in coords)
        return S,word(O),word(P)

    def brute(self,S,left,right):
        outputs=set();contacts=0
        for _,X in left:
            for _,Y in right:
                for i,a in enumerate(X):
                    for j,b in enumerate(Y):
                        if a!=b:continue
                        contacts+=1;W=X[:i+1]+Y[j+1:]
                        if splice_closure.admit(S,W)['admitted']:outputs.add(W)
        return contacts,outputs

    def test_matching_run_end_exact_outputs_and_all_contact_counts(self):
        S,O,P=self.toy();D=[('O',O),('P',P)];prefix=[('F_O',O[:-1])]
        stats,hh,installed=splice_closure.pass_outputs(S,D,prefixes=prefix)
        count,expected=self.brute(S,D,D);icount,iexpected=self.brute(S,prefix,D)
        self.assertEqual(stats['H/H']['typed_contacts'],count)
        self.assertEqual(set(hh),expected);self.assertEqual(set(installed),iexpected)
        self.assertEqual(stats['FROZEN_PREFIX/H']['typed_contacts'],icount)
        self.assertLess(stats['H/H']['matching_run_ends'],count)

    def test_fixed_point_frozen_inventory_and_caps(self):
        S,O,P=self.toy();hh=splice_closure.close(S,{'O':O,'P':P})
        self.assertEqual((hh['status'],hh['word_count']),('COMPLETE',4))
        closed=splice_closure.close(S,hh['words'],prefixes={'F_O':O[:-1]})
        self.assertEqual((closed['status'],closed['word_count']),('COMPLETE',4))
        self.assertEqual(closed['rounds'][0]['FROZEN_PREFIX/H']['new_additions'],0)
        capped=splice_closure.close(S,{'O':O,'P':P},word_cap=1)
        self.assertEqual((capped['status'],capped['cap_reason']),('UNKNOWN','INITIAL_WORD_CAP'))
        self.assertEqual(capped['rounds'],[])
        self.assertFalse(splice_closure.admit(S,O+O[-1:])['admitted'])
        self.assertFalse(splice_closure.admit(S,[list(S.seed.items())[0]]+list(O))['admitted'])

    def test_K3_uses_complete_original_not_retained_and_splice_indices(self):
        S,O,P=self.toy();r=splice_closure.contact_order(S,O,P,O[:2],1,anchor=(3,1))
        first=r['first_typed_original_contact_after_a']
        self.assertEqual((first['current_index'],first['original_index']),(4,2))
        self.assertEqual((first['tail_offset'],first['corresponding_splice_index']),(0,2))
        self.assertNotIn(O[2],O[:2])

    def test_91b_factor_IDs_use_literal_positions_not_enumeration(self):
        raw=json.loads((ROOT/'sim/fixtures/hosts/exterior_hider_52_91b.json').read_text())
        words=raw['paths'];r=splice_closure_zo.dot_factors(None,{'words':{'x':words['O'],'y':words['P'],'z':words['V']}},'91b')
        self.assertEqual(r['mapping'],{'O':'x','P':'y','V':'z'})
        self.assertEqual(r['factor_checks']['y']['detour_prefix'],1)


if __name__=='__main__':unittest.main()
