"""History-order acceptance, inherited inventory and reached-owner distinctions."""
import json,time,unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import retained_crossing as R,pumped_owner as M,hosts,shift4_zs,engine,history
from sim.results import digest

class RetainedCrossingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.data=json.loads((ROOT/'sim/fixtures/hosts/retained_crossing.json').read_text())

    def test_native_fixed_target_and_baseline_identity(self):
        for r in self.data['cases']:
            c=R.build_case(self.data,r)
            if not r['modify']:self.assertEqual(c,self.data['bases'][r['base']]['model'])
            S=shift4_zs.system(c)
            for raw in c['paths'].values():self.assertEqual(hosts.native_validation(S,hosts._word(raw))['status'],'MATCH')

    def test_unused_inherited_faces_and_labels_survive(self):
        words={'A':[((0,0),'A'),((1,0),'B')]};seed=[((-1,0),'S')]
        table,*_=M.compile_positive_paths(words,seed,{},[],inherited={'S':['unused',None,None,None],'A':['unused',None,None,None],'UNUSED':[None,'separate',None,None]})
        self.assertIsNotNone(table['S'][0]);self.assertEqual(table['S'][0],table['A'][0]);self.assertIsNotNone(table['UNUSED'][1])

    def test_new_bond_discloses_merging_old_unequal_labels(self):
        _,_,_,identity=M.compile_positive_paths({'A':[((0,0),'A')]},[((-1,0),'S')],{},[],inherited={'S':[None,'old-a',None,None],'A':[None,None,None,'old-b']})
        self.assertEqual(identity['inherited_label_images']['old-a'],identity['inherited_label_images']['old-b'])
        self.assertIn(['old-a','old-b'],identity['merged_inherited_label_classes'])

    def test_default_owner_models_unchanged(self):
        d=json.loads((ROOT/'sim/fixtures/hosts/pumped_owner.json').read_text());expected=['bd6db0d077856236b648c781fcaac81cae239c62cc50b9c1a6135559c912a416','cc521b4227696d49cd4d7279a6a81c5f2c740ea13906f4ac05da19fe9c5b9936','0fc4285b1bbb30d7f74689981254d3ebaaa89933ae6cd14926598769b2af3518']
        self.assertEqual([digest(M.build_owner(d,r)) for r in d['variants']],expected)

    def test_capped_order_search_never_clears_gate(self):
        c=R.build_case(self.data,self.data['cases'][0]);S=shift4_zs.system(c);O=hosts._word(c['paths']['O'])
        with patch.object(R.history,'earlier_compatible_word',return_value=('UNKNOWN_CAP',None,{'nodes':2})):
            r=R.history_order_gate(S,O,S.seed,node_cap=2,seconds=.01)
        self.assertIsNone(r['fires']);self.assertEqual(r['status'],'UNKNOWN_CAP')

    def test_actual_history_diagnostic_never_clears_binding_gate_or_cap(self):
        found={'status':'FOUND','fires':True};cap={'status':'UNKNOWN_CAP','fires':None}
        self.assertFalse(R.may_audit_actual_history(found,False))
        self.assertTrue(R.may_audit_actual_history(found,True))
        self.assertFalse(R.may_audit_actual_history(cap,True))
        self.assertTrue(R.may_audit_actual_history({'status':'EXHAUSTED','fires':False},False))

    def test_meeting_agree_precedes_foreign_wrong_owner(self):
        S=engine.System('meeting',{'A':['g']*4,'B':[None,'x',None,'x']},{(-1,0):'A'},10,1,box=(-2,4,-2,10))
        E=[((0,0),'A'),((1,0),'A'),((2,0),'A')];alpha={(1,0):'A',(2,0):'B'}
        records=[('W',{'retained_word':[((1,0),'A'),((2,0),'B')],'events':[{'action':'GROW','position':(1,0)},{'action':'GROW','position':(2,0)}]})]
        replay={'retained_word':E[:2],'stop':{'action':'WRONG_OWNER','position':(2,0),'index':2}}
        r=R.branch_meetings(S,E,0,replay,alpha,records)
        self.assertEqual(r['q_first_historical_meeting']['index'],1);self.assertEqual(r['q_first_historical_meeting']['action'],'AGREE')
        self.assertEqual(r['C_first_wrong_owner']['index'],2);self.assertEqual(r['C_first_wrong_owner']['carrier_history'],'W')

    def test_family_search_priority_zero_follows_one_and_two(self):
        seed=[((-1,0),'S')];ref=[((0,0),'R0'),((1,0),'R1'),((2,0),'REF')]
        common=ref[:2]+[((1,-1),'A'),((2,-1),'B')]
        tails={'right':[(2,-2),(3,-2),(4,-2),(4,-1),(4,0),(4,1),(4,2)],'straight':[(3,-1),(4,-1),(5,-1),(5,0),(5,1),(5,2)],'left':[(2,0),(2,1),(2,2)]}
        for allowed,winner in ((['right','straight','left'],'right'),(['straight','left'],'straight'),(['left'],'left')):
            words={'reference':ref}|{n:common+[(p,n+str(i)) for i,p in enumerate(tails[n])] for n in allowed}
            table,D,seed0,_=M.compile_positive_paths(words,seed,{},[]);S=engine.System('priority',table,dict(seed0),2,1,box=(-2,7,-3,2));E=D['reference']
            status,W,stats=history.family_member_search(S,E,((3,0),'REF'),0,engine.ell_glue(E,1),1,node_cap=1000,seconds=2)
            self.assertEqual(status,'FOUND');self.assertEqual(W,D[winner])

if __name__=='__main__':unittest.main()
