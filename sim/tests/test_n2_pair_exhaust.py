"""Small physical controls for all-choice coverage and literal replay modes."""
import itertools
import json
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import engine, harness, ord2
from sim.mw17 import n2_pair_exhaust as ex


def fixture(block=True):
    d={'name':'pair-exhaust-control','types':{'T':['a']*4,'U':['a','a','b','a']},
       'seed':{'0,0':'T'},'m':1,'h':10,'ell2':3,
       'zone':{'kind':'flippedL','m':1,'N':16}}
    S=harness.from_json(d)
    O=[((1,0),'T'),((2,0),'T'),((2,-1),'T')]
    H=[((1,0),'T'),((2,0),'T'),((3,0),'T'),((3,1),'T')]
    items=[(0,O,engine.ell_glue(O,3)),(1,H,engine.ell_glue(H,3))]
    pair={'i':0,'j':1}
    calls={}
    for pos in range(2):
        for pi in range(2):
            E=([((1,0),'T'),((2,0),'U')] if block else O) if pos==0 else [
                ((1,0),'T'),((2,0),'T'),((2,-1),'U'),((3,-1),'U'),((3,0),'U')]
            c=dict(leaf='P4',i=0,j=1,k=1,Q=E,E=E)
            c.update({f:True for f in ord2.GOOD_FIELDS})
            calls[pos,pi]=dict(item_pos=pos,pair_index=pi,pair=pair,
                              status='COMPLETE',permitted=True,certificate=c,
                              direct_pair_check={'status':'YES'})
    members=[dict(seed_parent=(0,0),path=P) for _,P,_ in items]
    return dict(description=d,S=S,items=items,members=members,
                H={'complete':True,'members':members},domains=[[pair,pair],[pair,pair]],
                calls=calls,complete=True,reasons=[],admission=None)


class PairExhaust(unittest.TestCase):
    def test_checked_admission_census_matches_small_fold(self):
        from sim.mw17.n2_m2_construct import _line
        from sim.mw17.zone_admission import FlippedLZone, check_simple_path_zone_admission
        points=[(0,0)]
        for p in [(0,3),(28,3),(28,2),(1,2),(1,-1),(4,-1),(6,-1),
                  (6,1),(13,1),(13,0),(10,0),(10,-1),(34,-1),(34,20)]:
            _line(points,p)
        names=[f't{i}' for i in range(len(points))]
        rows={t:[None]*4 for t in names}
        direction={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
        for i,(a,b) in enumerate(zip(points,points[1:])):
            side=direction[b[0]-a[0],b[1]-a[1]]
            label='repeat' if a in ((4,-1),(10,-1)) else f'e{i}'
            rows[names[i]][side]=rows[names[i+1]][(side+2)%4]=label
        d=dict(name='small-admitted-fold',types=rows,seed={'0,0':names[0]},
               rank={t:i for i,t in enumerate(names)},m=2,h=20,ell2=3,
               zone=dict(kind='flippedL',m=2,N=16))
        S=harness.from_json(d)
        admission=check_simple_path_zone_admission(S.physical_system,FlippedLZone(2,16),
                                                  path_states_cap=10000,seconds=3)
        self.assertEqual(admission['status'],'YES',admission)
        legacy=ex.prepare(d,admission)
        checked=ex.prepare(d,admission,census_from_admission=True)
        sig=lambda ctx:[tuple(P) for _,P,g in ctx['items']]
        self.assertTrue(legacy['items'])
        self.assertTrue(any(legacy['domains']))
        self.assertEqual(sig(legacy),sig(checked))
        self.assertEqual(legacy['domains'],checked['domains'])
        self.assertIn('independently checked',checked['census_source'])

    def test_all_assignments_include_choices_at_skipped_native(self):
        ctx=fixture()
        for skip in (True,False):
            result=ex.exhaust(ctx,skip=skip)
            self.assertTrue(result['complete'],result)
            self.assertEqual(result['assignment_count'],4)
            self.assertEqual(result['completed_assignments'],4)
            self.assertEqual(result['stats'][-1]['assignment_prefixes'],4)
            brute=[ex.evaluate_system(ctx,v,skip=skip) for v in itertools.product(range(2),repeat=2)]
            self.assertTrue(all(r['complete'] for r in brute))
            self.assertEqual(bool(result['survivors']),any(r['survivors'] for r in brute))
            self.assertEqual(brute[0]['schedule']['stages'][1]['action'],'SKIP' if skip else 'REPLAY')
            json.dumps(result)

    def test_live_positive_inward_early_target_and_strict_sign(self):
        ctx=fixture(False)
        # First-fork geometry is exercised on actual retained O, not its planned E.
        result=ex.exhaust(ctx)
        self.assertTrue(result['complete'])
        self.assertTrue(result['survivors'])
        for row in result['survivors']:
            self.assertTrue(row['positive'] and row['H_live'] and row['inward'])
            self.assertLessEqual(row['b'],row['mu_H'])
        # Reflect all positioned data about ell: same mechanism, negative class.
        reflect=lambda word:[((3-p[0],p[1]),t) for p,t in word]
        ctx['description']['seed']={'3,0':'T'}
        ctx['S']=harness.from_json(ctx['description'])
        ctx['items']=[(hid,reflect(P),engine.ell_glue(reflect(P),3)) for hid,P,g in ctx['items']]
        for call in ctx['calls'].values():
            call['certificate']['E']=reflect(call['certificate']['E'])
        self.assertTrue(all(g['sign']==-1 for _,_,g in ctx['items']))
        negative_fork=ex.first_fork(ctx['S'],ctx['items'][1][1],ctx['items'][0][1],0,0,-1)
        self.assertTrue(negative_fork['inward'])
        self.assertEqual(ex.exhaust(ctx)['survivors'],[])

    def test_caps_and_missing_calls_are_unknown(self):
        ctx=fixture()
        del ctx['calls'][0,1]
        r=ex.exhaust(ctx)
        self.assertFalse(r['complete'])
        self.assertIsNone(r['target_exists'])
        self.assertIn('unavailable pair call',str(r['reasons']))
        ctx=fixture(False)
        # Keep carrier words distinct to ensure state cap is reached.
        ctx['calls'][0,1]['certificate']['E']=ctx['items'][0][1][:2]
        r=ex.exhaust(ctx,state_cap=1)
        self.assertFalse(r['complete'])
        self.assertIn('state cap',str(r['reasons']))
        with self.assertRaises(ValueError):
            ex.exhaust(ctx,state_cap=0)
        ctx=fixture(False)
        ctx['domains'][1]=[]
        ctx['domain_unavailable']=[1]
        ctx['complete']=False
        ctx['reasons']=['REP-domain time budget reached']
        r=ex.exhaust(ctx)
        self.assertFalse(r['complete'])
        self.assertIsNone(r['assignment_count'])
        self.assertIsNone(r['target_exists'])
        self.assertIn('unavailable REP domain at item 1',r['reasons'])

    def test_unknown_admission_refuses_census(self):
        with patch.object(engine.System,'census',side_effect=AssertionError('must not run')):
            ctx=ex.prepare(fixture()['description'])
        self.assertFalse(ctx['complete'])
        self.assertIn('zone admission not verified',ctx['reasons'])
        self.assertFalse(ex.exhaust(ctx)['complete'])

    def test_premise_table_receives_every_call(self):
        ctx=fixture()
        ctx['zone']=ex.FlippedLZone(1,16)
        fake={k:{'status':'HOLDS'} for k in ('pair','zone','complete-H','E-construction','order')}
        with patch.object(ex.premises,'evaluate_system',return_value=fake) as check, \
             patch.object(ex.premises,'check_pairs',return_value={'status':'HOLDS','native_count':2}) as pairs, \
             patch('sim.mw17.premise_construction.check_e_construction',return_value={'status':'HOLDS'}), \
             patch('sim.mw17.premise_construction.check_order',return_value={'status':'HOLDS'}):
            self.assertEqual(ex.premise_table(ctx)['pair']['status'],'HOLDS')
        self.assertEqual(check.call_count,1)
        self.assertEqual(pairs.call_count,1)
        self.assertTrue(all(len(c[0][4])==2 for c in check.call_args_list))
        covered={(v['item_pos'],v['pair_index']) for c in check.call_args_list for v in c[0][4]}
        covered.update((v['item_pos'],v['pair_index']) for c in pairs.call_args_list for v in c[0][4])
        self.assertEqual(covered,set(ctx['calls']))

    def test_real_admitted_control_all_choice_E(self):
        from pathlib import Path
        path=Path(ROOT)/'sim/validation/n2-sim-zone-2/cluster/cluster-readback/out/zone-population.row-000.json'
        if not path.exists():
            self.skipTest('Historical admitted integration receipt is not distributed; tiny all-choice controls run separately')
        row=json.loads(path.read_text())
        ctx=ex.prepare(row['description'],row['admission'])
        self.assertTrue(ctx['complete'],ctx['reasons'])
        table=ex.premise_table(ctx)
        self.assertEqual(table['E-construction']['status'],'HOLDS',table['E-construction'])
        coverage=table['E-construction']['all_pair_call_coverage']
        covered={(p,pi) for vec in coverage['assignment_vectors'] for p,pi in enumerate(vec)}
        self.assertEqual(covered,set(ctx['calls']))

    def test_permitted_non_p4_is_not_silently_lost(self):
        ctx=fixture()
        for call in ctx['calls'].values():
            call['certificate']['leaf']='P8a'
        self.assertTrue(ex.exhaust(ctx)['complete'])


if __name__=='__main__':
    unittest.main()
