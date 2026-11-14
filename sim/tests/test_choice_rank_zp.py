"""Selector ties/undefined geometry and no forced current replay; no raw calls."""
import unittest
import hashlib
import json
from unittest.mock import patch
from _support import ROOT, require_integration_inputs
from sim.mw17 import choice_rank_zp as rank,engine


class ChoiceRanking(unittest.TestCase):
    def test_published_source_leaf_labels_have_explicit_supported_mapping(self):
        labels=set()
        for filename in rank.SOURCE_FIXTURE_PINS:
            fixture=json.loads((ROOT/'sim/fixtures/hosts'/filename).read_text())
            for rows in fixture['source_good_calls'].values():
                for row in rows:
                    labels.add(row['leaf']);self.assertEqual(rank.source_leaf_kind(row['leaf']),'P4')
        self.assertEqual(labels,{'P4_GOOD_D2'})
        for unknown in ('P4','P4_GOOD_D2_extra','P8a_GOOD_D2',None):
            with self.assertRaises(ValueError):rank.source_leaf_kind(unknown)

    def test_all_six_accepted_compressed_input_pins_match_files(self):
        require_integration_inputs(*(
            'sim/validation/check-zo3/' + name + '.json.gz' for name in rank.ZO3_PINS),
            reason='Historical compressed run identity check; run outputs are not distributed')
        for name,expected in rank.ZO3_PINS.items():
            with self.subTest(name=name):
                data=(ROOT/'sim/validation/check-zo3'/(name+'.json.gz')).read_bytes()
                self.assertEqual(hashlib.sha256(data).hexdigest(),expected)

    def rows(self):
        return [dict(id=n,role='old',i=i,j=j,delta=d,k=k,leaf='P4',area={'status':'DEFINED','area2':a})
            for n,i,j,d,k,a in [('A',10,20,(10,0),20,2),('B',11,20,(9,0),21,2),
                              ('C',9,22,(3,0),19,4),('D',12,22,(2,2),18,6)]]

    def test_exact_rule_primary_ties_and_shared_deterministic_extension(self):
        result=rank.rank_choices(self.rows());p=result['policies']
        self.assertEqual({r:p[r]['selected_id'] for r in rank.RULES},
            {'first_complete':'A','last_complete':'D','min_j':'A','max_j':'C','min_delta':'D',
             'max_delta':'A','min_area':'A','latest_cutoff':'B','earliest_source':'C'})
        self.assertEqual(p['min_j']['top_primary_tie_set'],['A','B'])
        self.assertEqual(p['max_j']['top_primary_tie_set'],['C','D'])
        rows={r['id']:r for r in result['choices']}
        self.assertEqual(rows['A']['ranks']['min_area']['primary_competition_rank'],1)
        self.assertEqual(rows['B']['ranks']['min_area']['primary_competition_rank'],1)
        self.assertEqual(rows['C']['ranks']['min_area']['primary_competition_rank'],3)
        self.assertEqual(rows['B']['ranks']['min_area']['deterministic_rank'],2)

    def test_real_terminal_loop_only_and_no_zero_area_reversal(self):
        square={'E':[((0,0),'T'),((1,0),'T'),((1,1),'T'),((0,1),'T')],'z':((0,0),'X')}
        self.assertEqual(rank.enclosed_area(square)['area2'],2)
        self.assertEqual(rank.enclosed_area(dict(square,z=((-1,1),'X')))['status'],'UNDEFINED')
        self.assertEqual(rank.enclosed_area({'E':[((0,0),'T'),((1,0),'T')],'z':((0,0),'X')})['status'],'UNDEFINED')
        repeated=dict(square,E=square['E']+[((1,0),'T')])
        self.assertEqual(rank.enclosed_area(repeated)['status'],'UNDEFINED')

    def test_one_undefined_area_removes_entire_area_policy_winner(self):
        rows=self.rows();rows[1]['area']={'status':'UNDEFINED','reason':'seed-only contact'}
        r=rank.rank_choices(rows)
        self.assertEqual(r['policies']['min_area']['status'],'UNDEFINED_ON_SOME_CHOICES')
        self.assertIsNone(r['policies']['min_area']['selected_id'])
        self.assertEqual(r['policies']['min_area']['defined_subset_first'],'A')
        self.assertEqual(r['policies']['first_complete']['selected_id'],'A')
        with self.assertRaises(ValueError):rank.rank_choices([rows[0],rows[0]])

    def test_individual_group_members_keep_pair_delta_and_cutoff(self):
        c={'i':1,'j':2,'delta':(1,0),'k':3,'leaf':'P4',
            'E':[((0,0),'T'),((1,0),'T'),((1,1),'T'),((0,1),'T')],'z':((0,0),'X')}
        row=rank.row_from_cert('old',c,member={'i':4,'j':8,'delta':(4,0),'certificate_sha256':'source-member'})
        self.assertEqual((row['i'],row['j'],row['delta'],row['k']),(4,8,(4,0),3))
        self.assertEqual(row['certificate_sha256'],'source-member')

    def test_blocked_current_is_skipped_not_forced_into_a_corridor(self):
        S=engine.System('skip',{'Seed':['s',None,None,None],'A':[None,'g',None,None],'B':[None,'h',None,None]},
            {(0,0):'Seed'},2,1,box=(0,4,0,2))
        words={'O':[((0,1),'A')],'P':[((1,0),'A')],'V':[((2,0),'A')]}
        alpha=dict(S.seed);alpha[(1,0)]='B'
        scan={'strict':False,'legal_prefix':True,'current_compatible_after':False,'new_placements':1,'stop':None}
        ordered=[(n,w,{'index':0}) for n,w in enumerate(words.values())]
        with patch.object(engine,'order_H',return_value=ordered),patch.object(rank.observe,'_scan',return_value=(scan,alpha,{},words['O'])) as replay:
            result=rank.pair_ledger(S,words,{'E':words['O']},{'E':words['P']})
        self.assertEqual(replay.call_count,1)
        self.assertEqual(result['current_action'],'SKIP_BLOCKED')
        self.assertFalse(result['corridor_features'])

    def test_strict_old_replay_cannot_admit_an_ordered_current_stage(self):
        S=engine.System('unresolved',{'Seed':['s',None,None,None],'A':[None,'g',None,None],'B':[None,'h',None,None]},
            {(0,0):'Seed'},2,1,box=(0,4,0,2))
        words={'O':[((0,1),'A')],'P':[((1,0),'A')],'V':[((2,0),'A')]}
        alpha=dict(S.seed);alpha[(1,0)]='B'
        scan={'strict':True,'legal_prefix':True,'current_compatible_after':False,'new_placements':1,'stop':None}
        ordered=[(n,w,{'index':0}) for n,w in enumerate(words.values())]
        with patch.object(engine,'order_H',return_value=ordered),patch.object(rank.observe,'_scan',return_value=(scan,alpha,{},words['O'])):
            result=rank.pair_ledger(S,words,{'E':words['O']},{'E':words['P']})
        self.assertFalse(result['ordered_prefix_admitted'])
        self.assertEqual(result['stage_verdict'],'UNKNOWN_ORDERED_PREFIX')
        self.assertIsNone(result['corridor_features'])

    def test_source_projection_counts_uniqueness_and_completeness_claim(self):
        f={'source_good_calls':{r:[] for r in ('O','P','V')},'source_catalog_coverage':{
            r:{'source_good_count':0,'source_status':'COMPLETE','source_unresolved':[]} for r in ('O','P','V')}}
        self.assertTrue(all(rank.source_list_checks(f).values()))
        f['source_good_calls']['O']=[{'i':1,'j':3}]*2;f['source_catalog_coverage']['O']['source_good_count']=2
        self.assertFalse(rank.source_list_checks(f)['O_individual_pairs_unique'])
        f['source_catalog_coverage']['P']['source_good_count']=1
        self.assertFalse(rank.source_list_checks(f)['P_count_matches_provenance'])

    def test_strict_old_unresolved_with_P_compatible_does_not_replay_current(self):
        S=engine.System('strict-compatible',{'Seed':['s',None,None,None],'A':[None,'g',None,None]},
            {(0,0):'Seed'},2,1,box=(0,4,0,2))
        words={'O':[((0,1),'A')],'P':[((1,0),'A')],'V':[((2,0),'A')]}
        scan={'strict':True,'legal_prefix':True,'current_compatible_after':True,'new_placements':0,'stop':None}
        ordered=[(n,w,{'index':0}) for n,w in enumerate(words.values())]
        with patch.object(engine,'order_H',return_value=ordered),patch.object(rank.observe,'_scan',return_value=(scan,dict(S.seed),{},[])) as replay:
            result=rank.pair_ledger(S,words,{'E':words['O']},{'E':words['P']})
        self.assertTrue(result['P_compatible_after_old'])
        self.assertEqual(replay.call_count,1)
        self.assertEqual(result['current_action'],'NOT_REPLAYED_UNADMITTED_PREFIX')
        self.assertEqual(result['stage_verdict'],'UNKNOWN_ORDERED_PREFIX')


if __name__=='__main__':unittest.main()
