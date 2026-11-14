"""Population accounting and bounded admission classification controls."""
import unittest
from types import SimpleNamespace
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import zone_population as population


class ZonePopulationTests(unittest.TestCase):
    def test_compaction_preserves_replay_flags_discards_large_analysis(self):
        cert={'leaf':'P4','E':[[[1,0],'t']],'Q':[[[1,0],'t']], 'huge_analysis':object()}
        cert.update({f:True for f in population.ord2.GOOD_FIELDS})
        raw={'H':{'complete':True,'members':[],'escape_witnesses':[object()]},
             'raw_calls':[{'certificate':cert,'permitted':True,'status':'COMPLETE'}],
             'histories':[{'assignment':[0],'huge_snapshots':object()}]}
        compact=population.compact_population(raw)
        self.assertNotIn('huge_analysis',compact['raw_calls'][0]['certificate'])
        self.assertTrue(population.ord2.good(compact['raw_calls'][0]['certificate']))
        self.assertNotIn('huge_snapshots',compact['histories'][0])
        self.assertNotIn('escape_witnesses',compact['H'])

    def test_nonmatching_validation_status_rejects_class(self):
        system=SimpleNamespace(seed={(0,0):'s'},physical_system=SimpleNamespace(temperature=1,types={}))
        description={'m':1,'h':10,'ell2':3,'zone':{'N':1}}
        diagnostic={'raw_population':{'H':{'complete':True,'members':[{'seed_parent':(0,0),'path':[]}]}}}
        with patch.object(population.harness,'from_json',return_value=system), \
             patch.object(population,'validate_word',return_value={'status':'MISMATCH'}):
            result=population.class_checks(description,diagnostic,{'status':'YES'})
        self.assertIs(result['checks']['physical_valid_complete_H'],False)
        self.assertEqual(result['status'],'NO')

    def test_incomplete_H_never_complete_schedule(self):
        self.assertEqual(population.printed_scan({}, {'H':{'complete':False}})['status'],'UNKNOWN')

    def test_early_live_and_skip_are_distinct(self):
        observations=[{'inward':True,'fork_on_retained_pumped_branch':True,'H_live':True,'b_le_mu':True},
                      {'inward':True,'fork_on_retained_pumped_branch':True,'H_live':False,'b_le_mu':True},
                      {'inward':True,'fork_on_retained_pumped_branch':True,'H_live':True,'b_le_mu':None}]
        row={'family':'test','class':{'status':'UNKNOWN'},'admission':{'status':'UNKNOWN'},
             'diagnostic':{'summary':{'candidates':observations}},'printed_schedule':{'status':'UNKNOWN'}}
        result=population.family_counts([row])['test']
        self.assertEqual(result['live_inward_observations'],2)
        self.assertEqual(result['live_early_b_le_mu'],1)
        self.assertEqual(result['skipped_b_le_mu'],1)
        self.assertEqual(result['YES'],0)
        self.assertEqual(result['UNKNOWN'],1)
        self.assertEqual(result['survivors'],0)

    def test_cap_and_bases_without_enumeration(self):
        def enlarge(source,m,stretch,N):
            return {'name':str(m),'m':m,'stretch':stretch,'zone':{'N':N}},{}
        def generated(family,m):
            return {'types':{},'generator':{'family':family},'zone':{}}
        with patch.object(population,'enlarge_frozen',side_effect=enlarge), \
             patch.object(population.generators,'n2_path_family',side_effect=generated), \
             patch.object(population.mutate,'mutate',return_value=None):
            rows=population.population({},maximum=8)
        self.assertEqual(len(rows),8)
        self.assertEqual([(d['m'],d['stretch']) for _,d in rows[:2]],[(12,6),(16,8)])
        self.assertTrue({'diagonal-rep','folded-west','different-roots','vertical-control'} <= {f for f,_ in rows})

if __name__=='__main__':unittest.main()
