"""Publication failure canary; the 5000-step benchmark is always mocked here."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.core import PhysicalSystem
from sim.results import validate_outcome
import replay_performance as performance


class PerformancePublication(unittest.TestCase):
    def test_failed_predicate_publishes_unknown_coverage_and_exits_one(self):
        published={}
        def fake_benchmark(temperature,steps,max_seconds):
            self.assertEqual(steps,5000)
            model=PhysicalSystem(2,{'g':temperature},{'S':[None,'g',None,None]},
                                 {(0,0):'S'},temperature=temperature)
            row={'temperature':temperature,'steps':0,'status':'MISMATCH','gate_success':False,
                 'checks':{'forced_publication_only_failure':False},
                 'model':{'dimension':2,'temperature':temperature,'glues':{'g':temperature},
                          'types':{'S':[None,'g',None,None]},'seed':[[[0,0],'S']]}}
            return model,row
        def capture(path,text):
            published['result']=json.loads(text)
            return len(text)
        with patch.object(performance,'benchmark',side_effect=fake_benchmark) as benchmark, \
             patch.dict(performance.os.environ,{'BATCH_JOB_ID':'publication-only-probe'}), \
             patch.object(performance.sys,'argv',['replay_performance.py','--out','unused-publication-probe.json']), \
             patch.object(performance.resource,'setrlimit'), \
             patch.object(Path,'mkdir',autospec=True), \
             patch.object(Path,'write_text',autospec=True,side_effect=capture):
            with self.assertRaises(SystemExit) as stopped:performance.main()
        self.assertEqual(stopped.exception.code,1)
        self.assertEqual(benchmark.call_count,2)
        result=published['result'];validate_outcome(result)
        self.assertEqual(result['computation']['status'],'MISMATCH')
        self.assertFalse(result['computation']['gate_success'])
        self.assertEqual([row['status'] for row in result['coverage']['required_components']],['UNKNOWN','UNKNOWN'])
        self.assertTrue(all(row['steps']==0 for row in result['computation']['rows']))

if __name__=='__main__':unittest.main()
