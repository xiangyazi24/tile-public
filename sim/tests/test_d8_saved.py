"""Exact saved6H/13call D8 domain: all40vectors, stop first failed active stage."""
import collections
import itertools
import json
import unittest
from _support import ROOT
from sim.mw17 import fixtures,engine

class SavedD8(unittest.TestCase):
    def test_complete_saved_vector_tree(self):
        certificate=fixtures.read('d8/certificate.json');S=fixtures.system('d8')
        H=[[(tuple(p),t) for p,t in word] for word in certificate['complete_ordered_H']]
        domains=certificate['all_calls'];self.assertEqual(len(H),6)
        self.assertEqual([len(d) for d in domains],[2,1,2,1,5,2]);self.assertEqual(sum(map(len,domains)),13)
        terminal=collections.Counter()
        for vector in itertools.product(*(range(len(d)) for d in domains)):
            alpha=dict(S.seed);trace=[];status='ALL_BLOCKED'
            for stage,P in enumerate(H):
                if engine.conflicts(alpha,P):trace.append({'stage':stage,'skip':True});continue
                self.assertTrue(all(engine.conflicts(alpha,old) for old in H[:stage]))
                call=domains[stage][vector[stage]];E=[(tuple(p),t) for p,t in call['E']]
                F,beta=engine.replay(S,alpha,E);survives=not engine.conflicts(beta,P)
                trace.append({'stage':stage,'call_index':vector[stage],'leaf':call['leaf'],'retained':len(F),'survives':survives})
                if survives:status='FIRST_FAILED_STAGE';break
                self.assertGreaterEqual(len(F),call['k']+1);alpha=beta
            terminal[(status,json.dumps(trace,sort_keys=True))]+=1
        expected=json.loads((ROOT/'sim/expected/mw17/d8-history.json').read_text())
        actual={(row['status'],json.dumps(row['trace'],sort_keys=True)):row['raw_vector_multiplicity'] for row in expected['distinct_terminal_histories']}
        self.assertEqual(dict(terminal),actual);self.assertEqual(sum(terminal.values()),40)
