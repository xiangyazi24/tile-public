"""Tiny G2 driver boundary tests; never run the fixed population here."""
import copy
import json
import random
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import campaign, generators, harness
from sim.results import validate_outcome


class CampaignContract(unittest.TestCase):
    def test_exact_sampling_indices_and_physical_identity(self):
        self.assertEqual(campaign.N2_INDICES, (0,26,52,79,105,131,158,184,210,237,263,289,316,342,369))
        base = generators.host_185()
        ranked = copy.deepcopy(base); ranked['rank'] = {t: 100-n for n,t in enumerate(base['types'])}
        self.assertEqual(campaign.physical_id(base), campaign.physical_id(ranked))
        self.assertEqual(campaign.physical_id(base), campaign.physical_id(generators.host_185(m=1)))
        renamed = copy.deepcopy(base)
        renamed['types'] = {'rename_'+t:r for t,r in base['types'].items()}
        renamed['seed'] = {p:'rename_'+t for p,t in base['seed'].items()}
        renamed['rank'] = {'rename_'+t:n for t,n in base['rank'].items()}
        self.assertEqual(campaign.physical_id(base), campaign.physical_id(renamed))

    def test_frame_exact_N_and_off_frame_control(self):
        base = generators.host_185()
        result = campaign.frame_table(base)
        self.assertTrue(result['holds'])
        self.assertEqual((result['K_final'], result['N']), (17, 360))
        self.assertEqual(result['legacy_canonical_hash'], harness.canonical_hash(base))
        larger = copy.deepcopy(base); larger['zone']['N'] += 1; larger['true_zone']['N'] += 1
        self.assertFalse(campaign.frame_table(larger)['checks']['exact_N'])
        control = campaign.frame_table(generators.host_185(m=1))
        self.assertFalse(control['holds'])
        self.assertFalse(control['checks']['seed_support_cross'])

    def test_mutation_deduplication_failed_slot_and_off_frame_not_replaced(self):
        parent = generators.host_201(m=1)
        rank_only = copy.deepcopy(parent); rank_only['rank'] = {t:100-n for n,t in enumerate(parent['types'])}
        off_frame = generators.host_185(m=1)
        proposals = [(rank_only,'rank'), (off_frame,'selected-off-frame'), (off_frame,'duplicate'), None, None]
        with patch.object(campaign.mutate, 'mutate', side_effect=proposals) as mocked:
            rows = campaign.mutation_slots([('p0',parent),('p1',parent)], random.Random(1), max_proposals=3)
        self.assertEqual([r['slot_status'] for r in rows], ['EMITTED','NO_CHILD_WITHIN_CAP'])
        self.assertEqual(rows[0]['operator'], 'selected-off-frame')
        self.assertFalse(campaign.frame_table(rows[0]['description'])['holds'])
        self.assertEqual(rows[0]['attempts'][0]['status'], 'PHYSICAL_DUPLICATE')
        self.assertEqual(rows[1]['attempts'][0]['status'], 'PHYSICAL_DUPLICATE')
        self.assertTrue(all(call.kwargs['tries'] == 1 for call in mocked.call_args_list))

    def test_actual_tiny_closure_cap_stays_unknown(self):
        desc = generators.host_201()
        config = dict(campaign.PROTOCOL, states_cap=1, edges_cap=1, tiles_cap=2, seconds=.05, validation_seconds=.05)
        result = campaign.worker_result(desc, config=config)
        validate_outcome(json.loads(json.dumps(result,sort_keys=True)))
        self.assertEqual(result['computation']['closure_status'], 'UNKNOWN')
        self.assertEqual(result['closure_status'], 'UNKNOWN')
        self.assertEqual(result['claim']['status'], 'UNKNOWN')
        self.assertEqual(result['caps']['worker_cpu_seconds'], 22)
        self.assertEqual(result['fixture_test']['status'], 'NOT_RUN')

    def test_isolated_wall_cap_produces_bound_unknown_envelope(self):
        desc = generators.host_185()
        with tempfile.TemporaryDirectory() as directory:
            with patch.object(campaign.subprocess, 'run', side_effect=subprocess.TimeoutExpired('fixture',.001)):
                result = campaign.run_isolated(desc, directory, remaining_seconds=.001)
            validate_outcome(result)
            self.assertEqual(result['claim']['status'], 'UNKNOWN')
            self.assertEqual(result['computation']['reason'], 'WORKER_WALL_CAP')
            receipt = json.loads((Path(directory)/'process.json').read_text())
            self.assertEqual(receipt['wall_limit'], .001)
            self.assertEqual(receipt['command'][1:3], ['-I', '-B'])
            saved = json.loads((Path(directory)/'description.json').read_text())
            self.assertEqual(list(saved['types']), list(desc['types']))
            self.assertEqual(list(saved['seed']), list(desc['seed']))

    def test_failed_and_off_frame_slots_are_saved_without_closure(self):
        parent = generators.host_185(m=1)
        slots = [dict(id='inverse-m1-00',generator='inverse',m=1,slot=0,parent_id='p',parent=parent,
                      description=parent,attempts=[],slot_status='EMITTED'),
                 dict(id='mutation-m1-00',generator='mutation',m=1,slot=0,parent_id='p',parent=parent,
                      description=None,attempts=[{'status':'FILTER_REJECTED_OR_UNSUPPLIED'}],
                      slot_status='NO_CHILD_WITHIN_CAP')]
        with tempfile.TemporaryDirectory() as directory:
            out=Path(directory)/'pilot'
            with patch.object(campaign,'make_slots',return_value=slots), patch.object(campaign,'run_isolated') as closure:
                result=campaign.run_campaign(out)
            closure.assert_not_called()
            self.assertEqual(result['slots'],2)
            rows=json.loads((out/'table.json').read_text())
            self.assertEqual([r['slot_status'] for r in rows],['EMITTED','NO_CHILD_WITHIN_CAP'])
            self.assertTrue(all(r['closure_status']=='UNKNOWN' for r in rows))
            self.assertEqual([r['closure_reason'] for r in rows], ['FRAME_OFF','NO_CHILD_WITHIN_CAP'])
            self.assertTrue((out/'inverse-m1-00/description.json').is_file())
            self.assertTrue((out/'mutation-m1-00/parent.json').is_file())
            self.assertEqual(result['G3'],'NOT_RUN')

    def test_stop_keeps_every_remaining_slot_unknown(self):
        parent = generators.host_185()
        slots = [dict(id=f'inverse-m2-{n:02d}',generator='inverse',m=2,slot=n,parent_id='p',parent=parent,
                      description=parent,attempts=[],slot_status='EMITTED') for n in range(2)]
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)/'stopped'
            def supplied_slots(seed):
                (out/'STOP').write_text('stop before first worker\n')
                return slots
            with patch.object(campaign,'make_slots',side_effect=supplied_slots), patch.object(campaign,'run_isolated') as closure:
                result=campaign.run_campaign(out)
            closure.assert_not_called()
            rows=json.loads((out/'table.json').read_text())
            self.assertEqual(result['slots'],2)
            self.assertEqual([r['closure_reason'] for r in rows],['STOP_FILE','STOP_FILE'])
            self.assertTrue(all(r['claim']['status']=='UNKNOWN' for r in rows))


if __name__=='__main__':
    unittest.main()
