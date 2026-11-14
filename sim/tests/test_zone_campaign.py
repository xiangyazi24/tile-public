import unittest
import tempfile
import json
from pathlib import Path
from sim.mw17.zone_campaign import aggregate, confirmed_survivor, upgrade_existing

class CampaignTests(unittest.TestCase):
    def test_only_certified_with_inward_counts(self):
        rows=[{'family':'x','admission':{'status':a},'counts':{'inward_pairs':n,'certified_inward_pairs':n if a=='YES' else 0,'certified_inward_system_with_complete_pair_coverage':int(a=='YES' and n>0)}} for a,n in [('YES',2),('YES',0),('UNKNOWN',3),('NO',1)]]
        result=aggregate(rows)['x']
        self.assertEqual(result['certified_with_inward'],1)
        self.assertEqual(result['zone_UNKNOWN'],1)
        self.assertEqual(result['inward_pairs'],6)
    def test_uncertified_never_survives(self):
        self.assertFalse(confirmed_survivor({'admission':{'status':'UNKNOWN'},'pairs':[{'GB4':True,'class':{'status':'YES'}}]}))
    def test_survivor_requires_full_schedule_and_pair(self):
        row={'admission':{'status':'YES'},'counts':{'certified_inward_pairs':1},'printed_schedule':{'status':'COMPLETE','survivors':[3]}}
        self.assertTrue(confirmed_survivor(row))
        row['printed_schedule']['status']='UNKNOWN'
        self.assertFalse(confirmed_survivor(row))
    def test_raw_inward_is_not_target_credit(self):
        row={'family':'x','admission':{'status':'YES'},'counts':{'inward_pairs':4,'certified_inward_pairs':0}}
        self.assertEqual(aggregate([row])['x']['certified_with_inward'],0)

    def test_resume_mixed_measured_and_escape_rows(self):
        called=[]
        def migrate(row, admission):
            called.append(admission['status']);row['counts']={'certified_inward_pairs':2}
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'row.json'
            path.write_text(json.dumps({'admission':{'status':'YES'},'printed_schedule':{}}))
            measured=upgrade_existing(path,migrate)
            path.write_text(json.dumps({'admission':{'status':'NO'},'counts':{}}))
            escape=upgrade_existing(path,migrate)
        self.assertEqual(called,['YES'])
        self.assertEqual(measured['counts']['certified_inward_pairs'],2)
        self.assertEqual(escape['counts'],{})
        self.assertEqual(len(escape['previous_evidence_sha256']),64)
