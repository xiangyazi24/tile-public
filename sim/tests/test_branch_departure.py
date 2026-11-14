"""Endpoint-family, incompatible-recontact and invalid-native guards."""
import hashlib
import json
import time
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import branch_departure as B,hosts,shift4_zs


class BranchDepartureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads((ROOT/'sim/fixtures/hosts/branch_departure.json').read_text())['models']

    def test_literal_model_identity_and_inventory(self):
        self.assertEqual(len(self.data),4)
        for entry in self.data:
            raw=json.dumps(entry['model'],sort_keys=True,separators=(',',':')).encode()
            self.assertEqual(hashlib.sha256(raw).hexdigest(),entry['provenance']['model_canonical_sha256'])
            self.assertEqual(entry['model']['K'],len({tuple(v) for v in entry['model']['table_NESW'].values()}))
        self.assertEqual([x['model']['K'] for x in self.data],[258,257,258,257])

    def test_endpoint_candidate_uses_excluded_successor(self):
        entry=self.data[1];S=shift4_zs.system(entry['model']);P=hosts._word(entry['model']['paths']['P']);c=entry['regression_reference'];Q=hosts._word(c['Q']);W=entry['supplied_candidates']['endpoint_splice']
        fields=B.p4_candidate_fields(S,P,c,W)
        self.assertTrue(fields['admitted_supplied_member']);self.assertTrue(fields['family_record']['at_end_of_E'])
        self.assertEqual(fields['family_record']['turn_ranks'],(2,1))
        departure=B.last_branch_departure(S,P,Q,c['j'],len(Q),hosts._word([c['z_Q']])[0])
        self.assertEqual((departure['P_index'],departure['E_index']),(95,97));self.assertTrue(departure['reference_uses_excluded'])
        self.assertFalse(departure['strict_nonpriority'])

    def test_wrongtype_contact_does_not_pay_compatible_departure(self):
        entry=self.data[0];S=shift4_zs.system(entry['model']);P=hosts._word(entry['model']['paths']['P']);c=entry['regression_reference'];Q=hosts._word(c['Q'])
        r=B.last_branch_departure(S,P,Q,c['j'],len(Q),hosts._word([c['z_Q']])[0]);self.assertFalse(r['typed']);self.assertIsNone(r['strict_nonpriority'])

    def test_native_repeat_never_runs_a_call(self):
        with patch.object(B.choices,'call_with_bounds',side_effect=AssertionError('must not call')):
            row=B.audit_model(self.data[2],deadline=time.process_time()+2)
        self.assertEqual(row['status'],'REJECTED_NATIVE');self.assertEqual(row['calls'],{})

    def test_period_cap_is_unknown_not_an_escape(self):
        cap={'leaf':'ESCAPE','reason':'P1: pump exceeds declared period bound'}
        with patch.object(B.choices,'call_with_bounds',return_value=(cap,60)):
            row=B.audit_model(self.data[0],deadline=time.process_time()+2)
        self.assertEqual(row['status'],'UNKNOWN_PERIOD_CAP');self.assertNotIn('literal_escape',row)

    def test_unvalidated_raw_escape_stays_unknown(self):
        with patch.object(B.choices,'paid_escape',return_value={'status':'UNKNOWN','reason':'validation unavailable'}):
            row=B.audit_model(self.data[3],deadline=time.process_time()+3)
        self.assertEqual(row['status'],'UNKNOWN_ESCAPE_VALIDATION')
        self.assertEqual(row['calls']['current']['certificate']['leaf'],'ESCAPE')


if __name__=='__main__':unittest.main()
