"""R6 schema tests only; final actual-manifest gate is a separate recorded command."""
import copy
import unittest
from _support import ROOT
from sim.migration import LIVE_GROUPS, LIVE_SLICE_INVENTORY, NEW_CONTRACT_INVENTORY, validate_manifest


def specimen():
    rows = {}
    for group in LIVE_GROUPS:
        entries=[];contracts=[]
        for index,(source,function) in enumerate(sorted(LIVE_SLICE_INVENTORY[group] | NEW_CONTRACT_INVENTORY.get(group,set()))):
            contract=(source,function) in NEW_CONTRACT_INVENTORY.get(group,set())
            entry = {'slice_id':group+'-'+str(index), 'status':'CONTRACT_TEST_SCOPE_ACCEPTED' if contract else 'ACCEPTED_COMPARISON_SCOPE',
                     'source_path':source, 'function':function, 'start_line':1, 'end_line':2,
                     'file_sha256':'1'*64, 'slice_sha256':'2'*64,
                     'fixture_ids':['fixture'], 'comparison_commit':'4'*40, 'result_hash':'5'*64,
                     'scope':'only named function and fixture',
                     'consumers':[{'path':'sim/model.py','function':'run'}],
                     'G1_accepted':False, 'MERGE_accepted':False}
            if contract:
                entry['contract_authority']={'path':'review315','sha256':'3'*64}
                entry['contract_validator']={'path':'sim/tests/test_contract.py','sha256':'6'*64,'result_hash':'7'*64,'kind':'explicit_contract_tests','scope':'new public contract only','expected_predicates':['required failure yields UNKNOWN']}
                contracts.append(entry)
            else:
                entry['predecessor']={'path':'sim/fixtures/example.py.txt','sha256':'3'*64}
                entry['independent_validator']={'path':'sim/fixtures/oracle.py.txt','sha256':'6'*64,'result_hash':'7'*64,'kind':'frozen_predecessor','scope':'exact fixture'}
                entries.append(entry)
        rows[group]={'comparison_commit':'4'*40,'accepted_result_hash':'5'*64,'fixture_ids':['fixture'],'accepted_source_slices':entries,'new_contract_slices':contracts}
    return {'disposition_coverage':rows}


class MigrationInvariant(unittest.TestCase):
    def test_complete_synthetic_comparison_records(self):
        result=validate_manifest(specimen())
        self.assertEqual(len(result['slices_checked']),sum(map(len,LIVE_SLICE_INVENTORY.values()))+sum(map(len,NEW_CONTRACT_INVENTORY.values())))
        self.assertFalse(result['MERGE_accepted']);self.assertFalse(result['G1_accepted'])

    def test_each_missing_slice_field_is_rejected(self):
        for key in specimen()['disposition_coverage']['P07']['accepted_source_slices'][0]:
            bad=specimen();del bad['disposition_coverage']['P07']['accepted_source_slices'][0][key]
            with self.subTest(field=key), self.assertRaises(ValueError):validate_manifest(bad)

    def test_each_missing_live_group_and_row_binding_is_rejected(self):
        for group in LIVE_GROUPS:
            bad=specimen();del bad['disposition_coverage'][group]
            with self.subTest(group=group), self.assertRaises(ValueError):validate_manifest(bad)
        for key in ['comparison_commit','accepted_result_hash','accepted_source_slices']:
            bad=specimen();bad['disposition_coverage']['M06'][key]=None
            with self.subTest(field=key), self.assertRaises(ValueError):validate_manifest(bad)

    def test_independent_validator_cannot_be_shared_core_or_incomplete(self):
        for key in ['path','sha256','result_hash','kind','scope']:
            bad=specimen();del bad['disposition_coverage']['M06']['accepted_source_slices'][0]['independent_validator'][key]
            with self.subTest(field=key), self.assertRaises(ValueError):validate_manifest(bad)
        bad=specimen();bad['disposition_coverage']['M06']['accepted_source_slices'][0]['independent_validator']['kind']='shared_core_validation'
        with self.assertRaises(ValueError):validate_manifest(bad)

    def test_duplicate_identity_and_unscoped_acceptance_rejected(self):
        for key,value in [('slice_id','P08-0'),('comparison_commit','8'*40),('result_hash','pending'),('G1_accepted',True),('MERGE_accepted',True)]:
            bad=specimen();bad['disposition_coverage']['P07']['accepted_source_slices'][0][key]=value
            with self.subTest(field=key), self.assertRaises(ValueError):validate_manifest(bad)

    def test_missing_live_function_and_undeclared_fixtures_rejected(self):
        bad=specimen();bad['disposition_coverage']['P08']['accepted_source_slices'].pop()
        with self.assertRaises(ValueError):validate_manifest(bad)
        bad=specimen();bad['disposition_coverage']['P07']['accepted_source_slices'][0]['fixture_ids']=['undeclared']
        with self.assertRaises(ValueError):validate_manifest(bad)
        bad=specimen();bad['disposition_coverage']['P07']['accepted_source_slices'][0]['independent_validator']['path']='sim/core/physical.py'
        with self.assertRaises(ValueError):validate_manifest(bad)

    def test_new_contract_cannot_claim_predecessor_parity(self):
        bad=specimen();bad['disposition_coverage']['M03']['new_contract_slices'][0]['contract_validator']['kind']='frozen_predecessor'
        with self.assertRaises(ValueError):validate_manifest(bad)
