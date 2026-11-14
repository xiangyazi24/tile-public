"""Calibrated proper-carrier interval regressions.

These do not assert full paper simulation, nor admit an off-frame counterexample.
"""
import unittest
from functools import lru_cache
from _support import ROOT
from sim.mw17 import n2_root_meet as R
from sim.mw17 import harness, premises
from sim.mw17.zone_admission import FlippedLZone


@lru_cache(None)
def row(index):
    return R.run(R.PROPER_DESIGNS[index-1][1]())


class ProperCarrier(unittest.TestCase):
    def test_budget_is_eight_fixed_purposeful_designs(self):
        self.assertEqual(len(R.PROPER_DESIGNS),8)
        self.assertEqual([n for n,_,_ in R.PROPER_DESIGNS],['PC'+str(i) for i in range(1,9)])

    def test_all_eight_have_exhaustive_global_containment_certificates(self):
        for i in range(1,9):
            r=row(i);d=r['description'];S=harness.from_json(d)
            self.assertEqual(r['zone_gate'],'YES')
            self.assertEqual(r['admission']['closure']['status'],'COMPLETE')
            self.assertTrue(r['admission']['certificate']['queue_exhausted'])
            self.assertEqual(premises.check_zone(S.physical_system,FlippedLZone(d['m'],d['zone']['N']),r['admission'],h=d['h'])['status'],'HOLDS')

    def test_control_mu_tau_are_equal_and_carriers_complete(self):
        for i,mu,length in ((1,60,61),(2,62,63),(3,70,73)):
            p=R.proper_interval_probe(row(i))['pairs'][0]
            self.assertEqual((p['O_tags'],p['H_tags']),(('O','Tb'),('H','Tb')))
            self.assertTrue(p['same_complete_class_suffix'])
            self.assertEqual((p['mu_O'],p['tau_H'],p['retained_length_m']),(mu,mu,length))
            self.assertFalse(p['strict_interval_nonempty'])
            self.assertFalse(p['proper_carrier'])
            self.assertFalse(p['H_live'])
            self.assertFalse(p['K_supplies_actual_stop'])

    def test_own_root_is_preserved_and_no_postcutoff_root_contact_is_installed(self):
        for i in range(1,9):
            for ret in R.proper_interval_probe(row(i))['returns']:
                self.assertTrue(ret['root_preserved'])
                self.assertTrue(ret['E_simple'])
                self.assertIsNone(ret['root_conflict_index'])
                self.assertEqual(ret['post_cutoff_root_contacts'],[])
                self.assertTrue(ret['closing_request_is_excluded'])

    def test_same_complete_suffix_conflict_implication(self):
        for i in range(1,9):
            for p in R.proper_interval_probe(row(i))['pairs']:
                if p['same_complete_class_suffix'] and p['mu_O'] is not None:
                    self.assertIsNotNone(p['tau_H'])
                    self.assertLessEqual(p['tau_H'],p['mu_O'])

    def test_own_root_detours_change_class_and_destroy_selected_pair(self):
        for i in (4,5):
            r=row(i);ns=R.analyse(r)['natives']
            self.assertEqual(len(ns),3)
            self.assertEqual([n['class']['y'] for n in ns],[3,-2,-2])
            self.assertEqual([n['pair'] is None for n in ns],[False,True,True])
            self.assertEqual(r['premises']['pair']['status'],'FAILS')
            self.assertEqual(r['premises']['E-construction']['status'],'FAILS')
            self.assertEqual([n['action'] for n in ns],['REPLAY','SKIP','SKIP'])

    def test_seed_spurs_change_return_instead_of_cutting_a_fixed_old_return(self):
        for i,length,x in ((6,53,10),(7,57,14)):
            r=row(i);rs=R.proper_interval_probe(r)['returns']
            owner=next(x for x in rs if x['tags']==('O','Tb'))
            self.assertEqual(owner['E_length'],length)
            self.assertEqual(owner['closing_request'][0],(x,-1))
            self.assertIsNone(owner['mu_O'])
            self.assertFalse(owner['closing_request_in_E_positions'])
            self.assertEqual(r['premises']['seed']['status'],'FAILS')
            self.assertTrue(r['premises']['seed']['stable'])
            self.assertEqual([n['root_tail'] for n in R.analyse(r)['natives']],[('H','Tb'),('O','Tb'),('O','Ta')])

    def test_seed_at_common_conflict_erases_successful_paths(self):
        r=row(8)
        self.assertEqual(r['measurement']['actual_order'],[])
        self.assertEqual(r['premises']['complete-H']['exact_count'],0)
        self.assertEqual(r['premises']['seed']['status'],'FAILS')

    def test_no_literal_counterexample_or_interval_is_admitted(self):
        for i in range(1,9):
            r=row(i);p=R.proper_interval_probe(r)
            self.assertEqual(r['premises']['simulation']['status'],'FAILS')
            self.assertEqual(p['literal_class_count'],0)
            self.assertTrue(all(not x['cut_in_requested_interval'] for x in p['pairs']))


if __name__=='__main__':
    unittest.main()
