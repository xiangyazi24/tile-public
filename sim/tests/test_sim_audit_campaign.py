"""Small independent controls for literal contact and native/carrier distinction."""
import unittest
from _support import ROOT
from sim.mw17 import harness
from sim.mw17.zone_pair_audit import _conflict
from sim.mw17.sim_audit_campaign import literal_first_contact_after_q, typed_suffix_length
class AuditControls(unittest.TestCase):
 def setUp(self):
  self.S=harness.from_json({'name':'audit','types':{'T':['a']*4,'U':['b']*4},'seed':{'0,0':'T'},'m':1,'h':10,'ell2':3,'zone':{'kind':'flippedL','m':1,'N':16}})
 def test_literal_contact_counts_agreement_not_only_conflict(self):
  E=[((0,0),'T'),((1,0),'T'),((2,0),'U')];F=[((0,0),'T'),((1,0),'T'),((2,0),'T')]
  self.assertEqual(literal_first_contact_after_q(E,F,0),1)
  self.assertEqual(_conflict(self.S,E,dict(F)),2)
  self.assertEqual(literal_first_contact_after_q(E,F,1),2)
  self.assertIsNone(literal_first_contact_after_q(E,F,2))
 def test_native_suffix_does_not_imply_retained_carrier_suffix(self):
  B=[((0,0),'T'),((1,0),'T'),((2,0),'T')]
  H=[((0,1),'T'),((1,0),'T'),((2,0),'T')]
  FB=[((0,0),'T'),((1,0),'U')]
  self.assertEqual(typed_suffix_length(self.S,B,H),2)
  self.assertEqual(typed_suffix_length(self.S,FB,H),0)
