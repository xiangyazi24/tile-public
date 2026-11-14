import unittest
from _support import ROOT
from sim.mw17 import sim_audit_premises as audit


class PremiseAudit(unittest.TestCase):
    def test_unavailable_not_counterexample(self):
        self.assertEqual(audit.evidence_kind({'status':'FAILS','reason':'pair evidence rejected'}),'UNAVAILABLE')
        self.assertEqual(audit.evidence_kind({'status':'FAILS','reason':'full simulation hypothesis is not established',
            'witness':'finite globally reachable support cannot represent the unbounded target arm'}),'CONCRETE_COUNTEREXAMPLE')
        self.assertEqual(audit.evidence_kind({'status':'FAILS','reason':'native has no selected Lemma 5.8 pair'}),'CONCRETE_COUNTEREXAMPLE')

    def test_large_E_compaction_is_content_pinned(self):
        raw=[[[x,0],'A'] for x in range(50)]
        result=audit.compact({'E':raw})['E']
        self.assertEqual(result['length'],50)
        self.assertEqual(result['first_three'],raw[:3])
        self.assertEqual(len(result['sha256_canonical_json']),64)


if __name__=='__main__':unittest.main()
