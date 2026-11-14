"""Fixed native paths/copy matches and no-closure precondition guard."""
import json
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import ray_pair_zz as zz,shift4_zs,hosts,observe
from sim.core import seed_audit


class RayPairAttempts(unittest.TestCase):
    def load(self):
        spec=json.loads((ROOT/'sim/fixtures/hosts/ray_pair_zz.json').read_text());base=json.loads((ROOT/'sim/fixtures/hosts/case3-ledger/zu.UNEQUAL-early-source-delta-10-seed-blocker.json').read_text())
        return base,spec

    def test_fixed_native_paths_and_added_seed(self):
        base,spec=self.load();self.assertEqual(len(spec['attempts']),5)
        for recipe in spec['attempts']:
            case=zz.build(base,spec,recipe);S=shift4_zs.system(case);self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
            for raw in case['paths'].values():
                A=hosts._word(raw);self.assertEqual(hosts.native_validation(S,A)['status'],'MATCH')
                self.assertEqual(observe._first_h_membership(S,A)['status'],'MATCH');self.assertTrue(all(S.inbox(p) for p,t in A))
            if recipe['mode']!='inherited':self.assertIn((16,-1),S.seed)

    def test_nonpriority_copy_matches_are_fulltype_and_ALT_keeps_positive_source_E(self):
        base,spec=self.load();case=zz.build(base,spec,spec['attempts'][4]);P=hosts._word(case['paths']['P']);at=lambda p:next(t for q,t in P if q==p)
        for a,b in (((7,-3),(1,-5)),((8,-3),(2,-5)),((9,-3),(3,-5)),((11,-2),(5,-4))):self.assertEqual(at(a),at(b))
        alt=zz.build(base,spec,spec['attempts'][2]);self.assertIsNotNone(alt['table_NESW']['R'][1]);self.assertIsNone(alt['table_NESW']['ALT'][1])
        self.assertEqual(alt['table_NESW']['R'][2:],alt['table_NESW']['ALT'][2:])

    def test_rejected_native_row_never_calls_closure_or_invents_loop(self):
        base,spec=self.load();case=zz.build(base,spec,spec['attempts'][0])
        row={'status':'REJECTED_NATIVE_OR_SEED','first_failed_field':'NATIVE_OR_SEED'}
        with patch.object(zz.zw,'attempt',return_value=row) as observer,patch.object(zz.splice_closure,'close') as close:
            r=zz.evaluate(case,deadline=100);self.assertFalse(observer.call_args.kwargs['run_closure']);close.assert_not_called()
            self.assertIsNone(r['ray_pair_audit']['native_P3_complete'])


if __name__=='__main__':unittest.main()
