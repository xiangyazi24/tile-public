"""Native model/NO_RETURN scope only; no call or closure measurements."""
import inspect
import json
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import no_return_zx as zx,shift4_zs,hosts,observe,absent_owner_zw as zw,ord2
from sim.core import seed_audit


class NoReturnAttempts(unittest.TestCase):
    def load(self):
        spec=json.loads((ROOT/'sim/fixtures/hosts/no_return_zx.json').read_text());base=json.loads((ROOT/'sim/fixtures/hosts/case3-ledger/zu.UNEQUAL-early-source-delta-10-seed-blocker.json').read_text())
        return base,spec

    def test_fixed_models_native_and_extra_seed_are_literal(self):
        base,spec=self.load();self.assertEqual(len(spec['attempts']),5)
        for recipe in spec['attempts']:
            case=zx.build(base,spec,recipe);S=shift4_zs.system(case);self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
            if recipe['mode'].startswith('exterior'):self.assertIn((16,-1),S.seed)
            for raw in case['paths'].values():
                A=hosts._word(raw);self.assertEqual(hosts.native_validation(S,A)['status'],'MATCH');self.assertEqual(observe._first_h_membership(S,A)['status'],'MATCH')

    def test_receiver_ALT_keeps_source_N_but_changes_native_fulltype(self):
        base,spec=self.load();case=zx.build(base,spec,spec['attempts'][2]);rows=case['table_NESW']
        self.assertIsNotNone(rows['R'][0]);self.assertIsNone(rows['ALT'][0]);self.assertEqual(rows['R'][2:],rows['ALT'][2:])
        self.assertTrue(inspect.signature(zw.attempt).parameters['run_closure'].default)

    def test_no_return_counts_boundary_oldnative_and_wrongtyped_overlaps_separately(self):
        base,spec=self.load();S=shift4_zs.system(zx.build(base,spec,spec['attempts'][0]));t,u=list(S.types)[:2]
        P=[((0,0),t),((1,0),t),((2,0),u)];F=[((1,0),t),((2,0),t)]
        r=zx.no_return(S,P,F,1,1);self.assertFalse(r['NO_RETURN']);self.assertTrue(r['strict_after_delta_NO_RETURN'])
        self.assertEqual(r['position_overlap_count'],2);self.assertEqual(r['fulltype_agreement_count'],1)
        self.assertEqual(r['boundary_at_delta_agreements'][0]['F_index'],0)
        self.assertIsNone(zx.no_return(S,P,F,None,None)['NO_RETURN'])

    def test_closure_disabled_upstream_and_failed_NO_RETURN_or_aftercompat_never_closes(self):
        base,spec=self.load();case=zx.build(base,spec,spec['attempts'][0]);P=hosts._word(case['paths']['P'])
        with patch.object(zw,'attempt',return_value={'status':'REJECTED_NATIVE','first_failed_field':'NATIVE'}) as upstream,patch.object(zx.splice_closure,'close') as close:
            zx.evaluate(case,deadline=123);self.assertFalse(upstream.call_args.kwargs['run_closure']);close.assert_not_called()
        fields={name:True for name in ('old_good_P4','old_full_replay','old_blocks_O','P_compatible_before','postfork_current_cutoff','current_good_allowed_leaf','stored_current_conflicts_old_F')}
        c=dict(leaf='P4',**{name:True for name in ord2.GOOD_FIELDS})
        for after,F in ((True,[P[1]]),(False,[])):
            row={'status':'MEASURED_FIXED_ATTEMPT','old_replay':{'retained_word':F},'alignment':{'delta':1,'older_geometric_index':1},
                'calls':{'current':{'certificate':c}},'legacy_seven_fields':fields,'postfork_old_bound':True,
                'post_current_replay_P_compatible':after,'actual_order':['O','P'],'closure_status':'NOT_ACTIVATED'}
            with patch.object(zw,'attempt',return_value=row),patch.object(zx.splice_closure,'close') as close:
                result=zx.evaluate(case,deadline=123);self.assertFalse(result['all_good_leaf_NO_RETURN_fields_hold']);close.assert_not_called()


if __name__=='__main__':unittest.main()
