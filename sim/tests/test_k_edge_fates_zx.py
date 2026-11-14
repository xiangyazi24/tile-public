import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from _support import ROOT
from sim.mw17 import k_edge_fates_zx as X, cut_population_zw as Z
from sim.results import snapshot
from test_win_seed_zv import fixture


class KEdgeFates(unittest.TestCase):
    def test_all_occurrences_and_exact_505_predicate(self):
        S,H,calls,cs=fixture();ks=[0,0];ranks={0:0,1:1}
        rows=X.occurrences(S,H,calls,cs,ks,ranks)
        old=Z.static_cut_counts(S,H,calls,cs,ks)
        self.assertEqual(len(rows),old['kW_ge_kP']['position_witnesses'])
        self.assertEqual({(r['W'],r['P']) for r in rows},set(map(tuple,old['kW_ge_kP']['edges'])))
        self.assertEqual(len({r['occurrence_id'] for r in rows}),len(rows))

    def test_reference_stop_and_blocker_birth(self):
        S,H,calls,cs=fixture()
        rows=X.occurrences(S,H,calls,cs,[0,0],{0:0,1:1})
        result=X.observe_order(S,H,calls,[0,1],rows)
        self.assertEqual(result['stop_count'],1)
        hit=next(r for r in rows if r['W']==0 and r['P']==1)
        self.assertEqual(hit['fate'],'V_ACTUAL_STOP_AT_b')
        self.assertEqual(hit['P_step']['stop_birth']['member'],0)
        self.assertEqual(hit['P_step']['stop_birth']['own_index'],hit['a'])
        reverse=X.occurrences(S,H,calls,cs,[0,0],{0:0,1:1})
        X.observe_order(S,H,calls,[1,0],reverse)
        blocked_log=X.observe_order(S,H,calls,[1,0],[])
        blocker=blocked_log['steps'][1]['first_blocker']
        self.assertEqual(blocked_log['steps'][1]['action'],'SKIPPED')
        self.assertEqual(blocker['birth']['member'],1)

    def test_exhaustive_ties_find_order_and_cap_is_unknown(self):
        S,H,calls,cs=fixture()
        rows=X.occurrences(S,H,calls,cs,[0,0],{0:0,1:1})
        target=next(r for r in rows if r['W']==0 and r['P']==1)
        target['fate']='I_P_ALREADY_BLOCKED'
        out=X.tie_search(S,H,calls,[0,0],[target],seconds=2)
        self.assertEqual(out['status'],'COMPLETE')
        witness=out['results'][target['occurrence_id']]
        self.assertEqual(witness['status'],'FOUND')
        self.assertEqual(witness['full_order'],[0,1])
        cap=X.tie_search(S,H,calls,[0,0],[target],states_cap=1,seconds=2)
        self.assertEqual(cap['status'],'UNKNOWN_CAP')
        self.assertEqual(cap['results'][target['occurrence_id']]['status'],'UNKNOWN')
        # Reverse k order exhaustively forbids earlier W.
        absent=X.tie_search(S,H,calls,[1,0],[target],seconds=2)
        self.assertEqual(absent['results'][target['occurrence_id']]['status'],'ABSENT_EXHAUSTIVE')

    def test_agreement_reaching_owner_counts_with_other_birth(self):
        S,H,calls,cs=fixture()
        rows=X.occurrences(S,H,calls,cs,[0,0],{0:0,1:1})
        target=next(r for r in rows if r['W']==0 and r['P']==1)
        target['fate']='I_P_ALREADY_BLOCKED'
        # Member 2 first installs E0; member 0 has an off-owner native here,
        # so replay 0 can agree through a. This tests search policy directly.
        H=[H[1],H[1],H[1]];calls=dict(calls,**{})
        calls[2]=copy.deepcopy(calls[0])
        out=X.tie_search(S,H,calls,[0,0,-1],[target],seconds=2)
        witness=out['results'][target['occurrence_id']]
        self.assertEqual(witness['status'],'FOUND')
        self.assertEqual(witness['owner_birth']['member'],2)
        self.assertFalse(witness['owner_born_by_W'])

    def test_physical_owner_can_precede_W_and_P_first_stop_is_saved(self):
        S,H,calls,cs=fixture()
        target=next(r for r in X.occurrences(S,H,calls,cs,[0,0],{0:0,1:1}) if r['W']==0 and r['P']==1)
        target['fate']='I_P_ALREADY_BLOCKED'
        H=H+[H[1]];calls=dict(calls);calls[2]=copy.deepcopy(calls[0])
        out=X.tie_search(S,H,calls,[1,0,-1],[target],seconds=2)
        witness=out['results'][target['occurrence_id']]
        self.assertEqual(witness['status'],'FOUND')
        self.assertEqual(witness['owner_birth']['member'],2)
        self.assertFalse(witness['W_earlier_reached_a'])
        self.assertEqual(witness['P_actual_replay']['stop']['index'],target['b'])
        self.assertEqual(out['earlier_W_results'][target['occurrence_id']]['status'],'ABSENT_EXHAUSTIVE')

    def test_frozen_cell_snapshot_checks_core_stage_and_geometry(self):
        S,H,calls,cs=fixture();ks=[0,0];ranks={0:0,1:1}
        rows=X.occurrences(S,H,calls,cs,ks,ranks);captures={}
        X.observe_order(S,H,calls,[0,1],rows,captures=captures)
        for row in rows:row['geometry_cell']=X.cell_key(row)
        model=dict(id='snapshot-test',table_NESW={t:[S.types[t][d] for d in 'NESW'] for t in S.types},
            rank=S.rank,seed=[[p[0],p[1],t] for p,t in S.seed.items()],m=S.m,h=S.h,ell2=S.ell2,
            zone=dict(kind='box',box=[-2,4,-2,3]))
        frozen=snapshot(dict(model=model,constructor='STANDARD',stages={str(n):v for n,v in captures.items()},
            natives={str(n):P for n,P in enumerate(H)},calls={str(n):v for n,v in calls.items()},
            ranks=ranks,k_original=ks,occurrences=rows))
        self.assertEqual(set(X.check_cell_fixture(frozen)),{r['geometry_cell'] for r in rows})
        frozen['occurrences'][0]['P_step']['reached']+=1
        with self.assertRaisesRegex(ValueError,'STAGE_MISMATCH'):X.check_cell_fixture(frozen)

    def test_monotone_blocked_target_prunes_search(self):
        S,H,calls,cs=fixture()
        target=next(r for r in X.occurrences(S,H,calls,cs,[0,0],{0:0,1:1}) if r['W']==0 and r['P']==1)
        target['fate']='I_P_ALREADY_BLOCKED'
        calls[0]=copy.deepcopy(calls[1])
        out=X.tie_search(S,H,calls,[0,1],[target],seconds=2)
        self.assertEqual(out['status'],'COMPLETE')
        self.assertGreater(out['monotone_blocked_target_prunes'],0)
        self.assertEqual(out['results'][target['occurrence_id']]['status'],'ABSENT_EXHAUSTIVE')

    def test_saved_I3_frozen_vector_identity_and_no_edge(self):
        raw=Z.normalize(json.loads((ROOT/'sim/fixtures/hosts/win-seed-zW-I3.json').read_text()))
        row={'uid':'I3','cohort':'test'}
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'vector.json.gz'
            Z.measure(raw,path,row,{},Path(directory)/'dag.json.gz')
            import gzip
            vector=json.loads(gzip.decompress(path.read_bytes()))
        before=copy.deepcopy(vector)
        out=X.measure(vector,row,seconds=1)
        self.assertEqual(out['occurrence_count'],0)
        self.assertTrue(out['K_ORDER']['blocks_H'])
        self.assertEqual(out['K_ORDER']['stop_count'],0)
        self.assertTrue(all(r['status']=='MATCH' for r in out['native_prefix_audit']))
        self.assertEqual(vector,before)
        bad=copy.deepcopy(row);bad['source_vector_digest']='0'*64
        with self.assertRaisesRegex(ValueError,'VECTOR_DIGEST'):X.measure(vector,bad)

    def test_all_14_population_geometry_cells_have_executable_snapshots(self):
        import gzip
        path=ROOT/'sim/fixtures/hosts/k-edge-fates-zx-cells.json.gz'
        payload=path.read_bytes()
        self.assertEqual(hashlib.sha256(payload).hexdigest(),'fab251f205d1a9ec645266791afb6ebaab522af0cd87b18de9c891d197d754d8')
        previous=Z.trusted_integer_json()
        try:raw=json.loads(gzip.decompress(payload))
        finally:
            import sys
            if previous is not None:sys.set_int_max_str_digits(previous)
        self.assertEqual(len(raw['geometry_cells']),14)
        found=[]
        for frozen in raw['fixtures']:
            self.assertEqual(frozen['provenance']['job'],'7418')
            found.extend(X.check_cell_fixture(frozen))
        self.assertEqual(set(found),set(raw['geometry_cells']))
        self.assertEqual(len(found),14)

    def test_shared_ell_divergence_preserves_separate_indices(self):
        S,H,calls,cs=fixture()
        g=X.geometry(S,H,[0,0],{0:0,1:1},0,1,1,2,(1,0))
        self.assertFalse(g['shared_visible_ell_edge'])
        self.assertEqual(g['aligned_ell_divergence']['status'],'NOT_SHARED')
        self.assertEqual(g['divergence_W'],1)
        # Same edge at different offsets; full types/positions compared.
        A=H[0];B=[((-5,0),'A')]+A
        with patch.object(Z.I.engine,'ell_glue',side_effect=[{'index':0,'sign':1},{'index':1,'sign':1}]):
            g=X.geometry(S,[A,B],[0,1],{0:0,1:1},0,1,0,0,(0,0))
        self.assertTrue(g['shared_visible_ell_edge'])
        self.assertEqual(g['aligned_ell_divergence']['status'],'IDENTICAL_SUFFIX')
