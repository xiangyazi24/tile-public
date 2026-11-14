import unittest
import hashlib
import json
from _support import ROOT
from sim.mw17 import win_seed_zv as W


def fixture():
    model = W.C.compile_host('nonREADY-progress', {
        'P0': [((0,0),'A'),((1,0),'B'),((2,0),'N')],
        'P1': [((0,0),'A'),((0,1),'X')],
        'E0': [((0,0),'A'),((0,-1),'C'),((1,-1),'D'),((2,-1),'E'),((2,0),'F')],
        'E1': [((0,0),'A'),((1,0),'B'),((2,0),'Y'),((2,1),'Z'),((1,1),'V'),((0,1),'Q')]},
        {'P0':0,'P1':0,'E0':0,'E1':0}, [((-1,0),'Seed')], [],
        {'m':1,'h':3,'ell2':1,'zone':{'kind':'box','box':[-2,4,-2,3]}}, {}, designate=False)
    S = W.shift4_zs.system(model)
    words = [W.hosts._word(model['paths'][n]) for n in ['P0','P1']]
    calls = {i:{'leaf':'P4','E':W.hosts._word(model['paths']['E'+str(i)])} for i in range(2)}
    own = {i:W.C.first_conflict(S,calls[i]['E'],words[i]) for i in range(2)}
    return S,words,calls,own


class FullOwnWordDAG(unittest.TestCase):
    def test_pinned_I3_full_and_cut_modes(self):
        blob = (ROOT/'sim/fixtures/hosts/win-seed-zW-I3.json').read_bytes()
        self.assertEqual(hashlib.sha256(blob).hexdigest(), 'd9c0036ec92aedbf106bae3d30ef9c433346912ceec958574ca1ba3b735117ab')
        raw = json.loads(blob)
        for cut, edges, every in [(False,5,False),(True,6,True)]:
            S,words,calls,own,binding=W.unpack(raw,cut_at_own_conflict=cut)
            r=W.traverse(S,words,calls,own,seconds=1)
            self.assertEqual((r['status'],r['state_count'],r['edge_count']),('COMPLETE_EXACT_OWN_WORD_DAG',4,edges))
            self.assertEqual(r['every_maximal_branch_wins'],every)
            self.assertTrue(r['WIN_seed'])
            self.assertEqual(binding['replay_mode'],'CUT_AT_c' if cut else 'FULL')
            for i,c in calls.items():
                original=binding['full_original_calls'][i]
                self.assertEqual(c['E'],original['E'][:own[i]+1] if cut else original['E'])
                self.assertEqual({k:v for k,v in c.items() if k!='E'},{k:v for k,v in original.items() if k!='E'})
        self.assertEqual(json.loads(blob),raw)

    def test_nonREADY_partial_growth_is_retained_and_Phi_decreases(self):
        S,words,calls,own=fixture();r=W.traverse(S,words,calls,own,seconds=1)
        self.assertEqual(r['status'],'COMPLETE_EXACT_OWN_WORD_DAG')
        partial=[e for e in r['edges'] if not e['READY']['ready']]
        self.assertEqual(len(partial),1)
        self.assertEqual(partial[0]['Phi_before'][0],partial[0]['Phi_after'][0])
        self.assertLess(partial[0]['Phi_after'][1],partial[0]['Phi_before'][1])
        self.assertTrue(r['WIN_seed']);self.assertFalse(r['every_maximal_branch_wins'])
        self.assertEqual(r['dead_states'][0]['latest_birth_heuristic_choices'],[1])
        self.assertEqual(r['dead_states'][0]['heuristic_choice_fresh_births'],{'1':0})
        self.assertTrue(all(e['replay_at_child_fresh_births']==0 for e in r['edges']))

    def test_state_identity_collapses_aliases_and_different_birth_routes(self):
        S,words,calls,own=fixture()
        calls[0]['E']=calls[1]['E'];own[0]=W.C.first_conflict(S,calls[0]['E'],words[0])
        r=W.traverse(S,words,calls,own,seconds=1)
        self.assertEqual(r['state_count'],2);self.assertEqual(r['edge_count'],2)
        self.assertEqual(r['edges'][0]['to'],r['edges'][1]['to'])
        alias=dict(S.types['A']);S.types['AliasA']=alias
        self.assertEqual(W.state_key(S,{(0,0):'A'}),W.state_key(S,{(0,0):'AliasA'}))

    def test_cap_does_not_turn_unexplored_seed_into_a_loss(self):
        S,words,calls,own=fixture();r=W.traverse(S,words,calls,own,states_cap=1,seconds=1)
        self.assertEqual(r['status'],'UNKNOWN_CAP');self.assertEqual(r['WIN_seed'],'UNKNOWN')
        self.assertEqual(r['dead_states'],[])


if __name__=='__main__':unittest.main()
