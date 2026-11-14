"""R3: one stop-aware physical replay, with tiny negative and pinned controls."""
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.core import PhysicalSystem, replay_literal, ReplayValidationError
from sim.mw17 import engine, observe, fixtures


class CoreReplay(unittest.TestCase):
    def system(self):
        return engine.System('R3-control',
            {'S':(None,'a',None,None),'A':('b',None,None,'a'),
             'B':(None,None,'b',None),'Wrong':('inert',None,None,'a')},
            {(0,0):'S'},h=1,ell2=1,box=(0,1,0,0))

    def test_agree_then_grow_has_full_transition_evidence(self):
        S=self.system();alpha={(0,0):'S',(1,0):'A'}
        result=replay_literal(S.physical_system,[((1,0),'A'),((1,1),'B')],initial=alpha)
        self.assertIsNone(result['stop']);self.assertEqual([e['action'] for e in result['events']],['AGREE','GROW'])
        evidence=result['events'][1]['validation']
        self.assertEqual(evidence['status'],'MATCH');self.assertEqual(evidence['strength'],1)
        self.assertTrue(evidence['predecessor']['stable']);self.assertEqual(len(evidence['contributions']),4)
        self.assertIn('NOT_CHECKED',evidence['predecessor']['producibility_from_seed'])
        self.assertEqual(alpha,{(0,0):'S',(1,0):'A'})
        self.assertEqual(engine.replay(S,alpha,[((1,0),'A'),((1,1),'B')]),
                         (result['retained_word'],result['assembly']))

    def test_wrong_owner_precedes_later_invalid_request(self):
        S=self.system();alpha={(0,0):'S',(1,0):'Wrong'}
        result=replay_literal(S.physical_system,[((1,0),'A'),((90,90),'not-inventory')],initial=alpha)
        self.assertEqual(result['stop']['action'],'WRONG_OWNER');self.assertEqual(result['stop']['index'],0)
        self.assertEqual(result['retained_word'],[]);self.assertEqual(result['assembly'],alpha)
        self.assertEqual(engine.replay(S,alpha,[((1,0),'A')]),([],alpha))

    def test_remote_no_bond_birth_is_not_installed(self):
        S=self.system();result=replay_literal(S.physical_system,[((9,9),'A')])
        self.assertEqual(result['stop']['action'],'NO_LEGAL_ATTACHMENT')
        self.assertEqual(result['stop']['reason'],'INVALID_BIRTH');self.assertEqual(result['assembly'],dict(S.seed))
        with self.assertRaises(ReplayValidationError):engine.replay(S,dict(S.seed),[((9,9),'A')])

    def test_unknown_inventory_birth_is_not_installed(self):
        S=self.system();result=replay_literal(S.physical_system,[((1,0),'not-inventory')])
        self.assertEqual(result['stop']['action'],'NO_LEGAL_ATTACHMENT');self.assertEqual(result['retained_word'],[])
        self.assertEqual(result['assembly'],dict(S.seed))
        with self.assertRaises(ReplayValidationError):engine.replay(S,dict(S.seed),[((1,0),'not-inventory')])

    def test_occupied_out_of_inventory_request_is_invalid_not_owner_stop(self):
        S=self.system()
        result=replay_literal(S.physical_system,[((0,0),'not-inventory')])
        self.assertEqual(result['stop']['action'],'NO_LEGAL_ATTACHMENT')
        self.assertEqual(result['retained_word'],[]);self.assertEqual(result['assembly'],dict(S.seed))
        with self.assertRaises(ReplayValidationError):engine.replay(S,dict(S.seed),[((0,0),'not-inventory')])

    def test_invalid_initial_even_with_empty_word(self):
        S=self.system()
        for alpha in [{}, {(0,0):'S',(20,20):'A'}, {(0,0):'S',(1,0):'not-inventory'}]:
            result=replay_literal(S.physical_system,[],initial=alpha)
            self.assertEqual(result['stop']['action'],'NO_LEGAL_ATTACHMENT')
            self.assertEqual(result['stop']['reason'],'INVALID_INITIAL_ASSEMBLY')
            self.assertEqual(result['retained_word'],[])
            with self.assertRaises(ReplayValidationError):engine.replay(S,alpha,[])
        valid=replay_literal(S.physical_system,[],initial=dict(S.seed))
        self.assertIsNone(valid['stop']);self.assertEqual(valid['initial_producibility'],'NOT_CHECKED')

    def test_accepted_prefix_retained_when_later_birth_fails(self):
        S=self.system();word=[((1,0),'A'),((9,9),'B')]
        result=replay_literal(S.physical_system,word)
        self.assertEqual(result['retained_word'],word[:1]);self.assertEqual(result['stop']['index'],1)
        self.assertEqual([e['action'] for e in result['events']],['GROW','NO_LEGAL_ATTACHMENT'])
        with self.assertRaises(ReplayValidationError) as caught:engine.replay(S,dict(S.seed),word)
        self.assertEqual(caught.exception.replay_result['retained_word'],word[:1])

    def test_physical_alias_agreement_in_core_and_maintained_adapter(self):
        rows={'S':[None,'g',None,None],'A':[None,None,None,'g'],'Alias':[None,None,None,'g']}
        physical=PhysicalSystem(2,{'g':1},rows,{(0,0):'S'})
        result=replay_literal(physical,[((1,0),'A'),((1,0),'Alias')])
        self.assertEqual([e['action'] for e in result['events']],['GROW','AGREE'])
        legacy=engine.System('aliases',rows,{(0,0):'S'},2,1,box=(0,2,0,2))
        result=replay_literal(legacy.physical_system,[((1,0),'A'),((1,0),'Alias')])
        self.assertIsNone(result['stop'])  # full NESW identity in maintained adapter too
        self.assertEqual([e['action'] for e in result['events']], ['GROW','AGREE'])

    def test_observer_delegates_and_preserves_h_outside_event_order(self):
        S=self.system();alpha={(0,0):'S',(1,0):'A'};word=[((1,0),'A'),((1,1),'B')]
        with patch.object(observe,'replay_literal',wraps=replay_literal) as delegated:
            row,beta,born,F=observe._scan(S,alpha,word,word,{},'stage_F')
        self.assertEqual(delegated.call_count,1);self.assertEqual(F,word)
        self.assertEqual([e['action'] for e in row['trace']],['AGREE','GROW'])
        self.assertEqual(row['first_h']['index'],1);self.assertEqual(row['first_outside']['index'],1)
        self.assertEqual(row['trace'][1]['positive_parents'],[[[1,0],'A']])
        self.assertEqual(row['trace'][1]['transition_validation']['status'],'MATCH')
        self.assertEqual(row['input_assembly_producibility'],'CALLER_SCOPE')

    def test_observer_invalid_birth_fails_closed(self):
        S=self.system()
        with self.assertRaises(ReplayValidationError):observe._scan(S,dict(S.seed),[((9,9),'A')],[],{},'other_aux')

    def test_202_694_placement_witness_physical_scope(self):
        S=fixtures.system('w2-201')
        data=fixtures.read('w2-201/deletion-result-202.json')['literal_SCFPE3']
        word=fixtures.word(data['word']);result=replay_literal(S.physical_system,word)
        self.assertIsNone(result['stop']);self.assertEqual(len(result['retained_word']),694)
        self.assertEqual(result['retained_word'][-1],((690,4),'UpV'))
        self.assertEqual(sum(e['action']=='GROW' for e in result['events']),694)
        self.assertTrue(all(S.inbox(p) for p,t in word[:-1]));self.assertFalse(S.inbox(word[-1][0]))
        # This is a literal escape, not a claim of a confined full history.

    def test_302_bridge_wrong_owner_without_birth(self):
        S=fixtures.system('w2-201');data=fixtures.read('w2-201/model.json')
        Q=fixtures.word(data['Q']);P=fixtures.word(data['P'])
        e,c,u,r,q=303,303,148,148,452;v=(150,-1)
        U=[((x-v[0],y-v[1]),t) for (x,y),t in P[e+1:]]
        bridge=U[r::-1]+Q[u:c+1]+P[e+1:q+1]
        shifted=[((x+v[0],y+v[1]),t) for (x,y),t in bridge]
        alpha=dict(S.seed)
        for p,t in Q+P[:q+1]:
            self.assertEqual(alpha.get(p,t),t);alpha[p]=t
        result=replay_literal(S.physical_system,shifted,initial=alpha)
        self.assertEqual(result['stop']['action'],'WRONG_OWNER')
        self.assertEqual(result['stop']['position'],(298,1))
        self.assertEqual(result['stop']['requested_type'],'C');self.assertEqual(result['stop']['owner_type'],'DownLeft')
        self.assertEqual(sum(e['action']=='GROW' for e in result['events']),0)
        F,beta=engine.replay(S,alpha,shifted)
        self.assertEqual((F,beta),(result['retained_word'],alpha))
        # Canonical local bridge scope only: no complete H or INV is inferred.

if __name__=='__main__':unittest.main()
