# 5AA2 DEFECT-ENCODED: DB61 Conflict / type identity; MW17 L316-318,441-444.
"""Distinct-row frame constants and canonical physical choices; retain source aliases."""
import copy
import unittest
from unittest.mock import patch
from _support import ROOT
from sim.core import canonicalized, legal_attachments, positive_successors
from sim.core.adapters import full_table_to_mw17
from sim.reference import enumerate_assemblies, validate_closure
from sim.mw17 import fixtures, harness, observe, _slab_builder
from sim.mw17.closure import enumerate_productions


def aliased_description():
    return {'name':'alias-contract',
            'types':{'S':[None,'g',None,None], 'A':[None,None,None,'g'], 'B':[None,None,None,'g']},
            'seed':{'0,0':'S'}, 'rank':{'S':2,'A':1,'B':0},
            'm':2,'h':20,'ell2':35,'zone':{'kind':'flippedL','m':2,'N':'plan'}}


class AliasIdentity(unittest.TestCase):
    def test_every_frame_entry_uses_distinct_rows_with_or_without_plan(self):
        for flag in (None,False,True):
            with self.subTest(plan=flag):
                d=aliased_description()
                if flag is not None:
                    d['plan']=flag
                saved=copy.deepcopy(d)
                self.assertEqual(harness.final_type_count(d),2)
                constants=harness.plan_constants(d)
                self.assertEqual((constants['K'],constants['N'],constants['required_N_min'],
                                  constants['required_ell_x']),(2,60,60,17.5))
                self.assertTrue(constants['holds'])  # Numeric constants only.
                self.assertFalse(constants['full_row_identity']['injective'])
                self.assertEqual(constants['full_row_identity']['named_types'],3)
                harness.apply_plan(d)
                self.assertEqual((d['h'],d['ell2'],harness.resolve(d)['zone']['N']),(20,35,60))
                self.assertEqual((d['types'],d['rank'],d['seed']),
                                 (saved['types'],saved['rank'],saved['seed']))
                if flag:
                    # Strict plan input still requires an explicitly injective table.
                    with self.assertRaises(ValueError):harness.from_json(d)
                    with self.assertRaises(ValueError):observe.frame_checks(d)
                    with self.assertRaises(ValueError):enumerate_productions(d,internal_computation=True)
                else:
                    S=harness.from_json(d)
                    self.assertEqual(list(S.types),['S','A'])
                    self.assertEqual(S.rank,{'S':2,'A':0})
                    self.assertEqual(set(S.source_types),{'S','A','B'})
                    self.assertEqual(S.code([((1,0),'B')]),S.code([((1,0),'A')]))
                    frame=observe.frame_checks(d)
                    self.assertEqual((frame['K_final'],frame['named_types'],frame['N']),(2,3,60))
                    self.assertTrue(all(frame['checks'][k] for k in ('h_ok','ell2_ok','zone_ok')))
                    self.assertFalse(frame['checks']['full_rows_injective'])
                    self.assertFalse(frame['holds'])
                    closed=enumerate_productions(d,internal_computation=True)
                    self.assertEqual(closed['reason'],'FRAME_VALIDATION_FAILURE')
                    self.assertEqual(closed['frame']['K'],2)
                    self.assertFalse(closed['frame']['holds'])

    def test_full_table_default_frame_counts_after_declared_blank_conversion(self):
        case={'id':'zero-null-alias','m':2,'N':60,'K':99,
              'table_NESW':{'S':[0,'g',0,0],'A':[0,0,0,'g'],'B':[None,None,None,'g']},
              'seed':[[0,0,'S']], 'rank':{'S':2,'A':1,'B':0}}
        d=full_table_to_mw17(case)
        self.assertEqual((harness.final_type_count(d),d['ell2']),(2,35))
        self.assertEqual(d['types']['A'],d['types']['B'])
        self.assertEqual(d['rank'],case['rank'])
        self.assertTrue(harness.plan_constants(d)['holds'])
        self.assertFalse(observe.frame_checks(d)['holds'])

    def test_slab_fixture_adapter_does_not_count_symbolic_aliases(self):
        rows={'S':dict(zip('NESW',['0','g','0','0'])),
              'A':dict(zip('NESW',['0','0','0','g'])),
              'B':dict(zip('NESW',['0','0','0','g']))}
        with patch.object(_slab_builder,'build',return_value=(rows,{(0,0):'S'})):
            d=fixtures.strict_slab_description()
        self.assertEqual((len(d['types']),harness.final_type_count(d),d['ell2'],d['zone']['N']),
                         (3,2,35,60))

    def test_one_legacy_system_has_symbolic_paths_but_canonical_physical_closure(self):
        d=aliased_description();S=harness.from_json(d);physical=S.physical_system
        self.assertEqual(physical.identity_mode,'physical')
        self.assertEqual(list(positive_successors(physical,((0,0),'S'))),
                         [((1,0),'A')])
        self.assertEqual(list(S.successors(((0,0),'S'))),[((1,0),'A')])
        choices=[(row['position'],row['type']) for row in legal_attachments(physical,physical.seed)]
        self.assertEqual(choices,[((1,0),'A')])
        self.assertEqual(enumerate_assemblies(physical,states_cap=4,seconds=.2)['summary']['states'],2)
        canonical=canonicalized(physical)
        self.assertEqual(dict(canonical.aliases),{'S':'S','A':'A','B':'A'})
        self.assertEqual(list(canonical.types),['S','A'])
        self.assertEqual(dict(canonical.seed),dict(physical.seed))
        raw=enumerate_assemblies(canonical,states_cap=4,edges_cap=4,tiles_cap=3,seconds=.2)
        summary=raw['summary']
        self.assertEqual((summary['closure_status'],summary['states'],summary['edges'],summary['terminal_states']),
                         ('COMPLETE',2,1,1))
        self.assertEqual(validate_closure(canonical,raw,seconds=.2)['status'],'MATCH')
        self.assertEqual(S.rank,{'S':2,'A':0})
        self.assertEqual(set(S.source_types),{'S','A','B'})
        self.assertEqual(S.code([((1,0),'B')]),S.code([((1,0),'A')]))
        self.assertEqual(list(physical.types),['S','A'])


if __name__=='__main__':unittest.main()
