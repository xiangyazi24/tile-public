# 5AA2 DEFECT-ENCODED: DB61 Conflict / type identity; MW17 L316-318,441-444.
"""Small frozen conversion checks; no historical population or raw-call search."""
import copy
import hashlib
import json
import unittest
from _support import ROOT
from sim.core.physical import from_description
from sim.mw17 import harness
from sim.mw17.frozen_adapter import convert_frozen, load_frozen, compare_observations

FIXTURES = ROOT / 'sim' / 'fixtures' / 'n2-repair'


def tiny():
    return {'case': 'tiny', 'frame': {'h': 20, 'ell_x2': 3, 'm': 2,
            'xmin': -8, 'xmax': 45, 'ymin': -12, 'ymax': None},
            'tiles': {'seed': {'E': 'g'}, 'end': {'W': 'g'}},
            'seed': [{'pos': [0, 0], 'tile': 'seed'}],
            'type_order': ['seed', 'end'], 'natives': None}


class FrozenAdapterTests(unittest.TestCase):
    def test_omitted_and_null_blank_are_not_positive(self):
        d = tiny()
        d['tiles']['seed']['N'] = None
        c = convert_frozen(d)
        self.assertEqual(c.legacy['types']['seed'], [None, 'g', None, None])
        physical = from_description(c.physical)
        self.assertEqual(physical.bond_strength('seed', 'end', 1), 1)
        self.assertEqual(physical.bond_strength('seed', 'end', 0), 0)
        d['tiles']['seed']['N'] = 0
        with self.assertRaisesRegex(ValueError, 'blank'):
            convert_frozen(d)

    def test_full_seed_stability_uses_bonds(self):
        d = tiny()
        d['seed'].append({'pos': [1, 0], 'tile': 'end'})
        c = convert_frozen(d)
        self.assertTrue(c.frame['seed_stable'])
        self.assertEqual(len(c.physical['seed']), 2)
        d['seed'][1]['pos'] = [0, 1]
        c = convert_frozen(d)
        self.assertFalse(c.frame['seed_stable'])
        self.assertIn('FULL_SEED_UNSTABLE', c.frame['reasons'])
        with self.assertRaisesRegex(ValueError, 'stable'):
            from_description(c.physical)

    def test_unbounded_zone_and_source_constants(self):
        c = convert_frozen(tiny())
        S = c.engine_system()
        self.assertEqual((S.h, S.ell2, S.m), (20, 3, 2))
        self.assertTrue(S.inbox((45, 10**12)))
        self.assertFalse(S.inbox((46, 0)))
        self.assertFalse(S.inbox((0, -13)))
        self.assertEqual(c.frame['status'], 'NOT-CONVERTIBLE')
        self.assertIn('SOURCE_ELL2_DIFFERS_FROM_FINAL_K_FRAME', c.frame['reasons'])
        with self.assertRaisesRegex(ValueError, 'unknown zone'):
            harness.from_json(c.legacy)

    def test_aliases_and_source_order_survive(self):
        d = tiny()
        d['tiles']['alias'] = {'W': 'g'}
        d['type_order'] = ['end', 'alias', 'seed']
        before = copy.deepcopy(d)
        c = convert_frozen(d)
        self.assertEqual(d, before)
        self.assertEqual(list(c.legacy['types']), d['type_order'])
        self.assertEqual(c.legacy['rank'], {'end': 0, 'alias': 1, 'seed': 2})
        self.assertEqual(c.provenance['aliases']['alias'], 'end')
        self.assertEqual(len(c.physical['types']), 2)
        self.assertEqual(len(c.engine_system().types), 2)

    def test_malformed_inventory_seed_and_receipt_rejected(self):
        with self.assertRaisesRegex(ValueError, 'MISSING_FULL_SYSTEM'):
            convert_frozen({'selected': {}})
        d = tiny()
        d['type_order'].append('seed')
        with self.assertRaisesRegex(ValueError, 'exactly once'):
            convert_frozen(d)
        d = tiny()
        d['seed'].append(d['seed'][0])
        with self.assertRaisesRegex(ValueError, 'duplicate seed'):
            convert_frozen(d)

    def test_selected_source_hashes_and_persisted_conversion(self):
        manifest = json.loads((FIXTURES / 'provenance.json').read_text())
        for row in manifest['sources']:
            self.assertEqual(hashlib.sha256((FIXTURES / row['file']).read_bytes()).hexdigest(), row['sha256'])
        c = load_frozen(FIXTURES / 'near-miss-d3.json')
        saved = json.loads((FIXTURES / 'near-miss-d3-converted.json').read_text())
        self.assertEqual(c.physical, saved['physical'])
        self.assertEqual(c.legacy, saved['legacy'])

    def test_boundary_native_census_has_no_invented_observations(self):
        c = load_frozen(FIXTURES / 'near-miss-d3.json')
        r = compare_observations(c)
        self.assertEqual((r['prefixes'], r['native_count']), (1656, 10))
        self.assertEqual(r['natives'], 'UNSUPPLIED')
        self.assertEqual(r['recorded_order_replay'], 'UNSUPPLIED')

    def test_actual_diverse_natives_order_and_stored_word_replay(self):
        c = load_frozen(FIXTURES / 'diverse-0000.json',
                        receipt_path=FIXTURES / 'diverse-0000-receipt.json')
        r = compare_observations(c)
        self.assertEqual((r['prefixes'], r['native_count']), (409, 4))
        self.assertEqual([r[k] for k in ('natives', 'order', 'recorded_order_replay')], ['MATCH'] * 3)
        self.assertEqual(r['survivors'], [])
        self.assertEqual(r['raw_call_selection'], 'NOT_RUN')

    def test_mismatched_observations_and_cap_never_pass(self):
        c = load_frozen(FIXTURES / 'diverse-0000.json',
                        receipt_path=FIXTURES / 'diverse-0000-receipt.json')
        receipt = c.source_observations['receipt']
        receipt['selected']['formal_order'].reverse()
        receipt['replay']['steps'][1]['stop'][2] = 'wrong-owner'
        r = compare_observations(c)
        self.assertEqual(r['order'], 'MISMATCH')
        self.assertEqual(r['recorded_order_replay'], 'MISMATCH')
        with self.assertRaisesRegex(RuntimeError, 'cap exceeded'):
            compare_observations(c, census_cap=1)
