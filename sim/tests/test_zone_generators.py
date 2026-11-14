"""Small constructor tests: no population simulation or global admission runs."""
import copy
import itertools
import json
import tempfile
import unittest
from pathlib import Path
from _support import ROOT
from sim.core import validate_word
from sim.mw17 import harness
from sim.mw17.zone_admission import FlippedLZone, check_lemma58_pair
from sim.mw17.zone_generators import (
    candidate_stream, independent_path_family, load_certified_bases, physical_fingerprint,
)


class ZoneGeneratorTests(unittest.TestCase):
    def test_independent_m_root_matrix_has_legal_geometric_reference_words(self):
        deltas = set()
        for m, roots in itertools.product((8, 16, 24), (1, 2)):
            d = independent_path_family(m=m, roots=roots)
            S = harness.from_json(d)
            self.assertTrue(harness.valid_seed(d))
            word = [(tuple(p), t) for p, t in d['generator']['reference_word']]
            self.assertEqual(validate_word(S.physical_system, ((0, 0), 'p0'), word)['status'], 'MATCH')
            self.assertTrue(all(FlippedLZone(m, 16)(p) for p, t in word))
            self.assertEqual(word[-1][0][1], 10*m)
            self.assertEqual(len(S.seed), roots)
            deltas.add(tuple(d['generator']['intended_delta']))
            i, j = d['generator']['repeat_edges']
            self.assertEqual(d['types'][f'p{i}'][1], d['types'][f'p{j}'][1])
            self.assertNotEqual(d['generator']['intended_delta'][1], 0)
            check = check_lemma58_pair(S.physical_system, word, i-1, j-1,
                FlippedLZone(m, 16), ell2=3, relaxed_l=True, seed_parent=((0, 0), 'p0'))
            self.assertEqual(check['status'], 'YES', check)
        self.assertGreater(len(deltas), 1)

    def test_physical_fingerprint_ignores_names_rank_and_frame(self):
        d = independent_path_family()
        renamed = copy.deepcopy(d)
        names = {t: f'renamed-{i}' for i, t in enumerate(reversed(d['types']))}
        labels = {g: f'label-{i}' for i, g in enumerate(sorted({g for r in d['types'].values() for g in r if g}))}
        renamed['types'] = {names[t]: [labels.get(g) for g in row] for t, row in reversed(list(d['types'].items()))}
        renamed['seed'] = {p: names[t] for p, t in d['seed'].items()}
        renamed['rank'] = {t: i for i, t in enumerate(renamed['types'])}
        renamed['h'] = 999
        self.assertEqual(physical_fingerprint(d), physical_fingerprint(renamed))
        changed = copy.deepcopy(d)
        changed['types']['p1'][1] = None
        self.assertNotEqual(physical_fingerprint(d), physical_fingerprint(changed))

    def test_loader_selects_actual_admission_and_preserves_all_bases(self):
        d = independent_path_family()
        with tempfile.TemporaryDirectory() as directory:
            for i, status in enumerate(('YES', 'NO', 'YES', 'UNKNOWN')):
                row = {'description': d, 'index': i, 'admission': {'status': status,
                       'certificate': {'records': [{'type': 'p1', 'position': [1, 0]}]}}}
                Path(directory, f'zone-population.row-{i:03d}.json').write_text(json.dumps(row))
            bases = load_certified_bases(directory)
        self.assertEqual([b['provenance']['source_index'] for b in bases], [0, 2])
        self.assertNotIn('certificate', bases[0]['provenance']['source_admission'])
        self.assertEqual(bases[0]['_reachable_positions']['p1'], [1, 0])

    def test_deterministic_finite_stream_with_physical_dedup(self):
        d = independent_path_family()
        bases = [{'description': d, 'provenance': {'source_index': i}} for i in range(2)]
        def rows():
            return list(candidate_stream(bases, seed=42, mutation_rounds=1, random_count=0))
        a, b = rows(), rows()
        self.assertEqual(a, b)
        self.assertEqual(sum(r['family'] == 'certified-base' for r in a), 1)
        self.assertEqual(len({r['physical_sha256'] for r in a}), len(a))
        self.assertTrue(any(r['family'] == 'certified-base-mutation' for r in a))


if __name__ == '__main__':
    unittest.main()
