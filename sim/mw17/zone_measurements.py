"""Replay historical N2 words physically and measure flipped-L admission.

Reports supply candidate words only. All used words are checked with sim.core;
no historical checker or engine is loaded. Witness-only runs use a one-state closure cap.
"""
import argparse
import hashlib
import json
from pathlib import Path

from ..core import validate_trace
from ..core.physical import from_description, semantic_hash
from .frozen_adapter import load_frozen
from .zone_admission import FlippedLZone, check_zone_admission, check_lemma58_pair


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def admitted_rows(root):
    """Select admissions from their original typed rows, including calibration."""
    return [r for r in map(json.loads, (Path(root) / 'attempts.jsonl').read_text().splitlines())
            if r.get('admitted') is True]


def word(nodes):
    return [(tuple(row[:2]), row[2]) for row in nodes]


def first_exit(system, trace, zone, *, path_name):
    """Validate the entire candidate word before publishing an escape prefix."""
    validate_trace(system, trace)
    for index, (position, tile) in enumerate(trace):
        if not zone(position):
            prefix = trace[:index + 1]
            validate_trace(system, prefix)
            return {'path_name': path_name, 'index_zero_based_birth': index,
                    'placement': [list(position), tile], 'legal_trace': prefix,
                    'trace_validation': 'MATCH'}
    return None


def measure(source, report, *, row=None, closure_caps=None):
    source, report = Path(source), Path(report)
    supplied = json.loads(source.read_text())
    if 'physical' in supplied:
        physical, legacy = supplied['physical'], supplied['legacy']
        conversion_provenance = supplied['provenance']
    else:
        converted = load_frozen(source)
        physical, legacy = converted.physical, converted.legacy
        conversion_provenance = converted.provenance
    system = from_description(physical)
    data = json.loads(report.read_text())
    row = row or data['row']
    # Only these two candidate words are required; no native census is inferred.
    paths = {name: word(data['paths'][name]) for name in dict.fromkeys([row['O'], row['H']])}
    for trace in paths.values():
        validate_trace(system, trace)
    m = legacy['m']
    target = paths[row['H']][-1][0]
    endpoint_N = max(1, target[0] // m)
    N = 10 * len(system.types)
    zone = FlippedLZone(m, N)
    endpoint_zone = FlippedLZone(m, endpoint_N)
    witness_name = next((name for name, trace in paths.items()
                         if any(p[1] < -m for p, _ in trace)), None)
    witness_trace = paths[witness_name] if witness_name else paths[row['O']]
    exit_record = first_exit(system, witness_trace, zone, path_name=witness_name or row['O'])
    south = next(((i, p, t) for i, (p, t) in enumerate(witness_trace) if p[1] < -m), None)
    universal = None
    if south is not None:
        i, p, t = south
        validate_trace(system, witness_trace[:i + 1])
        universal = {'status': 'NO', 'N_scope': 'every positive integer N',
                     'reason': 'y < -m is outside every rectangle for every N',
                     'claim_kind': 'legal outside tile, not a first-exit claim',
                     'path_name': witness_name, 'index_zero_based_birth': i,
                     'placement': [list(p), t], 'legal_trace': witness_trace[:i + 1],
                     'trace_validation': 'MATCH'}
    # Witness mode still obtains the verdict from the maintained admission API.
    caps = closure_caps or {'states_cap': 1, 'edges_cap': 1, 'seconds': 1}
    checked = check_zone_admission(system, zone, witness_trace=witness_trace, h=legacy['h'], **caps)
    closure = checked['closure']['summary']
    admission, hypotheses = checked['status'], checked['hypotheses']
    pairs = {}
    seed_node = next(iter(system.seed.items()))
    K = len(system.types)
    printed_ell2 = 2 * K * (3 * m + 1) + 2 * m + 3
    for role in ('O', 'H'):
        name = row[role]
        pair = row.get('pair_' + role)
        if pair is None:
            continue
        # The maintained native representation excludes its full-seed parent.
        path = paths[name]
        i, j = pair
        pairs[role] = {'path_name': name, 'source_pair_birth_indices': pair,
                       'checker_pair_birth_indices': [i, j],
                       'source_relaxed_l': check_lemma58_pair(system, path, i, j, zone,
                                                            ell2=legacy['ell2'], relaxed_l=True, seed_parent=seed_node),
                       'printed_l': check_lemma58_pair(system, path, i, j, zone,
                                                      ell2=printed_ell2, seed_parent=seed_node)}
    endpoints = {name: nodes[-1][:2] for name, nodes in data['paths'].items()}
    xs = [p[0] for p in endpoints.values()]
    return {'id': row['tag'], 'source': str(source), 'source_sha256': digest(source),
            'report': str(report), 'report_sha256': digest(report),
            'semantic_sha256': semantic_hash(system), 'conversion_provenance': conversion_provenance,
            'canonical_physical_aliases': conversion_provenance['aliases'],
            'historical_admitted': row.get('admitted'), 'historical_calibration': row.get('calibration', False),
            'status': admission, 'first_exit': exit_record, 'all_N_escape': universal,
            'reference_closure': closure, 'admission_hypotheses': hypotheses,
            'zone': zone.metadata(),
            'N_choice': {'rule': 'paper N=10K, K canonical physical types', 'target_path': row['H'],
                         'target_endpoint': target, 'target_endpoint_in_zone': zone(target),
                         'status': 'exact_paper_N', 'paper_N': 10 * K,
                         'endpoint_compatible_N': endpoint_N,
                         'endpoint_frame_status': 'relaxed_N',
                         'endpoint_frame_first_exit': first_exit(system, witness_trace, endpoint_zone, path_name=witness_name or row['O']),
                         'endpoint_frame_target_contained': endpoint_zone(target),
                         'paper_N_matches': N == 10 * K,
                         'all_reported_endpoint_x_range': [min(xs), max(xs)],
                         'any_single_3m_column_arm_covers_all_endpoints': max(xs) - min(xs) < 3 * m,
                         'reported_endpoints_outside_chosen_zone': [n for n, p in endpoints.items() if not zone(p)]},
            'frame': {'source_m': m, 'source_h': legacy['h'], 'required_h': zone.h,
                      'h_matches': legacy['h'] == zone.h, 'source_ell2': legacy['ell2'],
                      'printed_ell2': printed_ell2, 'source_ell2_matches_printed': legacy['ell2'] == printed_ell2,
                      'K_canonical': K, 'simulation_of_target': 'UNVERIFIED'},
            'validated_candidate_paths': list(paths), 'pairs': pairs}


def run(source_root, fixture_root, *, closure_caps=None):
    source_root, fixture_root = Path(source_root), Path(fixture_root)
    rows = admitted_rows(source_root)
    results = [measure(source_root / (r['tag'] + '.json'),
                       source_root / 'reports' / (r['tag'] + '.full.json'), row=r,
                       closure_caps=closure_caps) for r in rows]
    near = measure(fixture_root / 'near-miss-d3-converted.json',
                   source_root / 'reports/a0000.full.json', row=rows[0], closure_caps=closure_caps)
    near['id'] = 'near-miss-d3-converted'
    return {'schema_version': 1, 'mode': 'witness_only' if closure_caps is None else 'bounded_closure',
            'attempts_sha256': digest(source_root / 'attempts.jsonl'),
            'scope': 'physical replay of selected O/H words; no historical census completeness claim',
            'rows': [near] + results,
            'summary': {'historically_admitted_fold_rows': len(rows),
                        'noncalibration_fold_rows': sum(not r.get('calibration', False) for r in rows),
                        'zone_status_counts': {s: sum(r['status'] == s for r in [near] + results)
                                               for s in ('YES', 'NO', 'UNKNOWN')}}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-root', required=True)
    p.add_argument('--fixture-root', required=True)
    p.add_argument('--output', required=True)
    p.add_argument('--closure', action='store_true')
    p.add_argument('--states-cap', type=int, default=1000)
    p.add_argument('--edges-cap', type=int, default=5000)
    p.add_argument('--tiles-cap', type=int, default=512)
    p.add_argument('--seconds', type=float, default=10)
    args = p.parse_args()
    caps = {k: getattr(args, k) for k in ('states_cap', 'edges_cap', 'tiles_cap', 'seconds')} if args.closure else None
    Path(args.output).write_text(json.dumps(run(args.source_root, args.fixture_root, closure_caps=caps), indent=2) + '\n')


if __name__ == '__main__':
    main()
