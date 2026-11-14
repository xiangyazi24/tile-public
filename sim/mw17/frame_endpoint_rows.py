"""Calibrated translation of two fixed endpoint fixtures; no new tile physics."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = 'sim.mw17'

from . import engine, harness, hosts, observe, shift4_zs
from ..results import snapshot

ROOT = Path(__file__).resolve().parents[2]
VARIANTS = ('P1', 'P2')


def source_path(variant):
    if variant not in VARIANTS:
        raise ValueError('unknown fixed endpoint source: ' + str(variant))
    return ROOT / 'sim/fixtures/hosts/legal-rows' / ('461-' + variant + '.json')


def build(variant):
    raw = source_path(variant).read_bytes()
    original = json.loads(raw)
    model = copy.deepcopy(original)
    translate = lambda word: [[x + 4, y + 4, t] for x, y, t in word]
    model['seed'] = translate(original['seed'])
    model['paths'] = {n: translate(A) for n, A in original['paths'].items()}
    K = len({tuple(row) for row in model['table_NESW'].values()})
    values = harness.plan_values(K, 11)
    model.update(id='466-frame-' + variant, K=K, m=11, h=values['h'], ell2=values['ell2'],
                 zone={'kind': 'flippedL', 'm': 11, 'N': values['N']},
                 scope='Exact physical translation with recalibrated frame; endpoint target is not presumed retained.')
    model['design'] = {
        'translation': [4, 4], 'source_m': original['m'], 'new_m': 11,
        'source_h': original['h'], 'source_ell2': original['ell2'],
        'source_zone': original['zone'], 'transformed_old_box': [0, 20, 0, 10],
        'source_design_untranslated': original['design'],
        'table_and_rank_unchanged': True, 'no_seed_cell_added_removed_or_replaced': True,
        'old_pair_indices': [7, 10], 'current_pair_indices': [7, 19],
        'translation_only_seed_bound': {'wide_rows': [{'y': -4, 'x_first': -4, 'x_last': 16, 'width': 21},
                                                      {'y': 6, 'x_first': -4, 'x_last': 10, 'width': 15}],
                                      'row_separation': 10, 'necessary_m_at_least': 11},
        'scope': 'Only this literal physical translation/recalibration; no exclusion of other geometric realizations.'}
    model['provenance'] = {'source_fixture': str(source_path(variant).relative_to(ROOT)),
                           'source_fixture_sha256': hashlib.sha256(raw).hexdigest(),
                           'generator': 'sim/mw17/frame_endpoint_rows.py:build'}
    return model


def description(model):
    return {'name': model['id'], 'types': model['table_NESW'], 'rank': model['rank'],
            'seed': {str(x) + ',' + str(y): t for x, y, t in model['seed']},
            **{k: model[k] for k in ('m', 'h', 'ell2', 'zone')}}


def measure(model):
    S = shift4_zs.system(model)
    words = {n: hosts._word(A) for n, A in model['paths'].items()}
    result = {'id': model['id'], 'model': model, 'frame': observe.frame_checks(description(model)),
              'seed_below_h': all(p[1] < S.h for p in S.seed),
              'seed_all_in_true_zone': all(S.inbox(p) for p in S.seed),
              'native': {}, 'calls': 'NOT_RUN_UNLESS_NONEMPTY_FIRST_H_IS_SUPPLIED',
              'R_T_fields': 'UNSUPPLIED_NO_ACTUAL_STAGE', 'whole_assembly_graph': 'NOT_ENUMERATED'}
    for n, A in words.items():
        i, j = model['design']['old_pair_indices' if n == 'O' else 'current_pair_indices']
        result['native'][n] = {'word': A, 'physical': hosts.native_validation(S, A),
            'first_h': observe._first_h_membership(S, A), 'selected_ell': engine.ell_glue(A, S.ell2),
            'actual_REP': engine.rep_pairs(S, A, m=S.m)[0],
            'preserved_pair_distance': {'i': i, 'j': j, 'delta_x': A[j][0][0] - A[i][0][0],
                                        'required_3m': 3 * S.m,
                                        'passes': A[j][0][0] - A[i][0][0] >= 3 * S.m}}
    # Exactly one maintained all-root census. Continue after any zone exit;
    # h, the full physical seed and the calibrated true zone are unchanged.
    H, escapes, dead, nodes, positions = S.census(cap=10000, stop_on_zone_exit=False)
    box = model['design']['transformed_old_box']
    inside_box = lambda p: box[0] <= p[0] <= box[1] and box[2] <= p[1] <= box[3]
    result['census'] = {'status': 'COMPLETE_UNRESTRICTED_FIRST_H', 'nodes': nodes,
        'H_count': len(H), 'H': H, 'first_outside_paths': escapes,
        'dead_count': len(dead), 'dead_paths': dead, 'positions': sorted(positions),
        'all_reached_positions_inside_transformed_old_box': all(inside_box(p) for p in positions),
        'all_reached_positions_inside_true_zone': all(S.inbox(p) for p in positions),
        'seed_inside_transformed_old_box': all(inside_box(p) for p in S.seed),
        'height_stop': S.h, 'node_cap': 10000, 'stop_on_zone_exit': False}
    no_exit = (not H and not escapes and result['seed_all_in_true_zone']
               and S.physical_system.temperature == 1)
    result['production_boundary'] = {
        'status': 'CONFINED_BY_COMPLETE_POSITIVE_ANCESTRY' if no_exit else 'UNKNOWN',
        'reason': 'At temperature1, each produced tile has a positive simple seed ancestry. With no h or exit stops, every enumerated branch dies.',
        'premises': {'temperature_one': S.physical_system.temperature == 1,
                     'seed_in_true_zone': result['seed_all_in_true_zone'],
                     'no_first_h_stop': not H, 'no_zone_exit': not escapes}}
    result['status'] = 'NOT_REPRODUCED_EMPTY_PHYSICAL_H' if no_exit else 'MEASURED_OTHER_OUTCOME'
    result['first_failed_target_field'] = 'NAMED_ORIGINALS_NOT_FIRST_H_AND_H_EMPTY' if no_exit else 'UNSUPPLIED'
    return result


def fingerprint():
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted((ROOT / 'sim').rglob('*.py'))}


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--fixture', required=True)
    p.add_argument('--out', required=True)
    args = p.parse_args(argv)
    target = Path(args.out)
    if target.exists():
        raise ValueError('refusing receipt overwrite')
    before = fingerprint()
    start = time.process_time()
    rec = {'source_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
           'source_before': before, 'fixture_sha256': hashlib.sha256(Path(args.fixture).read_bytes()).hexdigest(),
           'caps': {'CPU_soft': 8, 'CPU_hard': 10, 'wall_seconds': 45, 'census_nodes': 10000}}
    def expired(*unused):
        raise TimeoutError('CPU_OR_WALL_CAP')
    resource.setrlimit(resource.RLIMIT_CPU, (8, 10))
    signal.signal(signal.SIGXCPU, expired)
    signal.signal(signal.SIGALRM, expired)
    signal.alarm(45)
    try:
        rec['result'] = measure(json.loads(Path(args.fixture).read_text()))
        rec['status'] = rec['result']['status']
    except (TimeoutError, RuntimeError, ValueError, KeyError) as err:
        rec.update(status='UNKNOWN', error=type(err).__name__ + ': ' + str(err))
    finally:
        signal.alarm(0)
        rec['CPU_seconds'] = time.process_time() - start
        rec['peak_RSS_bytes'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        rec['source_after'] = fingerprint()
        rec['source_stable'] = before == rec['source_after']
        if not rec['source_stable']:
            rec['status'] = 'INVALIDATED_SOURCE_CHANGE'
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(snapshot(rec), sort_keys=True, indent=2) + '\n')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
