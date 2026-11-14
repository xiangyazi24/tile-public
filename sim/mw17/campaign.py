"""Fixed G2 frame/whole-assembly pilot; no Case-3 or G3 search.

Run the complete 80-slot protocol only on the admitted compute node.  Each
frame-legal closure has its own resource-limited interpreter. Failed slots,
off-frame descriptions and capped computations are retained, never replaced.
An out/STOP file stops new workers between slots and records remaining slots
as UNKNOWN. Process-group TERM/cancellation belongs to the operator; this driver
does not install a separate TERM lifecycle.
"""
import argparse
import collections
import copy
import hashlib
import json
import random
import resource
import subprocess
import sys
import time
from pathlib import Path

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from sim.core import semantic_hash, policy_hash, seed_audit
from sim.mw17 import generators, harness, mutate, closure
from sim.mw17.provenance import publish_result
from sim.results import run_context, validate_outcome, digest, evidence_errors

ROOT = Path(__file__).resolve().parents[2]
N2_INDICES = tuple(j * 369 // 14 for j in range(15))
PROTOCOL = {
    'gate': 'G2', 'schema': 'sim-e-G2-fixed80-v1', 'seed': 20261024,
    'm_order': [2, 1], 'generators': ['inverse', 'mutation'], 'slots_per_cohort': 20,
    'recipes': list('ABCDE'), 'fork_order': 0, 'N2_indices': list(N2_INDICES),
    'mutation_max_proposals': 100, 'mutate_tries': 1,
    'states_cap': 3000, 'edges_cap': 15000, 'tiles_cap': 256,
    'seconds': 8, 'validation_seconds': 8, 'worker_wall_seconds': 25,
    'worker_cpu_seconds': 22, 'worker_address_space_bytes': 768 * 1024**2,
    'aggregate_wall_seconds': 2100,
    'mutation_filter': 'unchanged mutate(plan=True,tries=1); None includes internal admission rejection',
    'identity_scope': 'core.semantic_hash: exact physical rows/glues/full seed; excludes names/ranks/frame',
}


def _write(path, value):
    # Preserve description type/seed insertion order for bounded policy replay.
    Path(path).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def physical_id(description):
    return semantic_hash(harness.from_json(description).physical_system)


def inverse_parents(m):
    parents = [(f'309-{name}', generators.inverse_recipe(name, m=m, fork_order=0)) for name in 'ABCDE']
    wanted = set(N2_INDICES)
    for index, desc in enumerate(generators.two_face_extensions(m=m)):
        if index in wanted:
            parents.append((f'203-N2-{index}', desc))
    if len(parents) != 20:
        raise ValueError('literal inverse family did not supply the fixed 20 parents')
    return parents


def mutation_slots(parents, rng, *, max_proposals=100):
    """One unique child per parent. This does not bypass mutate's own filter."""
    seen, slots = set(), []
    for index, (parent_id, parent) in enumerate(parents):
        parent_key = physical_id(parent)
        attempts, child, action = [], None, None
        for number in range(max_proposals):
            try:
                proposal = mutate.mutate(parent, rng, tries=1)
                if proposal is None:
                    attempts.append({'proposal': number, 'status': 'FILTER_REJECTED_OR_UNSUPPLIED'})
                    continue
                proposed, operator = proposal
                key = physical_id(proposed)
                if key == parent_key or key in seen:
                    attempts.append({'proposal': number, 'status': 'PHYSICAL_DUPLICATE',
                                     'physical_id': key, 'operator': operator})
                    continue
                child, action = proposed, operator
                seen.add(key)
                attempts.append({'proposal': number, 'status': 'SELECTED', 'physical_id': key,
                                 'operator': operator})
                break
            except (ValueError, KeyError, TypeError, RuntimeError) as err:
                attempts.append({'proposal': number, 'status': 'PROPOSAL_ERROR',
                                 'error': type(err).__name__ + ': ' + str(err)})
        slots.append({'slot': index, 'parent_id': parent_id, 'parent': parent,
                      'description': child, 'operator': action, 'attempts': attempts,
                      'slot_status': 'EMITTED' if child is not None else 'NO_CHILD_WITHIN_CAP',
                      'filter': PROTOCOL['mutation_filter']})
    return slots


def make_slots(seed=20261024):
    rng, result = random.Random(seed), []
    for m in PROTOCOL['m_order']:
        parents = inverse_parents(m)
        seen = set()
        for index, (parent_id, desc) in enumerate(parents):
            key = physical_id(desc)
            duplicate = key in seen; seen.add(key)
            result.append({'id': f'inverse-m{m}-{index:02d}', 'generator': 'inverse', 'm': m,
                           'slot': index, 'parent_id': parent_id, 'parent': desc, 'description': desc,
                           'attempts': [], 'slot_status': 'DUPLICATE_FIXED_SLOT' if duplicate else 'EMITTED'})
        for row in mutation_slots(parents, rng, max_proposals=PROTOCOL['mutation_max_proposals']):
            result.append(dict(row, id=f'mutation-m{m}-{row["slot"]:02d}', generator='mutation', m=m))
    return result


def frame_table(description):
    d = harness.resolve(description)
    K = harness.final_type_count(d); m = d.get('m', 1); expected = harness.plan_values(K, m)
    frame = {'K_final': K, 'named_types': len(d['types']), 'm': m, 'h': d['h'], 'ell2': d['ell2'],
             'N': d['zone'].get('N'), 'expected': expected, 'full_row_identity': harness.full_row_identity(d),
             'true_zone': d.get('true_zone', d['zone']), 'seed': d['seed'],
             'legacy_canonical_hash': harness.canonical_hash(d),
             'canonical_hash_scope': 'legacy description identity only; physical dedupe uses core.semantic_hash'}
    try:
        S = harness.from_json(d); audit = seed_audit(S.physical_system)
        cross = {(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)}
        checks = {'physical_rows_injective': frame['full_row_identity']['injective'],
                  'seed_stable': audit['seed_stable'],
                  'seed_support_cross': all((x // m, y // m) in cross for x, y in S.seed),
                  'seed_inside_true_zone': all(S.inbox(p) for p in S.seed),
                  'true_zone_consistent': d.get('true_zone', d['zone']) == d['zone'],
                  'zone_is_flippedL': d['zone'].get('kind') == 'flippedL' and d['zone'].get('m') == m,
                  'exact_N': d['zone'].get('N') == expected['N'],
                  'h': d['h'] == expected['h'], 'ell2': d['ell2'] == expected['ell2']}
        frame.update(checks=checks, holds=all(checks.values()), seed_validation=audit,
                     physical_id=semantic_hash(S.physical_system),
                     policy_id=policy_hash(S.physical_system, PROTOCOL))
    except (ValueError, KeyError, TypeError) as err:
        frame.update(holds=False, checks={}, error=type(err).__name__ + ': ' + str(err))
    return frame


def load_fixture_evidence(path):
    if path is None:
        return None
    evidence = json.loads(Path(path).read_text())
    if errors := evidence_errors(evidence, 'fixture_test'):
        raise ValueError('invalid fixture evidence: ' + '; '.join(errors))
    sources = evidence.get('source_files', {})
    for name in ('sim/mw17/campaign.py', 'sim/tests/test_campaign.py', 'sim/mw17/closure.py'):
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if sources.get(name) != actual:
            raise ValueError('fixture evidence is not bound to current source: ' + name)
    return evidence


def _context(description, config, domain='one generated full-seed system, whole finite assemblies'):
    return run_context(description, system=harness.from_json(description), model_id='mw17-G2',
                       policy_id='fixed80-frame-and-whole-assembly-v1', parameters=config,
                       domain=domain, caps=config)


def unknown_outcome(description, reason, *, config=PROTOCOL, fixture=None, details=None):
    raw = {'status': 'UNKNOWN', 'reason': reason, 'details': details,
           'closure_status': 'UNKNOWN', 'production_verdict': 'UNKNOWN', 'H_status': 'NOT_COMPUTED'}
    return publish_result(raw, context=_context(description, config), fixture_test=fixture,
        evidence={'claim': 'UNKNOWN', 'scope': 'G2 slot without a qualified completed closure',
                  'closure_status': 'UNKNOWN', 'production_verdict': 'UNKNOWN',
                  'coverage': {'complete': False, 'counts': {}, 'omitted_branches': ['closure not completed'],
                               'stop_reasons': [reason], 'required_components': [
                                   {'id': 'whole_assembly_closure', 'required': True, 'status': 'UNKNOWN'}]}})


def worker_result(description, *, config=PROTOCOL, fixture=None):
    frame = frame_table(description)
    if not frame['holds']:
        return unknown_outcome(description, 'FRAME_OFF', config=config, fixture=fixture, details=frame)
    options = {k: config[k] for k in ('states_cap', 'edges_cap', 'tiles_cap', 'seconds', 'validation_seconds')}
    raw = closure.enumerate_productions(description, **options, require_frame=True,
                                       internal_computation=True)
    # Reuse the accepted closure publication checks, binding the outer limits too.
    return publish_result(raw, context=_context(description, config), fixture_test=fixture,
                          evidence=closure._publication(raw))


def run_isolated(description, directory, *, config=PROTOCOL, fixture_path=None, fixture=None,
                 remaining_seconds=None):
    directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
    _write(directory / 'description.json', description)
    _write(directory / 'limits.json', config)
    command = [sys.executable, '-I', '-B', str(Path(__file__).resolve()), '--worker',
               str(directory / 'description.json'), '--out', str(directory),
               '--limits', str(directory / 'limits.json')]
    if fixture_path:
        command += ['--fixture-evidence', str(Path(fixture_path).resolve())]
    wall = config['worker_wall_seconds']
    if remaining_seconds is not None:
        wall = min(wall, max(0, remaining_seconds))
    started = time.monotonic(); reason = None; returncode = None
    try:
        with (directory / 'stdout.txt').open('w') as stdout, (directory / 'stderr.txt').open('w') as stderr:
            completed = subprocess.run(command, stdout=stdout, stderr=stderr, timeout=wall, check=False)
            returncode = completed.returncode
        if returncode != 0:
            reason = 'WORKER_EXIT_' + str(returncode)
    except subprocess.TimeoutExpired:
        reason = 'WORKER_WALL_CAP'
    receipt = {'command': command, 'returncode': returncode, 'wall_seconds': time.monotonic()-started,
               'wall_limit': wall, 'cpu_limit': config['worker_cpu_seconds'],
               'address_space_limit': config['worker_address_space_bytes'], 'stop_reason': reason}
    _write(directory / 'process.json', receipt)
    if reason is None:
        try:
            result = json.loads((directory / 'outcome.json').read_text())
            validate_outcome(result)
            if result['identity']['input_sha256'] != digest(description):
                raise ValueError('worker input identity differs')
            return result
        except (OSError, ValueError, KeyError, TypeError) as err:
            reason = 'WORKER_OUTPUT_INVALID: ' + str(err)
    result = unknown_outcome(description, reason, config=config, fixture=fixture, details=receipt)
    _write(directory / 'outcome.json', result)
    return result


def run_campaign(out, *, seed=20261024, fixture_path=None):
    out = Path(out).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError('output directory must be new or empty; existing evidence is not overwritten')
    out.mkdir(parents=True, exist_ok=True)
    fixture = load_fixture_evidence(fixture_path)
    config = dict(PROTOCOL, seed=seed); start = time.monotonic()
    _write(out / 'protocol.json', config)
    slots = make_slots(seed)
    rows, physical_occurrences = [], collections.defaultdict(list)
    for slot in slots:
        directory = out / slot['id']; directory.mkdir()
        metadata = {k: v for k, v in slot.items() if k not in ('parent', 'description')}
        _write(directory / 'sampling.json', metadata)
        _write(directory / 'parent.json', slot['parent'])
        d = slot['description']
        frame = frame_table(d) if d is not None else None
        remaining = config['aggregate_wall_seconds'] - (time.monotonic()-start)
        if (out / 'STOP').exists():
            if d is not None:
                _write(directory / 'description.json', d)
            result = unknown_outcome(d if d is not None else slot['parent'], 'STOP_FILE',
                                     config=config, fixture=fixture, details=metadata)
        elif d is None:
            result = unknown_outcome(slot['parent'], slot['slot_status'], config=config, fixture=fixture,
                                     details={'domain': 'mutation attempt from this parent; no child emitted', **metadata})
        else:
            _write(directory / 'description.json', d)
            physical_occurrences[physical_id(d)].append(slot['id'])
            if slot['slot_status'] != 'EMITTED':
                result = unknown_outcome(d, slot['slot_status'], config=config, fixture=fixture, details=metadata)
            elif not frame['holds']:
                result = unknown_outcome(d, 'FRAME_OFF', config=config, fixture=fixture, details=frame)
            elif remaining <= 0:
                result = unknown_outcome(d, 'AGGREGATE_WALL_CAP', config=config, fixture=fixture)
            else:
                result = run_isolated(d, directory, config=config, fixture_path=fixture_path,
                                      fixture=fixture, remaining_seconds=remaining)
        _write(directory / 'outcome.json', result)
        raw = result['computation']
        row = dict(metadata, frame=frame, closure_status=result['closure_status'],
                   production_verdict=result['production_verdict'], claim=result['claim'],
                   raw_closure_status=raw.get('closure_status'), raw_production_verdict=raw.get('production_verdict'),
                   closure_reason=raw.get('reason') or raw.get('raw', {}).get('summary', {}).get('cap_reason')
                       or raw.get('validation', {}).get('reason'),
                   H_status=raw.get('H_status') if result['closure_status'] == 'COMPLETE' else 'NOT_COMPUTED',
                   raw_H_status=raw.get('H_status'), raw_closure_counts=raw.get('raw', {}).get('summary'),
                   legacy_canonical_hash=frame.get('legacy_canonical_hash') if frame else None,
                   input_sha256=result['identity']['input_sha256'],
                   semantic_system_sha256=result['identity']['semantic_system_sha256'],
                   policy_sha256=result['identity']['policy_sha256'], outcome=str(directory / 'outcome.json'))
        rows.append(row); _write(out / 'table.json', rows)
    duplicates = {k: ids for k, ids in physical_occurrences.items() if len(ids) > 1}
    groups = {}
    for generator in PROTOCOL['generators']:
        for m in PROTOCOL['m_order']:
            cohort = [r for r in rows if r['generator'] == generator and r['m'] == m]
            groups[f'{generator}-m{m}'] = {
                'slots': len(cohort), 'emitted': sum(r['frame'] is not None for r in cohort),
                'frame_legal': sum(bool(r['frame'] and r['frame']['holds']) for r in cohort),
                'closure_statuses': dict(collections.Counter(r['closure_status'] for r in cohort)),
                'production_verdicts': dict(collections.Counter(r['production_verdict'] for r in cohort)),
                'slot_statuses': dict(collections.Counter(r['slot_status'] for r in cohort)),
                'proposal_statuses': dict(collections.Counter(a['status'] for r in cohort for a in r['attempts']))}
    summary = {'gate': 'G2', 'protocol': config, 'slots': len(rows), 'cohorts': groups,
               'all_physical_duplicate_groups': duplicates,
               'cross_cohort_physical_duplicates': {k: ids for k, ids in duplicates.items()
                   if len({v.rsplit('-', 1)[0] for v in ids}) > 1},
               'wall_seconds': time.monotonic()-start, 'G3': 'NOT_RUN',
               'scope': 'fixed bounded sample; no universal absence or Case-3 activation claim'}
    _write(out / 'summary.json', summary)
    return summary


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gate', choices=['G2']); parser.add_argument('--out', required=True)
    parser.add_argument('--seed', type=int, default=20261024)
    parser.add_argument('--fixture-evidence'); parser.add_argument('--worker'); parser.add_argument('--limits')
    args = parser.parse_args(argv)
    if args.worker:
        config = json.loads(Path(args.limits).read_text())
        resource.setrlimit(resource.RLIMIT_CPU, (config['worker_cpu_seconds'], config['worker_cpu_seconds']))
        resource.setrlimit(resource.RLIMIT_AS, (config['worker_address_space_bytes'], config['worker_address_space_bytes']))
        d = json.loads(Path(args.worker).read_text())
        result = worker_result(d, config=config, fixture=load_fixture_evidence(args.fixture_evidence))
        _write(Path(args.out) / 'outcome.json', result)
        print(json.dumps({'closure_status': result['closure_status'], 'production_verdict': result['production_verdict']}))
    elif args.gate == 'G2':
        print(json.dumps(run_campaign(args.out, seed=args.seed, fixture_path=args.fixture_evidence)))
    else:
        parser.error('--gate G2 is required for the parent driver')


if __name__ == '__main__':
    main()
