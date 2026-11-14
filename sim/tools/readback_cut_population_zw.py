"""Verify archived rows and tabulate saved observations; never rerun physics."""
import argparse
import csv
import gzip
import hashlib
import io
import json
from collections import Counter, defaultdict
from pathlib import Path

JOBS = (7406, 7410, 7412)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()
    path.write_bytes(gzip.compress(raw, mtime=0) if path.suffix == '.gz' else raw)


def read_rows(job, remote):
    path = remote / f'{job}-readback/results/population/rows.jsonl.gz'
    with gzip.open(path, 'rt') as f:
        yield from (json.loads(line) for line in f)


def row_digest(row):
    return sha(json.dumps(row, sort_keys=True, separators=(',', ':')).encode())


def verify_preservation(prior, current, selected, expected_reused):
    """Reject domain drift or changed rows outside a declared recovery subset."""
    selected=set(selected)
    if set(prior)!=set(current) or not selected.issubset(current):
        raise ValueError('recovery UID domain mismatch')
    unchanged=[uid for uid in current if uid not in selected]
    if len(unchanged)!=expected_reused:
        raise ValueError('reused row count mismatch')
    if any(prior[uid]!=current[uid] for uid in unchanged):
        raise ValueError('row outside recovery subset changed')
    return unchanged


def truth(value):
    return 'TRUE' if value is True else 'FALSE' if value is False else 'UNKNOWN'


def seed_class(row):
    value = row.get('geometry', {}).get('cross_support')
    return 'C_m' if value is True else 'NOT_C_m' if value is False else 'UNCLASSIFIED'


def metric(row, mode, key):
    return row.get('modes', {}).get(mode, {}).get(key, 'UNKNOWN')


def exists(row, mode):
    value = metric(row, mode, 'WIN_seed')
    if value is True or row.get('nontrivial_' + mode) is False:
        return True
    if mode == 'CUT' and row.get('orders', {}).get('K-ORDER', {}).get('blocks_H_and_nonseed_nowhere_h') is True:
        return True
    return value


def summarize(rows):
    out = {'pointers': len(rows), 'status': dict(Counter(r['status'] for r in rows))}
    admitted = [r for r in rows if r['status'] == 'ADMITTED']
    out['admitted'] = len(admitted)
    for mode in ('FULL', 'CUT'):
        out[mode] = {
            'DAG_status': dict(Counter(metric(r, mode, 'status') for r in admitted)),
            'raw_WIN': dict(Counter(truth(metric(r, mode, 'WIN_seed')) for r in admitted)),
            'certified_WIN': dict(Counter(truth(exists(r, mode)) for r in admitted)),
            'ALL': dict(Counter(truth(metric(r, mode, 'every_maximal_branch_wins')) for r in admitted)),
            'nontrivial': sum(r['nontrivial_' + mode] for r in admitted),
        }
    out['ALL_transition'] = dict(Counter('->'.join(truth(metric(r, m, 'every_maximal_branch_wins')) for m in ('FULL', 'CUT')) for r in admitted))
    out['raw_WIN_transition'] = dict(Counter('->'.join(truth(metric(r, m, 'WIN_seed')) for m in ('FULL', 'CUT')) for r in admitted))
    out['orders'] = {}
    for name in ('K-ORDER', 'C-ORDER/K'):
        out['orders'][name] = {
            'wins': dict(Counter(truth(r['orders'][name]['blocks_H_and_nonseed_nowhere_h']) for r in admitted)),
            'dynamic_stops': sum(r['orders'][name]['stop_count'] for r in admitted),
        }
    out['static'] = {name: {kind: sum(r['static_cut_graph'][name][kind] for r in admitted)
                           for kind in ('ordered_edges', 'position_witnesses')}
                     for name in ('kW_ge_kP', 'kW_lt_kP')}
    out['rows_with_static_edges'] = sum(any(r['static_cut_graph'][name]['ordered_edges'] for name in ('kW_ge_kP', 'kW_lt_kP')) for r in admitted)
    out['frame'] = {name: dict(Counter(truth(r['geometry'].get(name)) for r in admitted))
                    for name in ('h_equals_10m', 'seed_below_h', 'PLAN_ell2_matches', 'PLAN_N_matches', 'true_zone_parameterization')}
    return out


def tsv(path, fields, records):
    f = io.StringIO(newline='')
    writer = csv.DictWriter(f, fieldnames=fields, delimiter='\t', lineterminator='\n')
    writer.writeheader()
    for row in records:
        writer.writerow({key: row.get(key, '') for key in fields})
    raw = f.getvalue().encode()
    path.write_bytes(gzip.compress(raw, mtime=0) if path.suffix == '.gz' else raw)


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--support-dir',type=Path,required=True)
    args=parser.parse_args(argv)
    ROOT=args.support_dir.resolve()
    REMOTE=ROOT/'remote'
    manifests, checks, sources = {}, {}, {}
    prior = None
    source_job = {}
    for job in JOBS:
        root = REMOTE / f'{job}-readback/results'
        manifest_path = root / 'artifact-manifest.json'
        manifest_data = manifest_path.read_bytes() if manifest_path.exists() else gzip.decompress(manifest_path.with_suffix('.json.gz').read_bytes())
        manifest = json.loads(manifest_data)
        manifests[job] = manifest
        checked = []
        for relative, pin in manifest.items():
            p = root / relative
            if not p.is_file():
                continue  # Full vectors/DAGs remain on the cluster; its receipt covers them.
            data = p.read_bytes()
            assert len(data) == pin['bytes'] and sha(data) == pin['sha256'], (job, relative)
            checked.append(relative)
        before = json.loads((root / 'source-before.json').read_text())
        after = json.loads((root / 'source-after.json').read_text())
        assert before == after and not before['package_dirty']
        sources[job] = before
        for exit_file in ('job.exit', 'suite.exit', 'population.exit'):
            assert (root / exit_file).read_text().strip() == '0', (job, exit_file)
        current = {}
        for row in read_rows(job, REMOTE):
            assert row['uid'] not in current
            current[row['uid']] = row_digest(row)
        assert len(current) == 10795
        check = {'verified_local_files': checked, 'rows': len(current),
                 'source_commit': before['package_commit'], 'source_unchanged': True}
        if prior is not None:
            receipt = json.loads((root / 'population/recovery-receipt.json').read_text())
            selected = set(receipt['selected_uids'])
            unchanged = verify_preservation(prior, current, selected, receipt['prior_rows_reused_unchanged'])
            assert receipt['population_generator_called'] is False and receipt['prior_caps_rerun'] is False
            check.update(selected_uids=sorted(selected), prior_rows_JSON_equal=len(unchanged))
            for uid in selected:
                source_job[uid] = job
        else:
            source_job = dict.fromkeys(current, job)
        checks[str(job)] = check
        prior = current
    # Recovery changes storage adaptation and tooling, never the physical engine/DAG.
    physics = ['core/physical.py', 'mw17/win_seed_zv.py', 'mw17/engine.py',
               'mw17/history.py', 'mw17/isolated_late_host.py', 'mw17/cross_leaf_zs.py']
    assert all(len({sources[j]['source_sha256'][p] for j in JOBS}) == 1 for p in physics)

    rows = list(read_rows(7412, REMOTE))
    admitted = [r for r in rows if r['status'] == 'ADMITTED']
    assert len(admitted) == 10784 and Counter(r['status'] for r in rows) == {'ADMITTED': 10784, 'EXCLUDED': 11}
    unique = {}
    alias_groups = defaultdict(list)
    losses, all_stop_checks, host_rows, caps = [], Counter(), [], []
    for r in rows:
        uid = r['uid']
        if r['status'] != 'ADMITTED':
            continue
        vector = 'population/' + r['frozen_vector']
        assert vector in manifests[source_job[uid]], (uid, source_job[uid], vector)
        assert r['nontrivial_FULL'] is False or r['nontrivial_CUT'] is True
        alias_groups[r['source_vector_digest']].append(uid)
        earlier = unique.setdefault(r['source_vector_digest'], r)
        assert earlier['static_cut_graph'] == r['static_cut_graph']
        for mode in ('FULL', 'CUT'):
            assert earlier['nontrivial_' + mode] == r['nontrivial_' + mode]
            for key in ('WIN_seed', 'every_maximal_branch_wins'):
                left, right = metric(earlier, mode, key), metric(r, mode, key)
                assert not (isinstance(left, bool) and isinstance(right, bool) and left != right)
        c = dict(r['c_original']['__ordered_map__'])
        k = r['k_original']
        for name in ('kW_ge_kP', 'kW_lt_kP'):
            g = r['static_cut_graph'][name]
            assert len(g['edges']) == len(g['first_witnesses']) == g['ordered_edges']
            for edge, witness in zip(g['edges'], g['first_witnesses']):
                w, p = edge
                assert [w, p] == [witness['W'], witness['P']]
                assert (k[w] >= k[p]) == (name == 'kW_ge_kP')
                assert witness['a'] <= witness['cW'] == c[w] and witness['b'] <= witness['cP'] == c[p]
                assert witness['owner_vs_native'] in ('OFF_P', 'NATIVE')
        dead = r.get('CUT_dead_states', [])
        if metric(r, 'CUT', 'every_maximal_branch_wins') is False:
            assert dead
            loss = {'uid': uid, 'source_job': source_job[uid], 'source_vector': vector,
                    'source_vector_sha256': manifests[source_job[uid]][vector]['sha256'],
                    'geometry': r['geometry'], 'coverage': r['coverage'], 'k_original': k,
                    'c_original': c, 'dead_states': dead}
            for d in dead:
                assert d['remaining']
                for stop in d['remaining']:
                    p, w = stop['member'], stop['owner_member']
                    assert stop['a'] <= stop['cW'] == c[w] and stop['b'] <= stop['cP'] == c[p]
                    assert stop['a_le_cW'] and stop['fresh_births'] == 0 and not stop['READY']['ready']
                    assert stop['owner_fulltype'] != stop['requested_fulltype']
                    assert stop['owner_vs_native'] in ('OFF_P', 'NATIVE')
                    assert stop['owner_birth']['member'] == w and stop['owner_birth']['own_index'] == stop['a']
                    all_stop_checks[stop['owner_vs_native']] += 1
                    all_stop_checks['kW_gt_kP' if k[w] > k[p] else 'kW_eq_kP' if k[w] == k[p] else 'kW_lt_kP'] += 1
            losses.append(loss)
        data = {'uid': uid, 'source_job': source_job[uid], 'cohort': r['cohort'],
                'C_m': seed_class(r), 'H': r['H'], 'm': r['geometry']['m'], 'h': r['geometry']['h'],
                'zone_cuts': r['coverage']['zone_cuts'],
                'nontrivial_FULL': r['nontrivial_FULL'], 'nontrivial_CUT': r['nontrivial_CUT'],
                'K_win': r['orders']['K-ORDER']['blocks_H_and_nonseed_nowhere_h'],
                'CK_win': r['orders']['C-ORDER/K']['blocks_H_and_nonseed_nowhere_h'],
                'K_stops': r['orders']['K-ORDER']['stop_count'],
                'CK_stops': r['orders']['C-ORDER/K']['stop_count'],
                'edges_ge': r['static_cut_graph']['kW_ge_kP']['ordered_edges'],
                'edges_lt': r['static_cut_graph']['kW_lt_kP']['ordered_edges'],
                'witnesses_ge': r['static_cut_graph']['kW_ge_kP']['position_witnesses'],
                'witnesses_lt': r['static_cut_graph']['kW_lt_kP']['position_witnesses'],
                'CUT_losing_states': len(dead), 'frozen_vector': r['frozen_vector'],
                'source_vector_digest': r['source_vector_digest']}
        for mode in ('FULL', 'CUT'):
            data[mode + '_WIN_raw'] = truth(metric(r, mode, 'WIN_seed'))
            data[mode + '_WIN_certified'] = truth(exists(r, mode))
            data[mode + '_ALL'] = truth(metric(r, mode, 'every_maximal_branch_wins'))
            data[mode + '_DAG_status'] = metric(r, mode, 'status')
            if data[mode + '_DAG_status'] != 'COMPLETE_EXACT_OWN_WORD_DAG':
                caps.append({'uid': uid, 'source_job': source_job[uid], 'mode': mode,
                             'status': data[mode + '_DAG_status'], 'raw_WIN': data[mode + '_WIN_raw'],
                             'certified_WIN': data[mode + '_WIN_certified'], 'ALL': data[mode + '_ALL'],
                             'cap_reason': r['modes'][mode].get('cap_reason', 'CPU alarm')})
        host_rows.append(data)
    host_rows.sort(key=lambda r: r['uid'])
    groups = {'ALL': rows}
    for name in ('C_m', 'NOT_C_m', 'UNCLASSIFIED'):
        group = [r for r in rows if seed_class(r) == name]
        groups[name] = group
        for mode in ('FULL', 'CUT'):
            groups[name + ';nontrivial_' + mode] = [r for r in group if r.get('nontrivial_' + mode) is True]
    groups['486'] = [r for r in rows if r['cohort'] == '486_new_canonical_vector']
    groups['C_m;zero_zone_cuts'] = [r for r in admitted if seed_class(r) == 'C_m' and r['coverage']['zone_cuts'] == 0]
    groups['C_m;positive_zone_cuts'] = [r for r in admitted if seed_class(r) == 'C_m' and r['coverage']['zone_cuts'] > 0]
    groups['C_m;zero_zone_cuts;h=10m'] = [r for r in groups['C_m;zero_zone_cuts'] if r['geometry']['h_equals_10m']]
    statistics = {'scope': 'Saved fixed vectors; local seed support is not a full-frame or simulation premise certificate.',
                  'pointer_counts': {name: summarize(rs) for name, rs in groups.items()},
                  'unique_vectors': {'admitted': len(unique), 'duplicate_pointer_rows': len(admitted) - len(unique),
                                     'alias_groups': sum(len(v) > 1 for v in alias_groups.values()),
                                     'groups': {name: summarize([r for r in unique.values() if name == 'ALL' or seed_class(r) == name])
                                                for name in ('ALL', 'C_m', 'NOT_C_m')}},
                  'CUT_losses': {'pointer_rows': len(losses), 'unique_vectors': len({r['source_vector_digest'] for r in admitted if r.get('CUT_dead_states')}),
                                 'dead_states': sum(len(x['dead_states']) for x in losses), 'stop_occurrences': dict(all_stop_checks),
                                 'clean_loss_pointers': sum(x['geometry']['cross_support'] for x in losses)}}
    dump(ROOT / 'statistics.json', statistics)
    dump(ROOT / 'cut-loss-details.json.gz', {'scope': 'Every recorded CUT losing terminal state, all remaining targets, seed coordinates and replay birth provenance.', 'losses': losses})
    tsv(ROOT / 'host-outcomes.tsv.gz', list(host_rows[0]), host_rows)
    tsv(ROOT / 'nontrivial-hosts.tsv', list(host_rows[0]), [r for r in host_rows if r['nontrivial_FULL'] or r['nontrivial_CUT']])
    tsv(ROOT / 'clean-hosts.tsv', list(host_rows[0]), [r for r in host_rows if r['C_m'] == 'C_m'])
    tsv(ROOT / 'cap-index.tsv', ['uid', 'source_job', 'mode', 'status', 'raw_WIN', 'certified_WIN', 'ALL', 'cap_reason'], caps)
    tsv(ROOT / 'unadmitted.tsv', ['uid', 'C_m', 'status', 'reason'], [dict(r, C_m=seed_class(r)) for r in rows if r['status'] != 'ADMITTED'])
    loss_index = []
    for x in losses:
        stops = [s for d in x['dead_states'] for s in d['remaining']]
        loss_index.append({'uid': x['uid'], 'source_job': x['source_job'], 'C_m': 'C_m' if x['geometry']['cross_support'] else 'NOT_C_m',
                           'dead_states': len(x['dead_states']), 'stop_occurrences': len(stops),
                           'OFF_P': sum(s['owner_vs_native'] == 'OFF_P' for s in stops),
                           'NATIVE': sum(s['owner_vs_native'] == 'NATIVE' for s in stops),
                           'a_le_cW_all': all(s['a'] <= s['cW'] for s in stops),
                           'seed_sites': len(x['geometry']['seed_sites']), 'seed_below_h': x['geometry']['seed_below_h'],
                           'h_equals_10m': x['geometry']['h_equals_10m'], 'frozen_vector': x['source_vector'],
                           'vector_sha256': x['source_vector_sha256']})
    tsv(ROOT / 'loss-index.tsv', list(loss_index[0]), sorted(loss_index, key=lambda r: r['uid']))
    output_names = ['statistics.json', 'cut-loss-details.json.gz', 'host-outcomes.tsv.gz', 'nontrivial-hosts.tsv',
                    'clean-hosts.tsv', 'cap-index.tsv', 'unadmitted.tsv', 'loss-index.tsv']
    dump(ROOT / 'root-readback.json', {'status': 'PASS', 'method': 'Independent standard-library accounting; no simulation imported or rerun.',
                                     'script_path': str(Path(__file__).resolve()), 'script_sha256': sha(Path(__file__).read_bytes()), 'jobs': checks,
                                     'physical_sources_unchanged_across_three_runs': physics,
                                     'outputs': {name: {'bytes': (ROOT / name).stat().st_size, 'sha256': sha((ROOT / name).read_bytes())} for name in output_names}})
    print(json.dumps({'status': 'PASS', 'rows': len(rows), 'admitted': len(admitted), 'unique': len(unique),
                      'unchanged': {j: checks[str(j)].get('prior_rows_JSON_equal') for j in JOBS},
                      'CUT_losses': statistics['CUT_losses']}))


if __name__ == '__main__':
    main()
