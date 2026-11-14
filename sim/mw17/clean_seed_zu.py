"""Bounded clean-seed realization observers; all physics stays in shared core.

497 changes only the supplied seed to its original anchor. 473 reads the exact
existing fixture and reuses its maintained complete-old-row measurement.
Neither experiment supplies the representation map or calibrated source zone.
"""
import argparse
from collections import Counter
import copy
import gzip
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = 'sim.mw17'


def all_source_pins():
    root = Path(__file__).resolve().parents[2]
    names = subprocess.check_output(['rg', '--files', 'sim', '-g', '*.py'], cwd=root, text=True).splitlines()
    return {n: hashlib.sha256((root / n).read_bytes()).hexdigest() for n in names}


BOOT = all_source_pins()
from . import cross_leaf_zs as C, actual_history as AH, engine, hosts, history, ord2
from . import isolated_late_host as I
from ..core import replay_literal, seed_audit
from ..results import snapshot


def imported_paths():
    root = Path(__file__).resolve().parents[2]
    paths = {str(Path(__file__).resolve().relative_to(root))}
    for name, module in tuple(sys.modules.items()):
        filename = getattr(module, '__file__', None)
        if filename and (name == 'sim' or name.startswith('sim.')):
            path = Path(filename).resolve()
            if path.is_relative_to(root) and path.suffix == '.py':
                paths.add(str(path.relative_to(root)))
    return sorted(paths)


def anchor_only(model, anchor=(-3, 2)):
    """Preserve every inventory row and all fixed data; replace only seed list."""
    selected = [row for row in model['seed'] if tuple(row[:2]) == anchor]
    if len(selected) != 1:
        raise ValueError('unique old anchor required')
    out = copy.deepcopy(model)
    out['seed'] = copy.deepcopy(selected)
    assert {k: v for k, v in out.items() if k != 'seed'} == {k: v for k, v in model.items() if k != 'seed'}
    return out


def seed_geometry(model):
    m = model['m']
    cross = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
    return {'m': m, 'h': model['h'], 'h_equals_10m': model['h'] == 10*m,
            'seed_sites': len(model['seed']), 'seed_max_y': max(y for x, y, t in model['seed']),
            'outside_clean_cross': [row for row in model['seed'] if (row[0]//m, row[1]//m) not in cross]}


CONNECTOR = [(3, -1), (2, -1), (1, -1), (0, -1), (-1, -1), (-2, -1), (-2, 0), (-2, 1)]


def forced_prefix_497(original):
    """Private produced wall/connector before F; translate anchor into origin block.

    All old ranks and rows are preserved except the three explicitly authorized
    faces: disable Z.E, enable SB25.W, enable F.S. Calls are recomputed later.
    """
    model = anchor_only(original); table = model['table_NESW']
    g = table['Z'][1]
    occurrences = [(t, d) for t, row in table.items() for d, x in enumerate(row) if x == g]
    if g is None or set(occurrences) != {('Z', 1), ('F', 3)}:
        raise ValueError('original root glue must occur only on Z.E and F.W')
    if table['SB25'][3] is not None or table['F'][2] is not None:
        raise ValueError('connector seams must initially be blank')
    old_seed = hosts._word(original['seed'])
    wall = [node for node in old_seed if node[0] != (-3, 2)]
    if len(wall) != 26 or wall[-1] != ((4, -1), 'SB25'):
        raise ValueError('fixed 26-tile original wall required')
    names = ['ZUConnector%02d' % i for i in range(8)]
    if any(t in table for t in names): raise ValueError('connector type name collision')
    for t in names: table[t] = [None] * 4
    old_rank = dict(model['rank']); rank = max(old_rank.values()) + 1
    for i, t in enumerate(names): model['rank'][t] = rank + i
    used = {g for row in table.values() for g in row if g is not None}
    glues = ['ZUPrivate%02d' % i for i in range(9)]
    if any(g in used for g in glues): raise ValueError('connector glue name collision')
    connector = list(zip(CONNECTOR, names)); seam = [wall[-1]] + connector + [((-2, 2), 'F')]
    table['Z'][1] = None
    for i, ((p, t), (q, u)) in enumerate(zip(seam, seam[1:])):
        d = engine.heading(p, q); od = engine.OPP[d]
        a, b = 'NESW'.index(d), 'NESW'.index(od)
        if table[t][a] is not None or table[u][b] is not None:
            raise ValueError('private connector overwrites an occupied face')
        table[t][a] = glues[i]; table[u][b] = glues[i]
    prefix = wall + connector
    def prefixed_shifted(raw):
        word = hosts._word(raw)
        if not word or word[0] != ((-2, 2), 'F'): raise ValueError('every old word must start at F')
        return [[p[0]+3, p[1], t] for p, t in prefix + word]
    model['paths'] = {n: prefixed_shifted(w) for n, w in original['paths'].items()}
    model['code_exception_words'] = [prefixed_shifted(w) for w in original.get('code_exception_words', [])]
    model['seed'] = [[x+3, y, t] for x, y, t in model['seed']]
    model['ell2'] += 6
    if model['zone'].get('kind') != 'box': raise ValueError('fixed local box required')
    model['zone']['box'][0] += 3; model['zone']['box'][1] += 3
    model['designated_pairs'] = {}
    model['K'] = len({tuple(row) for row in table.values()})
    model['id'] = '500-497-forced-private-prefix'
    model['provenance'] = {'original_id': original['id'], 'transformation': 'root-approved forced private prefix; all calls recomputed'}
    model['design'] = {'untranslated_anchor': [-3, 2], 'untranslated_wall': [[p[0], p[1], t] for p, t in wall],
                       'untranslated_connector': [[p[0], p[1], t] for p, t in connector], 'translation': [3, 0],
                       'old_root_glue': g, 'disabled_face': 'Z.E', 'new_faces': ['SB25.W', 'F.S'],
                       'prefix_tiles': len(prefix), 'original_K': original['K'], 'new_private_glues': glues,
                       'old_ranks_unchanged': all(model['rank'][t] == r for t, r in old_rank.items()),
                       'scope': 'Clean seed/origin block and produced prefix only; calibrated ell/zone/simulation unpaid'}
    return model


def companion_check(S, baseline, index):
    """Use current named full rows and independently validate every birth.

    Compiler glue labels are local names. Name alignment is exposed explicitly,
    and current-row positivity is checked by the shared engine and core replay.
    """
    P = hosts._word(baseline['census']['words'][index]['path'])
    missing = sorted({t for p, t in P} - set(S.types))
    if missing:
        return {'baseline_index': index, 'status': 'MISSING_CURRENT_TYPES', 'missing': missing}
    labels = {}; inconsistent = []
    for t in sorted({t for p, t in P}):
        for d, old in zip('NESW', baseline['model']['table_NESW'][t]):
            new = S.types[t][d]
            if old in labels and labels[old] != new:
                inconsistent.append({'type': t, 'side': d, 'old': old, 'new': new, 'prior_new': labels[old]})
            labels[old] = new
    replay = replay_literal(S.physical_system, P)
    native = hosts.native_validation(S, P)
    first_h = P[-1][0][1] == S.h and all(p[1] != S.h for p, t in P[:-1])
    return {'baseline_index': index, 'path': P, 'type_alignment': 'same named tile; full current row retained',
            'compiler_label_map': labels, 'compiler_label_inconsistencies': inconsistent,
            'current_full_rows': {t: S.types[t] for t in sorted({t for p, t in P})},
            'native': native, 'first_h': first_h, 'all_in_zone': all(S.inbox(p) for p, t in P),
            'replay': replay, 'status': 'POSITIVE_FIRST_H' if replay['stop'] is None and first_h and native['status'] == 'MATCH' else 'FIRST_FAILURE'}


def observe_497(raw, baseline, checkpoint=lambda out: None):
    original = raw['model']; model = anchor_only(original); S = C.system(model)
    old_seed = hosts._word(original['seed']); wall = [node for node in old_seed if node[0] not in S.seed]
    production = replay_literal(S.physical_system, wall)
    out = {'model': model, 'seed_mutation_only': True, 'geometry': seed_geometry(model),
           'all_old_seed_types_retained': all(t in model['table_NESW'] for p, t in old_seed),
           'seed_audit': seed_audit(S.physical_system), 'old_seed_production': production,
           'old_seed_exactly_reproduced': production['stop'] is None and production['assembly'] == dict(old_seed),
           'companions': [companion_check(S, baseline, i) for i in (0, 11)],
           'scope': 'LOCAL conversion only; clean seed support and h calibration do not supply ell/zone/simulation'}
    census = AH.local_first_height(S, node_cap=10000, seconds=1, max_words=200)
    out['census'] = census; out['calls'] = []
    checkpoint(out)
    if census['status'] != 'COMPLETE_LOCAL_H':
        out['status'] = 'UNKNOWN_CENSUS_CAP'; return out
    D = tuple(row['path'] for row in census['words'])
    for i, P in enumerate(D):
        pairs = engine.rep_pairs(S, P, S.m)[0]
        row = {'index': i, 'REP_count': len(pairs), 'certificate': None, 'classification': 'NO_REP'}
        if pairs:
            pair = min(pairs, key=lambda p: (p['j'], p['i']))
            cert, bound = history.lemma_510_bounded(S, D, P, pair, bounds=(60,))
            row.update(pair=pair, certificate=cert, period_bound=bound, classification=hosts.classify_call(cert), GOOD=ord2.good(cert))
        out['calls'].append(row)
        checkpoint(out)
    out['call_counts'] = dict(Counter(r['classification'] for r in out['calls']))
    out['all_calls_GOOD'] = bool(D) and all(r.get('GOOD', False) for r in out['calls'])
    out['companion_catalog_indices'] = {str(c['baseline_index']): [i for i, P in enumerate(D) if AH.physical_key(S, P) == AH.physical_key(S, hosts._word(c['path']))] for c in out['companions'] if 'path' in c}
    out['status'] = ('UNKNOWN_ZONE_CUTS' if census['zone_cut_prefixes'] else
                     'UNKNOWN_CALL_ESCAPE_OR_CAP' if any(r['classification'].startswith(('ESCAPE', 'CAPPED')) for r in out['calls']) else
                     'CALL_DOMAIN_FAILED_NO_REP' if any(r['classification'] == 'NO_REP' for r in out['calls']) else
                     'MEASURED_LOCAL_COMPLETE_H')
    return out


def observe_forced_497(raw, checkpoint=lambda out: None):
    model = forced_prefix_497(raw['model'])
    S = C.system(model)
    prefix = hosts._word(next(iter(model['paths'].values())))[:34]
    prefix_replay = replay_literal(S.physical_system, prefix)
    # C.probe uses this model's installed code-exception rule as well as the
    # shared all-root census and FIRST(j,i) canonical calls (30000/200/1s caps).
    native = {n: hosts.native_validation(S, hosts._word(w)) for n, w in model['paths'].items()}
    if any(r['status'] != 'MATCH' for r in native.values()):
        return {'model': model, 'geometry': seed_geometry(model), 'native': native,
                'status': 'REJECTED_CONSTRUCTED_NATIVE_WORD'}
    out = {'model': model, 'geometry': seed_geometry(model), 'seed_audit': seed_audit(S.physical_system),
           'seed_roots': list(S.seed_starts()), 'forced_prefix_replay': prefix_replay, 'native': native,
           'named_selected_ell': {n: engine.ell_glue(hosts._word(w), S.ell2) for n, w in model['paths'].items()},
           'code_exception_policy': 'Inherited fixed code-exception words, each prefixed and translated along with its original; no old calls designated.',
           'scope': 'Independent forced-prefix variant; no inherited fixed calls or full-source frame claim'}
    catalog = C.probe(model, checkpoint=lambda cat: checkpoint(dict(out, catalog=cat, status='UNKNOWN_PARTIAL_FIXED_CALLS')))
    out['catalog'] = catalog
    checkpoint(out)
    from . import closure
    description = {'name': model['id'], 'types': model['table_NESW'], 'rank': model['rank'],
                   'seed': {str(x)+','+str(y): t for x, y, t in model['seed']},
                   'm': model['m'], 'h': model['h'], 'ell2': model['ell2'], 'zone': model['zone']}
    out['bounded_whole_assembly_closure'] = closure.enumerate_productions(
        description, states_cap=256, edges_cap=512, tiles_cap=400, seconds=.5,
        validation_seconds=.5, require_frame=False)
    calls = catalog.get('calls', [])
    if catalog.get('census', {}).get('status') != 'COMPLETE_LOCAL_H':
        out['status'] = 'UNKNOWN_CENSUS_OR_NATIVE'; return out
    out['all_calls_GOOD'] = bool(calls) and len(calls) == len(catalog['census']['words']) and all(c.get('certificate') and ord2.good(c['certificate']) for c in calls)
    if not out['all_calls_GOOD']:
        out['status'] = 'FIXED_CALL_DOMAIN_FAILED'
        out['first_non_GOOD'] = next((c for c in calls if not c.get('certificate') or not ord2.good(c['certificate'])), None)
        if out['first_non_GOOD'] is not None:
            i = out['first_non_GOOD']['index']
            P = hosts._word(catalog['census']['words'][i]['path'])
            out['first_non_GOOD_selected_ell'] = engine.ell_glue(P, S.ell2)
        return out
    if catalog['census']['zone_cut_prefixes']:
        out['status'] = 'UNKNOWN_ZONE_CUTS'; return out
    # The graph observer consumes this exact newly computed full domain/call set.
    from . import stop_graph_zt
    graph_input = {'model': model, 'census': catalog['census'], 'calls': calls}
    leaves = {c['certificate']['leaf'] for c in calls}
    if {'P4', 'P9'} <= leaves:
        out['graph_READY'] = stop_graph_zt.audit(graph_input)
    else:
        words = [hosts._word(w['path']) for w in catalog['census']['words']]
        out['graph_only'] = stop_graph_zt.potential_graph(S, words, {c['index']: c['certificate'] for c in calls})
        out['graph_READY_status'] = 'NOT_APPLICABLE_MISSING_P4_OR_P9'
        out['new_leaf_counts'] = dict(Counter(c['certificate']['leaf'] for c in calls))
    out['leaf_chronology'] = C.leaf_chronology(S, tuple(w['path'] for w in catalog['census']['words']),
                                            calls)
    out['status'] = 'MEASURED_NEW_ALL_GOOD_LOCAL_CALLS'
    return out


I3_CAPS = {'nodes': 10000, 'census_seconds': 1, 'words': 100, 'call_seconds': 5,
           'phase_seconds': 5, 'ledger_search_seconds': .5, 'ledger_search_nodes': 5000}


def produced_walls(model, measured):
    """Bind every named wall tile to its O/P word and actual old retained birth."""
    S = C.system(model)
    audit = measured.get('audit', {}); catalog = audit.get('catalog', {})
    chron = audit.get('chronologies', {}).get('ledger_SKIP', {})
    old = next((s for s in chron.get('steps', []) if s.get('action') == 'REPLAY' and 'O' in s.get('named_words', [])), None)
    if old is None:
        return {'status': 'UNKNOWN_OLD_STAGE_NOT_REACHED'}
    call = next(c for c in catalog['fixed_calls'] if c['catalog_index'] == old['catalog_index'])
    E = hosts._word(call['certificate']['E']); F = hosts._word(old['retained_word'])
    alpha = dict(S.seed)
    by_index = {c['catalog_index']: c for c in catalog['fixed_calls']}
    replay = None
    for step in chron['steps']:
        if step['action'] != 'REPLAY':
            continue
        requests = hosts._word(by_index[step['catalog_index']]['certificate']['E'])
        candidate = replay_literal(S.physical_system, requests, initial=alpha)
        if step is old:
            replay = candidate
            break
        alpha = candidate['assembly']
    assert replay is not None
    if AH.physical_key(S, F) != AH.physical_key(S, replay['retained_word']):
        raise ValueError('old retained replay provenance differs from actual chronology')
    events = replay['events']; rows = []
    for name, word in model['paths'].items():
        for index, (p, t) in enumerate(hosts._word(word)):
            if not t.startswith(('Block', 'Wall', 'Hook')):
                continue
            hits = [i for i, node in enumerate(E) if node == (p, t)]
            retained = [i for i, node in enumerate(F) if node == (p, t)]
            born = [e['index'] for e in events if e['action'] == 'GROW' and tuple(e['position']) == p and e['requested_type'] == t]
            rows.append({'native_name': name, 'native_index': index, 'position': p, 'type': t,
                         'old_E_indices': hits, 'old_retained_indices': retained, 'actual_birth_indices': born,
                         'seed_position': p in S.seed})
    return {'status': 'MEASURED_ACTUAL_OLD_REPLAY', 'old_rank': old['rank'], 'old_replay_stop': replay['stop'],
            'all_listed_walls_produced': all(r['actual_birth_indices'] and not r['seed_position'] for r in rows), 'rows': rows}


def observe_473(model, checkpoint=lambda out: None):
    result = I.measure(model, caps=I3_CAPS, checkpoint=checkpoint)
    return {'model': model, 'geometry': seed_geometry(model), 'maintained_measurement': result,
            'produced_walls': produced_walls(model, result),
            'scope': 'Exact existing clean-seed local fixture; ell/zone/simulation source premises remain unpaid'}


def pinned_json(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('input hash mismatch: ' + str(path))
    raw = gzip.decompress(data) if path.suffix == '.gz' else data
    return json.loads(raw), {'path': str(path), 'sha256': expected, 'decoded_sha256': hashlib.sha256(raw).hexdigest()}


def main():
    p = argparse.ArgumentParser(); p.add_argument('--task', choices=('497', '497-forced', '473'), required=True)
    p.add_argument('--input', type=Path, required=True); p.add_argument('--input-sha256', required=True)
    p.add_argument('--baseline', type=Path); p.add_argument('--baseline-sha256'); p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    if args.out.exists(): raise FileExistsError(args.out)
    resource.setrlimit(resource.RLIMIT_CPU, (30, 31)); signal.alarm(50)
    before = all_source_pins(); raw, binding = pinned_json(args.input, args.input_sha256)
    out = {'status': 'UNKNOWN_IN_PROGRESS', 'input': binding,
           'source_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(out))
    def checkpoint(partial):
        args.out.write_text(json.dumps(snapshot(dict(out, result=partial, status='UNKNOWN_PARTIAL_CHECKPOINT')), separators=(',', ':')))
    if args.task == '497':
        baseline, bp = pinned_json(args.baseline, args.baseline_sha256); out['baseline'] = bp
        result = observe_497(raw, baseline, checkpoint=checkpoint)
    elif args.task == '497-forced':
        result = observe_forced_497(raw, checkpoint=checkpoint)
    else:
        result = observe_473(raw, checkpoint=checkpoint)
    paths = imported_paths(); after = all_source_pins()
    out.update(result=result, source_before_import={p: BOOT[p] for p in paths},
               source_before={p: before[p] for p in paths}, source_after={p: after[p] for p in paths})
    out['source_stable'] = out['source_before_import'] == out['source_before'] == out['source_after']
    out['status'] = 'MEASURED' if out['source_stable'] else 'UNKNOWN_SOURCE_CHANGED'
    args.out.write_text(json.dumps(snapshot(out), separators=(',', ':')))
    return 0 if out['source_stable'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
