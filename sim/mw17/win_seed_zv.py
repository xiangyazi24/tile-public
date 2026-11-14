"""Exact bounded maximal-fixed-own-word DAG; shared core owns every birth.

States identify positioned full tile types only. A first-discovery history is
kept as one provenance witness; history and processed-member sets do not enter
state identity. Saved complete local catalogs are consumed without new calls.
"""
import argparse
from collections import deque
import copy
import gzip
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


def source_pins():
    root = Path(__file__).resolve().parents[2]
    paths = sorted((root/'sim').rglob('*.py'))
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


BOOT = source_pins()
from . import cross_leaf_zs as C, hosts, ord2, shift4_zs, stop_graph_zt as G
from ..core import canonicalized, replay_literal
from ..results import snapshot


def imported_paths():
    root = Path(__file__).resolve().parents[2]
    paths = {str(Path(__file__).resolve().relative_to(root))}
    for name, module in tuple(sys.modules.items()):
        filename = getattr(module, '__file__', None)
        if filename and (name == 'sim' or name.startswith('sim.')):
            p = Path(filename).resolve()
            if p.suffix == '.py' and p.is_relative_to(root):
                paths.add(str(p.relative_to(root)))
    return sorted(paths)


def full(S, t):
    return tuple(S.types[t][d] for d in 'NESW')


def state_key(S, alpha):
    return tuple((p, full(S, t)) for p, t in sorted(alpha.items()))


def compatible(S, alpha, P):
    return G.compatible(S, alpha, P)


def unpack(raw, *, cut_at_own_conflict=False):
    """Admit the FULL fixed calls before deriving optional replay prefixes.

    CUT prefixes are replay words, not newly certified GOOD calls. The full
    original certificates and conflicts remain in the returned binding.
    """
    raw_497 = all(k in raw for k in ('model', 'census', 'calls'))
    if raw_497:
        model = raw['model']; census = raw['census']
        entries = [{'catalog_index': r['index'], 'certificate': r.get('certificate')} for r in raw['calls']]
        stored_frozen_calls = True
        S = C.system(model)
    else:
        result = raw['result']
        if 'maintained_measurement' in result:
            audit = result['maintained_measurement']['audit']
            if result['model'] != audit['model']:
                raise ValueError('duplicated model mismatch')
        else:
            audit = result.get('audit', result)
        model = audit['model']; catalog = audit['catalog']; census = catalog['census']
        entries = catalog['fixed_calls']
        stored_frozen_calls = audit.get('all_calls_frozen_before_replay')
        S = shift4_zs.system(model)
    if census['status'] != 'COMPLETE_LOCAL_H' or not stored_frozen_calls:
        raise ValueError('frozen complete local catalog and calls required')
    words = [hosts._word(r['path']) for r in census['words']]
    if not words or len({tuple((p, full(S, t)) for p, t in P) for P in words}) != len(words):
        raise ValueError('nonempty physically distinct complete domain required')
    if len(entries) != len(words) or {r['catalog_index'] for r in entries} != set(range(len(words))):
        raise ValueError('one call per full-domain member required')
    calls = {r['catalog_index']: r['certificate'] for r in entries}
    ps = canonicalized(S.physical_system); own = {}
    for i, P in enumerate(words):
        c = calls[i]
        if not c or not ord2.good(c):
            raise ValueError('non-GOOD/missing call at ' + str(i))
        if tuple((p, full(S, t)) for p, t in hosts._word(c['A'])) != tuple((p, full(S, t)) for p, t in P):
            raise ValueError('certificate native/domain mismatch at ' + str(i))
        E = hosts._word(c['E'])
        if len({p for p, t in E}) != len(E) or any(p[1] == S.h for p, t in E):
            raise ValueError('simple nowhere-h own word required')
        own[i] = C.first_conflict(S, E, P)
        if own[i] is None:
            raise ValueError('missing actual own conflict')
        replay = replay_literal(ps, E)
        if replay['stop'] is not None:
            raise ValueError('fixed own word is not seed-producible')
        if hosts.native_validation(S, P)['status'] != 'MATCH' or P[-1][0][1] != S.h or any(p[1] == S.h for p, t in P[:-1]):
            raise ValueError('native first-h domain mismatch')
    original_calls = copy.deepcopy(calls)
    if cut_at_own_conflict:
        calls = {i: dict(c, E=c['E'][:own[i]+1]) for i, c in calls.items()}
        if any(C.first_conflict(S, hosts._word(c['E']), words[i]) != own[i] for i, c in calls.items()):
            raise ValueError('derived prefix lost its original own conflict')
    return S, words, calls, own, {'model_id': model['id'], 'H_count': len(words),
        'census_status': census['status'], 'inherited_census_nodes': census['nodes'],
        'local_zone_cut_prefixes': census['zone_cut_prefixes'], 'model': model,
        'input_format': 'RAW_497_SAVED_CALLS' if raw_497 else 'COMPLETE_OLD_ROWS',
        'replay_mode': 'CUT_AT_c' if cut_at_own_conflict else 'FULL',
        'full_original_calls': original_calls, 'original_own_conflicts': dict(own),
        'call_status': 'Original FULL calls validated GOOD; CUT prefixes are derived replay words only',
        'scope': 'Exact inherited complete local H/calls; no new census, raw call or source-frame proof'}


def traverse(S, words, calls, own, *, states_cap=512, edges_cap=2048, seconds=8):
    start = time.process_time(); ps = canonicalized(S.physical_system)
    E = {i: hosts._word(c['E']) for i, c in calls.items()}
    footprint = {p for W in E.values() for p, t in W}
    alpha0 = dict(ps.seed)
    states = [{'alpha': alpha0, 'route': [], 'births': {p: {'kind': 'SEED', 'type': t} for p, t in alpha0.items()}}]
    ids = {state_key(S, alpha0): 0}; queue = deque([0]); edges = []; records = {}; cap_reason = None
    def phi(alpha):
        return (sum(compatible(S, alpha, P) for P in words), sum(p not in alpha for p in footprint))
    def stopped_owner(replay, births):
        stop = replay['stop']
        if not stop or stop['action'] != 'WRONG_OWNER': return None
        p = tuple(stop['position'])
        return dict(births[p], position=p, owner=stop['owner_type'], owner_fulltype=full(S, stop['owner_type']))
    while queue:
        if time.process_time()-start >= seconds:
            cap_reason = 'CPU_SECONDS'; break
        sid = queue.popleft(); state = states[sid]; alpha = state['alpha']; before = phi(alpha)
        candidates = [i for i, P in enumerate(words) if compatible(S, alpha, P)]
        row = {'id': sid, 'Phi': before, 'assembly': [[p[0], p[1], t, full(S, t)] for p, t in sorted(alpha.items())],
               'canonical_route': state['route'], 'compatible_members': candidates, 'READY_members': [],
               'attempts': [], 'outgoing_edges': [], 'expanded': True}
        for i in candidates:
            if time.process_time()-start >= seconds:
                cap_reason = 'CPU_SECONDS'; row['expanded'] = False; break
            ready = G.readiness(S, alpha, words[i], E[i], own[i])
            if ready['ready']: row['READY_members'].append(i)
            replay = replay_literal(ps, E[i], initial=alpha)
            if replay['stop'] and replay['stop']['action'] != 'WRONG_OWNER':
                raise ValueError('invalid maximal own-word replay')
            grows = [e for e in replay['events'] if e['action'] == 'GROW']
            attempt = {'member': i, 'leaf': calls[i]['leaf'], 'cP': own[i], 'READY': ready,
                       'fresh_births': len(grows), 'retained_length': len(replay['retained_word']),
                       'stop': replay['stop'], 'stop_owner_birth': stopped_owner(replay, state['births']),
                       'native_compatible_after': compatible(S, replay['assembly'], words[i])}
            row['attempts'].append(attempt)
            if not grows: continue
            after = phi(replay['assembly'])
            if not after < before: raise ValueError('Phi did not strictly decrease')
            if i in state['route']: raise ValueError('member productive twice')
            if len(edges) >= edges_cap:
                cap_reason = 'EDGES'; row['expanded'] = False; break
            key = state_key(S, replay['assembly']); child = ids.get(key)
            if child is None:
                if len(states) >= states_cap:
                    cap_reason = 'STATES'; row['expanded'] = False; break
                births = dict(state['births'])
                for e in grows:
                    births[tuple(e['position'])] = {'kind': 'REPLAY', 'stage': len(state['route']), 'member': i,
                        'leaf': calls[i]['leaf'], 'own_index': e['index'], 'type': e['requested_type'],
                        'birth_ordinal': len(births)-len(ps.seed)}
                child = len(states); ids[key] = child
                states.append({'alpha': replay['assembly'], 'route': state['route']+[i], 'births': births}); queue.append(child)
            repeated = replay_literal(ps, E[i], initial=replay['assembly'])
            if any(e['action'] == 'GROW' for e in repeated['events']):
                raise ValueError('own replay grew again at its child')
            edge = {'id': len(edges), 'from': sid, 'to': child, **attempt, 'Phi_before': before, 'Phi_after': after,
                    'born_tiles': [{'own_index': e['index'], 'position': e['position'], 'type': e['requested_type']} for e in grows],
                    'replay_at_child_fresh_births': 0}
            row['outgoing_edges'].append(len(edges)); edges.append(edge)
        records[sid] = row
        if cap_reason: break
    complete = not queue and cap_reason is None
    # Missing/unexpanded rows remain UNKNOWN; never infer losing from a cap.
    win = {}; winning_route = {}
    for sid in sorted(range(len(states)), key=lambda j: phi(states[j]['alpha'])):
        m, v = phi(states[sid]['alpha']); row = records.get(sid)
        if m == 0:
            win[sid] = True; winning_route[sid] = []; continue
        targets = [] if row is None else [edges[e]['to'] for e in row['outgoing_edges']]
        good = next((e for e in ([] if row is None else row['outgoing_edges']) if win.get(edges[e]['to']) is True), None)
        if good is not None:
            win[sid] = True; winning_route[sid] = [edges[good]['member']]+winning_route[edges[good]['to']]
        else:
            win[sid] = False if row and row['expanded'] and all(win.get(t) is False for t in targets) else 'UNKNOWN'
    dead = []
    for sid, row in records.items():
        row['WIN'] = win[sid]
        if row['expanded'] and row['Phi'][0] > 0 and not row['outgoing_edges']:
            dated = [a for a in row['attempts'] if a['stop_owner_birth'] and a['stop_owner_birth']['kind'] == 'REPLAY']
            latest = max(((a['stop_owner_birth']['stage'], a['stop_owner_birth']['own_index']) for a in dated), default=None)
            choices = [a['member'] for a in dated if (a['stop_owner_birth']['stage'], a['stop_owner_birth']['own_index']) == latest]
            dead.append({'state': sid, 'route': row['canonical_route'], 'Phi': row['Phi'],
                         'compatible_members': row['compatible_members'], 'READY_members': row['READY_members'],
                         'attempts': row['attempts'], 'latest_first_stop_birth': latest,
                         'latest_birth_heuristic_choices': choices,
                         'heuristic_choice_fresh_births': {str(a['member']): a['fresh_births'] for a in dated if a['member'] in choices},
                         'history_scope': 'Canonical first-discovery witness only; physical state identity excludes birth history'})
    # Check persistence for every member used on ANY route to each descendant;
    # these auxiliary route unions still do not enter physical state identity.
    used_possible = {i: set() for i in range(len(states))}; longest = {0: 0}
    for sid in sorted(range(len(states)), key=lambda j: phi(states[j]['alpha']), reverse=True):
        for edge_id in records.get(sid, {}).get('outgoing_edges', []):
            e = edges[edge_id]; target = e['to']
            if e['member'] in used_possible[sid]: raise ValueError('member productive twice on some graph route')
            used_possible[target].update(used_possible[sid] | {e['member']})
            longest[target] = max(longest.get(target, 0), longest.get(sid, 0)+1)
    if max(longest.values()) > len(words): raise ValueError('productive path exceeded member count')
    descendant_checks = 0
    for sid, state in enumerate(states):
        for i in sorted(used_possible[sid]):
            if time.process_time()-start >= seconds:
                cap_reason = cap_reason or 'PERSISTENCE_CPU_SECONDS'; complete = False; break
            replay = replay_literal(ps, E[i], initial=state['alpha'])
            if any(e['action'] == 'GROW' for e in replay['events']): raise ValueError('replay persistence failed in descendant')
            descendant_checks += 1
        if cap_reason == 'PERSISTENCE_CPU_SECONDS': break
    return {'status': 'COMPLETE_EXACT_OWN_WORD_DAG' if complete else 'UNKNOWN_CAP', 'cap_reason': cap_reason,
            'states': [records.get(i, {'id': i, 'Phi': phi(s['alpha']), 'canonical_route': s['route'],
                                     'assembly': [[p[0],p[1],t,full(S,t)] for p,t in sorted(s['alpha'].items())],
                                     'expanded': False, 'WIN': win[i]}) for i, s in enumerate(states)],
            'edges': edges, 'state_count': len(states), 'edge_count': len(edges),
            'pending_queue': len(queue), 'dead_states': dead, 'winning_state_ids': [i for i, w in win.items() if w is True],
            'losing_state_ids': [i for i, w in win.items() if w is False], 'WIN_seed': win[0],
            'winning_route_from_seed': winning_route.get(0), 'losing_routes_from_seed': [d['route'] for d in dead],
            'every_maximal_branch_wins': False if dead else True if complete else 'UNKNOWN',
            'measure': 'Phi=(number compatible natives, vacant sites in union of fixed E footprints)',
            'physical_state_identity': 'position and full NESW type only; no route/processed/birth data',
            'all_route_descendant_persistence_checks': descendant_checks,
            'per_edge_child_persistence_checks': len(edges), 'productive_schedule_member_bound': len(words),
            'observed_longest_productive_path': max(longest.values()),
            'caps': {'states': states_cap, 'edges': edges_cap, 'CPU_seconds': seconds},
            'CPU_seconds_used': time.process_time()-start,
            'scope': 'Exact fixed local own-word scheduler only; no global physical-blocker or source-frame conclusion'}


def main():
    p = argparse.ArgumentParser(); p.add_argument('--input', type=Path, required=True)
    p.add_argument('--input-sha256', required=True); p.add_argument('--out', type=Path, required=True)
    p.add_argument('--cut-at-own-conflict', action='store_true')
    args = p.parse_args()
    if args.out.exists(): raise FileExistsError(args.out)
    resource.setrlimit(resource.RLIMIT_CPU, (30, 31)); signal.alarm(50)
    data = args.input.read_bytes()
    if hashlib.sha256(data).hexdigest() != args.input_sha256: raise ValueError('input hash mismatch')
    decoded = gzip.decompress(data) if args.input.suffix == '.gz' else data
    before = source_pins(); raw = json.loads(decoded); S, words, calls, own, binding = unpack(raw, cut_at_own_conflict=args.cut_at_own_conflict)
    out = {'status': 'UNKNOWN_IN_PROGRESS', 'input': str(args.input), 'input_sha256': args.input_sha256,
           'decoded_sha256': hashlib.sha256(decoded).hexdigest(), 'binding': binding,
           'source_commit': subprocess.check_output(['git','rev-parse','HEAD'], text=True).strip()}
    args.out.parent.mkdir(parents=True, exist_ok=True); args.out.write_text(json.dumps(snapshot(out)))
    out['result'] = traverse(S, words, calls, own)
    paths = imported_paths(); after = source_pins()
    out.update(source_before_import={p: BOOT[p] for p in paths}, source_before={p: before[p] for p in paths}, source_after={p: after[p] for p in paths})
    out['source_stable'] = out['source_before_import'] == out['source_before'] == out['source_after']
    out['status'] = 'MEASURED' if out['source_stable'] else 'UNKNOWN_SOURCE_CHANGED'
    args.out.write_text(json.dumps(snapshot(out), separators=(',',':')))
    return 0 if out['source_stable'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
