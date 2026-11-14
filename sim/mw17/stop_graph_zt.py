"""Potential-stop graph and global READY schedules on frozen fixed-call data.

This is a saved-data observer: it never enumerates words or invokes Lemma 5.10.
Complete first-height domains do not pay frame or simulation obligations.
"""
import argparse
from collections import Counter, deque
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


def source_pins(paths=None):
    root = Path(__file__).resolve().parents[2]
    if paths is None:
        paths = subprocess.check_output(['rg', '--files', 'sim', '-g', '*.py'], cwd=root, text=True).splitlines()
    return {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in sorted(paths)}


BEFORE_IMPORT = source_pins()
from . import cross_leaf_zs as C, engine, hosts, ord2
from ..core import replay_literal


def imported_source_paths():
    root = Path(__file__).resolve().parents[2]
    paths = {str(Path(__file__).resolve().relative_to(root))}
    for name, module in tuple(sys.modules.items()):
        filename = getattr(module, "__file__", None)
        if (name == "sim" or name.startswith("sim.")) and filename:
            path = Path(filename).resolve()
            if path.suffix == ".py" and path.is_relative_to(root):
                paths.add(str(path.relative_to(root)))
    return sorted(paths)


IMPORTED_PATHS = imported_source_paths()
BEFORE_IMPORT = {p: BEFORE_IMPORT[p] for p in IMPORTED_PATHS}


def compatible(S, alpha, P):
    return all(p not in alpha or C.equal_type(S, alpha[p], t) for p, t in P)


def graph_structure(n, edges):
    """Literal edge direction is W -> P; admissible order requires P before W."""
    adjacency = {i: [] for i in range(n)}
    for w, p in edges:
        adjacency[w].append(p)
    for row in adjacency.values():
        row.sort()
    # Tiny all-start BFS also returns a shortest actual directed cycle.
    shortest = None
    reach = {}
    for start in range(n):
        paths = {start: [start]}; queue = deque([start])
        while queue:
            w = queue.popleft()
            for p in adjacency[w]:
                if p == start:
                    cycle = paths[w] + [start]
                    if shortest is None or (len(cycle), cycle) < (len(shortest), shortest):
                        shortest = cycle
                if p not in paths:
                    paths[p] = paths[w] + [p]; queue.append(p)
        reach[start] = set(paths)
    remaining = set(range(n)); scc = []
    while remaining:
        a = min(remaining)
        component = sorted(x for x in remaining if x in reach[a] and a in reach[x])
        scc.append(component); remaining.difference_update(component)
    indegree = Counter(p for w, p in edges)
    ready = sorted(i for i in range(n) if not indegree[i]); topo = []
    while ready:
        w = ready.pop(0); topo.append(w)
        for p in adjacency[w]:
            indegree[p] -= 1
            if indegree[p] == 0:
                ready.append(p); ready.sort()
    dag = len(topo) == n
    return {'SCCs': scc, 'shortest_directed_cycle': shortest, 'DAG': dag,
            'topological_order': topo if dag else None,
            'reverse_topological_order': list(reversed(topo)) if dag else None}


def order_constraints(order, edges):
    position = {v: i for i, v in enumerate(order)}
    violations = [{'W': w, 'P': p, 'W_position': position[w], 'P_position': position[p]}
                  for w, p in edges if position[p] >= position[w]]
    return {'reverse_topological_constraints_satisfied': not violations,
            'violating_edge_count': len(violations), 'violating_edges': violations}


def potential_graph(S, words, calls):
    E = {i: hosts._word(c['E']) for i, c in calls.items()}
    own = {i: C.first_conflict(S, E[i], P) for i, P in enumerate(words)}
    if any(c is None for c in own.values()):
        raise ValueError('every stored word must have a fulltype own conflict')
    owners = {i: {p: (a, t) for a, (p, t) in enumerate(W)} for i, W in E.items()}
    edges = []
    for wi in range(len(words)):
        for pi, P in enumerate(words):
            native = {p: (a, t) for a, (p, t) in enumerate(P)}; witnesses = []
            for b, (p, request) in enumerate(E[pi][:own[pi] + 1]):
                if p not in owners[wi]:
                    continue
                a, owner = owners[wi][p]
                if C.equal_type(S, owner, request):
                    continue
                on = native.get(p)
                if on is not None and not C.equal_type(S, owner, on[1]):
                    continue
                witnesses.append({'a': a, 'b': b, 'position': p,
                    'owner': owner, 'owner_fulltype': S.types[owner],
                    'request': request, 'request_fulltype': S.types[request],
                    'cP': own[pi], 'cW': own[wi], 'kP': calls[pi]['k'], 'kW': calls[wi]['k'],
                    'native_P_index': None if on is None else on[0],
                    'branch': 'OFF_NATIVE_P' if on is None else 'NATIVE_P_EQUAL_OWNER'})
            if witnesses:
                edges.append({'W': wi, 'P': pi, 'W_leaf': calls[wi]['leaf'],
                    'P_leaf': calls[pi]['leaf'], 'witness_count': len(witnesses),
                    'first_witness': witnesses[0], 'witnesses': witnesses})
    pairs = [(e['W'], e['P']) for e in edges]
    return {'edge_definition': 'W->P requires P before W in a static-separator order',
            'vertex_count': len(words), 'edge_count': len(edges),
            'witness_count': sum(e['witness_count'] for e in edges),
            'leaf_edge_counts': dict(Counter(e['W_leaf'] + '->' + e['P_leaf'] for e in edges)),
            'edges': edges, 'own_conflicts': own, **graph_structure(len(words), pairs)}


def readiness(S, alpha, P, E, c):
    if not compatible(S, alpha, P):
        return {'ready': True, 'reason': 'NATIVE_ALREADY_BLOCKED'}
    for b, (p, t) in enumerate(E[:c + 1]):
        if p in alpha and not C.equal_type(S, alpha[p], t):
            return {'ready': False, 'reason': 'WRONG_OWNER_THROUGH_OWN_CONFLICT',
                    'b': b, 'cP': c, 'position': p, 'owner': alpha[p], 'request': t}
    return {'ready': True, 'reason': 'NO_WRONG_OWNER_THROUGH_OWN_CONFLICT', 'cP': c}


def ready_schedule(S, words, calls, printed, own, first=None):
    alpha = dict(S.physical_system.seed); unprocessed = set(range(len(words)))
    processed = []; steps = []; owners = {p: {'kind': 'SEED', 'type': t} for p, t in alpha.items()}
    while unprocessed:
        ready = {i: readiness(S, alpha, words[i], hosts._word(calls[i]['E']), own[i])
                 for i in printed if i in unprocessed}
        choices = [i for i in printed if i in ready and ready[i]['ready']]
        if not choices:
            return {'status': 'READY_DEADLOCK', 'steps': steps,
                    'unprocessed': sorted(unprocessed), 'readiness': ready,
                    'assembly': [[p[0], p[1], t] for p, t in sorted(alpha.items())],
                    'all_processed_blocked': all(not compatible(S, alpha, words[i]) for i in processed)}
        chosen = first if not steps and first in choices else choices[0]
        row = {'index': chosen, 'leaf': calls[chosen]['leaf'], 'ready_indices': choices,
               'readiness': ready[chosen], 'all_prior_processed_blocked':
               all(not compatible(S, alpha, words[i]) for i in processed)}
        if ready[chosen]['reason'] == 'NATIVE_ALREADY_BLOCKED':
            row['action'] = 'SKIP_BLOCKED'
        else:
            replay = replay_literal(S.physical_system, hosts._word(calls[chosen]['E']), initial=alpha)
            row.update(action='REPLAY', stop=replay['stop'], retained_word=replay['retained_word'],
                       fresh_births=sum(e['action'] == 'GROW' for e in replay['events']))
            if replay['stop'] and tuple(replay['stop']['position']) in owners:
                row['stop_owner'] = owners[tuple(replay['stop']['position'])]
            for event in replay['events']:
                if event['action'] == 'GROW':
                    owners[event['position']] = {'kind': 'REPLAY', 'processed_step': len(steps),
                        'index': chosen, 'leaf': calls[chosen]['leaf'], 'a': event['index'],
                        'type': event['requested_type']}
            alpha = replay['assembly']
            if compatible(S, alpha, words[chosen]):
                return {'status': 'UNKNOWN_READY_REPLAY_DID_NOT_BLOCK_NATIVE', 'steps': steps + [row]}
        unprocessed.remove(chosen); processed.append(chosen)
        row['all_processed_blocked_after'] = all(not compatible(S, alpha, words[i]) for i in processed)
        steps.append(row)
    return {'status': 'ALL_H_BLOCKED', 'steps': steps, 'all_processed_blocked': True}


def explore_ready(S, words, calls, printed, own, *, states_cap=250, edges_cap=2000, seconds=1):
    """Collapse only commuting already-blocked skips; branch over every READY replay."""
    start = time.process_time(); queue = deque([(dict(S.physical_system.seed), tuple(range(len(words))), [])])
    seen = set(); states = 0; edges = 0; success = []; deadlocks = []; reason = None
    while queue:
        if states >= states_cap or edges >= edges_cap or time.process_time() - start >= seconds:
            reason = 'states' if states >= states_cap else 'edges' if edges >= edges_cap else 'CPU_seconds'; break
        alpha, remaining, route = queue.popleft()
        remaining = tuple(i for i in remaining if compatible(S, alpha, words[i]))
        key = (remaining, tuple(sorted((p, tuple(S.types[t][d] for d in 'NESW')) for p, t in alpha.items())))
        if key in seen:
            continue
        seen.add(key); states += 1
        if not remaining:
            success.append(route); continue
        choices = [i for i in printed if i in remaining and readiness(S, alpha, words[i], hosts._word(calls[i]['E']), own[i])['ready']]
        if not choices:
            deadlocks.append({'route': route, 'remaining': remaining}); continue
        for chosen in choices:
            if edges >= edges_cap or time.process_time() - start >= seconds:
                reason = 'edges' if edges >= edges_cap else 'CPU_seconds'; break
            replay = replay_literal(S.physical_system, hosts._word(calls[chosen]['E']), initial=alpha)
            if compatible(S, replay['assembly'], words[chosen]):
                raise ValueError('READY core replay failed own-conflict progress')
            queue.append((replay['assembly'], tuple(i for i in remaining if i != chosen), route + [chosen])); edges += 1
    complete = not queue and reason is None
    return {'status': 'COMPLETE_COLLAPSED_READY_STATES' if complete else 'UNKNOWN_CAP',
            'cap_reason': reason, 'states': states, 'edges': edges, 'pending_queue': len(queue),
            'success_routes': success, 'deadlock_routes': deadlocks,
            'EXISTS_success': True if success else False if complete else 'UNKNOWN',
            'ALL_choices_succeed': False if deadlocks else True if complete else 'UNKNOWN',
            'caps': {'states': states_cap, 'edges': edges_cap, 'CPU_seconds': seconds},
            'collapse_rule': 'Remove every already-native-blocked member, which changes no tile; retain all READY compatible replay choices.'}


def audit(raw):
    if raw['census']['status'] != 'COMPLETE_LOCAL_H':
        raise ValueError('complete saved all-root catalog required')
    S = C.system(raw['model']); words = [hosts._word(r['path']) for r in raw['census']['words']]
    entries = raw['calls']
    if not words or {e['index'] for e in entries} != set(range(len(words))) or len(entries) != len(words):
        raise ValueError('one fixed call for every nonempty domain member required')
    calls = {r['index']: r['certificate'] for r in entries}
    if not all(ord2.good(c) for c in calls.values()):
        raise ValueError('all saved fixed calls must be GOOD; no NO_REP/escape dropped')
    graph = potential_graph(S, words, calls); pairs = [(e['W'], e['P']) for e in graph['edges']]
    own = graph['own_conflicts']; printed = [i for i, _, _ in engine.order_H(S, [{'path': P} for P in words])]
    p9 = next(i for i in printed if calls[i]['leaf'] == 'P9')
    p4 = next(i for i in printed if calls[i]['leaf'] == 'P4')
    leaf = sorted(printed, key=lambda i: {'P8a': 0, 'P4': 1, 'P9': 2}[calls[i]['leaf']])
    p9_first = [p9] + [i for i in leaf if i != p9]
    orders = {'LEAF_ORDER': leaf, 'P9_FIRST_THEN_LEAF': p9_first}
    if 19 in calls:
        orders['LITERAL_INDEX_19_FIRST_THEN_LEAF'] = [19] + [i for i in leaf if i != 19]
    if 8 in calls:
        orders['LITERAL_INDEX_8_FIRST_THEN_LEAF'] = [8] + [i for i in leaf if i != 8]
    if 21 in calls:
        orders['LITERAL_INDEX_21_FIRST_THEN_LEAF'] = [21] + [i for i in leaf if i != 21]
    return {'model_id': raw['model']['id'], 'domain_count': len(words), 'graph': graph,
            'order_tests': {k: {'order': v, **order_constraints(v, pairs)} for k, v in orders.items()},
            'READY_printed_first': ready_schedule(S, words, calls, printed, own),
            'READY_P9_first': ready_schedule(S, words, calls, printed, own, first=p9),
            'READY_P4_first': ready_schedule(S, words, calls, printed, own, first=p4),
            'READY_state_exploration': explore_ready(S, words, calls, printed, own),
            'seed_max_y': max(p[1] for p in S.seed), 'h': S.h,
            'seed_count': len(S.seed),
            'seed_count_at_or_above_h': sum(p[1] >= S.h for p in S.seed),
            'scope': 'Exact frozen all-root first-h domain and GOOD calls; no frame/simulation/global-confinement claim'}


def main():
    p = argparse.ArgumentParser(); p.add_argument('--input', type=Path, required=True)
    p.add_argument('--input-sha256', required=True); p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    if args.out.exists():
        raise FileExistsError(args.out)
    resource.setrlimit(resource.RLIMIT_CPU, (9, 10)); signal.alarm(40)
    before = source_pins(IMPORTED_PATHS); data = args.input.read_bytes()
    if hashlib.sha256(data).hexdigest() != args.input_sha256:
        raise ValueError('frozen compressed input identity mismatch')
    decoded = gzip.decompress(data) if args.input.suffix == '.gz' else data
    out = {'input': str(args.input), 'input_sha256': args.input_sha256,
           'decoded_sha256': hashlib.sha256(decoded).hexdigest(),
           'source_before_import': BEFORE_IMPORT, 'source_before_measurement': before,
           'status': 'UNKNOWN_IN_PROGRESS'}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(out))
    out['result'] = audit(json.loads(decoded)); out['source_after'] = source_pins(imported_source_paths())
    out['source_stable'] = BEFORE_IMPORT == before == out['source_after']; out['status'] = 'MEASURED' if out['source_stable'] else 'UNKNOWN_SOURCE_CHANGED'
    args.out.write_text(json.dumps(out, separators=(',', ':')))
    return 0 if out['source_stable'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
