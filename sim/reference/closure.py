"""Complete-or-capped whole-assembly reachability; no h/zone branch filter.

Traversal/receipt structure follows the audited193 assembly BFS. Unlike that
historical module, candidate production is solely sim.core.legal_attachments.
"""
from collections import deque
import time
from ..core import legal_attachments, validate_trace, validate_transition, validate_assembly


def _key(assembly):
    return tuple(sorted(assembly.items()))


def enumerate_assemblies(system, *, states_cap=5000, edges_cap=25000,
                         tiles_cap=256, seconds=10, zone=None, depth_cap=None):
    if system.identity_mode != 'physical' and system.alias_groups:
        raise ValueError('whole physical closure requires explicit canonical alias normalization')
    validate_assembly(system, system.seed)
    if min(states_cap, edges_cap, tiles_cap, seconds) <= 0:
        raise ValueError('all finite caps must be positive')
    initial = _key(system.seed)
    states, lookup, parents = [initial], {initial: 0}, [None]
    pending, edges, terminal = deque([0]), [], []
    expanded, partial, stop = 0, None, None
    started = time.monotonic()
    first = next(({'seed_position': p, 'word': []} for p in system.seed if zone is not None and not zone(p)), None)
    def witness(index):
        word = []
        while parents[index] is not None:
            index, placement = parents[index]; word.append(placement)
        return list(reversed(word))
    while pending and stop is None:
        if time.monotonic() - started >= seconds:
            stop = 'time_cap'; break
        i = pending.popleft(); count = 0
        for placement in legal_attachments(system, dict(states[i])):
            count += 1
            if time.monotonic() - started >= seconds:
                stop, partial = 'time_cap', i; break
            if len(edges) >= edges_cap:
                stop, partial = 'edges_cap', i; break
            if depth_cap is not None and len(states[i]) - len(initial) >= depth_cap:
                stop, partial = 'depth_cap', i; break
            if len(states[i]) + 1 > tiles_cap:
                stop, partial = 'tiles_cap', i; break
            birth = (placement['position'], placement['type'])
            after = dict(states[i]); after[birth[0]] = birth[1]; key = _key(after)
            j = lookup.get(key)
            if j is None:
                if len(states) >= states_cap:
                    stop, partial = 'states_cap', i; break
                j = len(states); lookup[key] = j; states.append(key)
                parents.append((i, birth)); pending.append(j)
            edges.append({'source': i, 'target': j, 'placement': birth,
                          'strength': placement['strength'], 'supports': placement['supports']})
            if first is None and zone is not None and not zone(birth[0]):
                first = {'state_before': i, 'placement': birth, 'word': witness(i) + [birth]}
        if stop is None:
            expanded += 1
            if count == 0:
                terminal.append(i)
    complete = stop is None and not pending
    return {'summary': {'closure_status': 'COMPLETE' if complete else 'UNKNOWN',
                        'cap_reason': stop, 'states': len(states), 'edges': len(edges),
                        'fully_expanded_states': expanded, 'partial_expansion_state': partial,
                        'pending_states': len(pending), 'first_outside': first,
                        'terminal_states': len(terminal), 'elapsed_seconds': time.monotonic() - started,
                        'coverage_scope': 'all full-seed finite assemblies, no h/zone filter',
                        'caps': {'states': states_cap, 'edges': edges_cap, 'tiles': tiles_cap, 'seconds': seconds, 'depth': depth_cap}},
            'states': states, 'edges': edges, 'parents': parents,
            'terminal_state_ids': terminal, 'pending_state_ids': list(pending)}


def validate_closure(system, raw, *, seconds=15, zone=None):
    """Graph completeness and literal witness audit, against the one shared rule."""
    start = time.monotonic(); states = [dict(state) for state in raw['states']]
    assert states and states[0] == dict(system.seed)
    assert len({_key(state) for state in states}) == len(states)
    assert len(raw['parents']) == len(states)
    outside_checked = False
    witness = raw['summary']['first_outside']
    if witness is not None:
        if 'seed_position' in witness:
            assert zone is not None and tuple(witness['seed_position']) in system.seed and not zone(tuple(witness['seed_position']))
        else:
            word = [(tuple(p), t) for p, t in witness['word']]
            validate_trace(system, word)
            assert zone is not None and word and not zone(word[-1][0])
            assert all(zone(p) for p, _ in word[:-1])
        outside_checked = True
    def capped():
        return {'status': 'UNKNOWN', 'reason': 'validation_time_cap', 'outside_witness_checked': outside_checked}
    outside_observed = False
    if zone is not None:
        for state in states:
            if time.monotonic() - start >= seconds:
                return capped()
            if any(not zone(p) for p in state):
                outside_observed = True
        if outside_observed != (witness is not None):
            return {'status': 'MISMATCH', 'reason': 'outside_state_witness_presence_mismatch',
                    'outside_witness_checked': outside_checked}
    incoming, outgoing = set([0]), {i: set() for i in range(len(states))}
    for edge in raw['edges']:
        if time.monotonic() - start >= seconds:
            return capped()
        i, j = edge['source'], edge['target']; p, t = edge['placement']; p = tuple(p)
        validate_transition(system, states[i], (p, t), states[j])
        outgoing[i].add((p, t)); incoming.add(j)
    # Parents are an explicit seed-reachable witness for every stored state.
    for i, parent in enumerate(raw['parents'][1:], 1):
        if time.monotonic() - start >= seconds:
            return capped()
        assert parent is not None
        earlier, birth = parent
        assert 0 <= earlier < i
        validate_transition(system, states[earlier], (tuple(birth[0]), birth[1]), states[i])
    partial = raw['summary']['partial_expansion_state']
    pending = set(raw['pending_state_ids'])
    expanded = [i for i in range(len(states)) if i not in pending and i != partial]
    assert len(expanded) == raw['summary']['fully_expanded_states']
    dead = []
    for i in expanded:
        if time.monotonic() - start >= seconds:
            return capped()
        expected = {(x['position'], x['type']) for x in legal_attachments(system, states[i])}
        assert expected == outgoing[i]
        if not expected:
            dead.append(i)
    assert set(dead) == set(raw['terminal_state_ids'])
    complete = raw['summary']['closure_status'] == 'COMPLETE'
    assert not complete or (partial is None and not pending and len(expanded) == len(states))
    return {'status': 'MATCH', 'whole_closure_complete': complete,
            'outside_witness_checked': outside_checked, 'states': len(states), 'edges': len(raw['edges']),
            'all_stored_states_reachable': True, 'all_expanded_successors_exact': True,
            'physical_rule': 'shared sim.core, not an independent implementation'}
