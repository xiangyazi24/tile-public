"""Finite standard glue physics; source basis: tileviz/tileviz/atam.py.

_match and the strength/frontier rule preserve that source's exact matching
and strength sum. Immutable profiles/index patterns follow c3_unified_core.py.
Lean locators are tested in sim/tests/test_core.py; this is not a Lean checker.
"""
from dataclasses import dataclass
from types import MappingProxyType
import hashlib
import json

AXES = {2: ((0, 1), (1, 0), (0, -1), (-1, 0)),
        3: ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))}
OPPOSITE = {2: (2, 3, 0, 1), 3: (1, 0, 3, 2, 5, 4)}

@dataclass(frozen=True)
class Glue:
    label: str
    strength: int

@dataclass(frozen=True)
class TileType:
    name: str
    faces: tuple


def _match(a, b):
    # Exact extraction of tileviz._match; None is the canonical blank port.
    if a is None or b is None:
        return 0
    return a.strength if (a.label == b.label and a.strength == b.strength
                          and a.strength > 0) else 0


def _point(p, dimension):
    p = tuple(p)
    if len(p) != dimension or any(type(x) is not int for x in p):
        raise ValueError('coordinates must have exact dimension and integer entries')
    return p


class PhysicalSystem:
    def __init__(self, dimension, glues, types, seed, *, temperature=1,
                 policy=None, model=None, provenance=None, require_stable_seed=True, identity_mode='physical'):
        if type(dimension) is not int or dimension not in AXES or type(temperature) is not int or temperature <= 0:
            raise ValueError('supported instance: dimension 2/3 and positive integer temperature')
        self.dimension, self.temperature = dimension, temperature
        self.axes, self.opposite = AXES[dimension], OPPOSITE[dimension]
        glue_map = {}
        for label, strength in glues.items():
            if not isinstance(label, str) or not label or type(strength) is not int or strength < 0:
                raise ValueError('glue identities must be nonempty strings with natural strengths')
            glue_map[label] = Glue(label, strength)
        inventory = {}
        for name, faces in types.items():
            if not isinstance(name, str) or not name or len(faces) != 2 * dimension:
                raise ValueError('complete named oriented face profile required')
            if any(face is not None and face not in glue_map for face in faces):
                raise ValueError('undefined glue identity')
            inventory[name] = TileType(name, tuple(None if f is None else glue_map[f] for f in faces))
        if not inventory:
            raise ValueError('empty inventory')
        if identity_mode not in ('physical', 'legacy-symbolic'):
            raise ValueError('unknown identity mode')
        canonical, aliases, groups = {}, {}, {}
        for name, tile in inventory.items():
            owner = canonical.setdefault(tile.faces, name)
            aliases[name] = owner
            groups.setdefault(owner, []).append(name)
        self.aliases = MappingProxyType(aliases)
        self.alias_groups = tuple(tuple(names) for names in groups.values() if len(names) > 1)
        self.identity_mode = identity_mode
        self.source_types = MappingProxyType(dict(inventory))
        if identity_mode == 'physical':
            inventory = {name: inventory[name] for name in canonical.values()}
        self.glues, self.types = MappingProxyType(glue_map), MappingProxyType(inventory)
        pairs = list(seed.items()) if hasattr(seed, 'items') else list(seed)
        placed = {}
        for p, name in pairs:
            p = _point(p, dimension)
            if p in placed or name not in aliases:
                raise ValueError('duplicate seed site or absent seed type')
            placed[p] = aliases[name] if identity_mode == 'physical' else name
        if not placed:
            raise ValueError('full seed must be nonempty')
        self.seed = MappingProxyType(placed)
        self.policy, self.model, self.provenance = dict(policy or {}), dict(model or {}), dict(provenance or {})
        index = {}
        for name, tile in inventory.items():
            for direction, glue in enumerate(tile.faces):
                if glue is not None and glue.strength > 0:
                    index.setdefault((direction, glue.label), []).append(name)
        self.index = MappingProxyType({k: tuple(v) for k, v in index.items()})
        self.seed_validation = seed_audit(self)
        if require_stable_seed and not self.seed_validation['seed_stable']:
            raise ValueError('full seed is not stable at the declared temperature')

    def bond_strength(self, left, right, direction):
        return _match(self.types[left].faces[direction], self.types[right].faces[self.opposite[direction]])

    def attachment_data(self, assembly, position, name):
        breakdown = contributions(self, assembly, position, name)
        total = sum(row['strength'] for row in breakdown)
        supports = tuple({k: row[k] for k in ('neighbor', 'type', 'direction', 'strength')}
                         for row in breakdown if row['strength'] > 0)
        return total, supports, breakdown

    def strength(self, assembly, position, name):
        total, supports, _ = self.attachment_data(assembly, position, name)
        return total, supports


def contributions(system, assembly, position, name):
    """All oriented summands, including absent, blank and mismatching zeros."""
    p = _point(position, system.dimension)
    rows = []
    for direction, step in enumerate(system.axes):
        q = tuple(a + b for a, b in zip(p, step))
        neighbor = assembly.get(q)
        strength = system.bond_strength(name, neighbor, direction) if neighbor is not None else 0
        rows.append({'direction': direction, 'neighbor': q, 'type': neighbor,
                     'occupied': neighbor is not None, 'strength': strength})
    return tuple(rows)


def from_description(d, *, require_stable_seed=True):
    from .versions import validate_versions
    validate_versions(d.get('versions', {}))
    if d.get('schema_version') != 1 or not d.get('model_id'):
        raise ValueError('schema_version=1 and explicit model_id required')
    return PhysicalSystem(d['dimension'], d['glues'], d['types'], d['seed'],
                          temperature=d['temperature'], policy=d.get('policy'),
                          model=d.get('model'), provenance=d.get('provenance'),
                          require_stable_seed=require_stable_seed)


def _positive_component(system, assembly):
    """Actual positive-bond component of the first occupied site, not shape adjacency."""
    if not assembly:
        return set()
    seen = {next(iter(assembly))}
    pending = list(seen)
    while pending:
        p = pending.pop()
        for direction, step in enumerate(system.axes):
            q = tuple(a + b for a, b in zip(p, step))
            if q in assembly and q not in seen and system.bond_strength(assembly[p], assembly[q], direction) > 0:
                seen.add(q); pending.append(q)
    return seen


def _stability(system, assembly):
    """Exact finite stability; tau1 uses connectivity, higher tau uses global min-cut."""
    points = list(assembly)
    if not points:
        return False, 0
    if len(points) == 1:
        return True, None
    if system.temperature == 1:
        connected = len(_positive_component(system, assembly)) == len(points)
        return connected, (None if connected else 0)
    index = {p: i for i, p in enumerate(points)}
    weights = [[0] * len(points) for _ in points]
    for p, i in index.items():
        for direction, step in enumerate(system.axes):
            q = tuple(a + b for a, b in zip(p, step)); j = index.get(q)
            if j is not None and i < j:
                w = system.bond_strength(assembly[p], assembly[q], direction)
                weights[i][j] = weights[j][i] = w
    # Stoer-Wagner: nonnegative undirected cut capacities, no geometric shortcut.
    vertices, best = list(range(len(points))), None
    while len(vertices) > 1:
        used, connection, previous = set(), {v: 0 for v in vertices}, None
        for step_index in range(len(vertices)):
            selected = max((v for v in vertices if v not in used), key=lambda v: (connection[v], -v))
            if step_index == len(vertices) - 1:
                cut = connection[selected]
                best = cut if best is None else min(best, cut)
                if best == 0:
                    return False, 0
                for v in vertices:
                    if v not in (selected, previous):
                        weights[previous][v] += weights[selected][v]
                        weights[v][previous] = weights[previous][v]
                vertices.remove(selected)
                break
            used.add(selected); previous = selected
            for v in vertices:
                if v not in used:
                    connection[v] += weights[selected][v]
    return best >= system.temperature, best


def validate_assembly(system, assembly, *, require_seed=True):
    """Legal stable finite state; stability is NOT seed producibility."""
    if require_seed and not system.seed_validation['seed_stable']:
        raise ValueError('system full seed is not stable; exploratory candidates are not legal production states')
    if not assembly:
        raise ValueError('assembly must be nonempty')
    for p, name in assembly.items():
        _point(p, system.dimension)
        if name not in system.types:
            raise ValueError('assembly tile outside the canonical inventory')
    if require_seed and any(assembly.get(p) != t for p, t in system.seed.items()):
        raise ValueError('assembly omits or changes the immutable seed')
    stable, cut = _stability(system, assembly)
    if not stable:
        raise ValueError('predecessor is not stable at system temperature')
    return {'well_formed': True, 'stable': True, 'binding_min_cut': cut, 'assembly_sites': len(assembly),
            'stability_method': 'positive_connectivity' if system.temperature == 1 else 'exact_global_min_cut',
            'producibility_from_seed': 'NOT_CHECKED; supply a seed-rooted production trace'}


def seed_audit(system):
    connected_sites = len(_positive_component(system, system.seed))
    connected = connected_sites == len(system.seed)
    if system.temperature == 1:
        stable, cut = connected, (None if connected else 0)
    else:
        stable, cut = _stability(system, system.seed)
    return {'well_formed': True, 'seed_stable': stable, 'temperature': system.temperature,
            'binding_min_cut': cut, 'stability_method': 'positive_connectivity' if system.temperature == 1 else 'exact_global_min_cut',
            'stable_temperature_one': connected,
            'seed_sites': len(system.seed), 'positive_connected_sites': connected_sites}


def canonicalized(system):
    """Explicit physical normalization, with every historical alias retained in map."""
    rows = {n: [None if g is None else g.label for g in t.faces] for n, t in system.source_types.items()}
    return PhysicalSystem(system.dimension, {g.label: g.strength for g in system.glues.values()}, rows,
                          system.seed, temperature=system.temperature, policy=system.policy,
                          model=system.model, provenance=dict(system.provenance, normalization='full-face-alias/1.0.0'))


def positive_successors(system, node):
    """Endpoint policy candidates, retaining declared direction/type insertion order."""
    p, name = node
    for direction, step in enumerate(system.axes):
        glue = system.types[name].faces[direction]
        if glue is None or glue.strength == 0:
            continue
        q = tuple(a + b for a, b in zip(p, step))
        for receiver in system.index.get((system.opposite[direction], glue.label), ()):
            yield q, receiver


def legal_attachments(system, assembly):
    """Complete fresh-site/type frontier; no path, zone, height or chooser filter."""
    seen = set()
    for p in assembly:
        for step in system.axes:
            q = tuple(a + b for a, b in zip(p, step))
            if q in assembly or q in seen:
                continue
            seen.add(q)
            for name in system.types:
                if system.aliases[name] != name:
                    continue
                strength, supports, breakdown = system.attachment_data(assembly, q, name)
                if strength >= system.temperature:
                    yield {'position': q, 'type': name, 'strength': strength, 'supports': supports, 'contributions': breakdown}


def _validate_fresh_attachment(system, before, position, name):
    """Local legality only; caller must separately establish a legal predecessor."""
    position = _point(position, system.dimension)
    if system.identity_mode == 'physical':
        name = system.aliases.get(name, name)
    if position in before or name not in system.types:
        raise ValueError('transition must add one fresh inventory tile')
    strength, supports, breakdown = system.attachment_data(before, position, name)
    if strength < system.temperature:
        raise ValueError('attachment threshold not met')
    return {'status': 'MATCH', 'strength': strength, 'supports': supports, 'contributions': breakdown}


def validate_transition(system, before, placement, after):
    """Explicit full-state audit, including predecessor stability and immutable extension."""
    predecessor = validate_assembly(system, before)
    p, name = _point(placement[0], system.dimension), placement[1]
    if system.identity_mode == 'physical':
        name = system.aliases.get(name, name)
    if p in before or name not in system.types or len(after) != len(before) + 1:
        raise ValueError('transition must add one fresh inventory tile')
    if any(before.get(p) != t or after.get(p) != t for p, t in system.seed.items()):
        raise ValueError('full immutable seed missing or changed')
    if any(after.get(q) != t for q, t in before.items()) or after.get(p) != name:
        raise ValueError('old placement changed or advertised birth missing')
    evidence = _validate_fresh_attachment(system, before, p, name)
    evidence['predecessor'] = predecessor
    return evidence


class ReplayValidationError(ValueError):
    """A replay adapter rejected a malformed or physically unavailable request."""
    def __init__(self, result):
        self.replay_result = result
        stop = result.get('stop') or {}
        super().__init__(str(stop.get('reason', 'invalid literal replay')) + ': ' +
                         str(stop.get('validation_error', '')))


def replay_literal(system, word, *, initial=None, audit=False):
    """Stop-aware replay: one initial audit, then fixed-dimension local births.

    With audit=True each birth instead invokes the full validate_transition
    audit and copies its predecessor for an explicit before/after comparison.
    Default mode commits to a private assembly only after freshness, inventory
    and the complete local strength threshold have been checked.

    Inductive stability invariant: adding a fresh tile to a tau-stable finite
    assembly preserves stability when its incident bonds sum to at least tau.
    Any cut splitting the old vertices already has capacity >=tau, and new
    bonds are nonnegative. Any other nontrivial cut isolates the new tile and
    has capacity equal to the checked incident sum. Old sites and the full
    seed are unchanged. No inference of initial seed-producibility is made.

    An agreement is not a birth; wrong owners stop before placement. Legacy
    symbolic identity versus canonical physical aliases is unchanged.
    """
    assembly = dict(system.seed if initial is None else initial)
    retained, events = [], []
    result = {'assembly': assembly, 'retained_word': retained, 'events': events,
              'stop': None, 'initial_validation': None,
              'initial_producibility': 'SEED' if initial is None else 'NOT_CHECKED',
              'identity_mode': system.identity_mode, 'alias_map': dict(system.aliases),
              'audit_mode': 'full_transition' if audit else 'initial_plus_local'}
    try:
        result['initial_validation'] = validate_assembly(system, assembly)
    except (ValueError, TypeError, KeyError) as error:
        stop = {'index': None, 'position': None, 'requested_type': None,
                'action': 'NO_LEGAL_ATTACHMENT', 'reason': 'INVALID_INITIAL_ASSEMBLY',
                'validation_error': {'type': type(error).__name__, 'message': str(error)}}
        result['stop'] = stop; events.append(stop)
        return result
    births = 0
    for i, node in enumerate(word):
        position, requested = None, None
        try:
            raw_position, requested = node
            position = _point(raw_position, system.dimension)
            if system.identity_mode == 'physical':
                requested = system.aliases.get(requested, requested)
            if requested not in system.types:
                raise ValueError('replay request type outside inventory')
        except (ValueError, TypeError, KeyError) as error:
            stop = {'index': i, 'position': position, 'requested_type': requested,
                    'action': 'NO_LEGAL_ATTACHMENT', 'reason': 'MALFORMED_REQUEST',
                    'validation_error': {'type': type(error).__name__, 'message': str(error)}}
            result['stop'] = stop; events.append(stop)
            break
        event = {'index': i, 'position': position, 'requested_type': requested}
        if position in assembly:
            if assembly[position] != requested:
                event.update(action='WRONG_OWNER', reason='WRONG_OWNER', owner_type=assembly[position])
                result['stop'] = event; events.append(event)
                break
            event.update(action='AGREE', owner_type=assembly[position], birth=False)
        else:
            try:
                if audit:
                    after = dict(assembly); after[position] = requested
                    evidence = validate_transition(system, assembly, (position, requested), after)
                    evidence['validation_mode'] = 'full_transition_audit'
                else:
                    evidence = _validate_fresh_attachment(system, assembly, position, requested)
                    predecessor = dict(result['initial_validation']) if births == 0 else {
                        'well_formed': True, 'stable': True, 'binding_min_cut': None,
                        'assembly_sites': len(assembly),
                        'stability_method': 'fresh_attachment_cut_induction',
                        'producibility_from_seed': 'NOT_CHECKED; initial legal state plus validated local births'}
                    evidence.update(predecessor=predecessor, validation_mode='local_inductive')
            except (ValueError, TypeError, KeyError) as error:
                event.update(action='NO_LEGAL_ATTACHMENT', reason='INVALID_BIRTH',
                             validation_error={'type': type(error).__name__, 'message': str(error)})
                result['stop'] = event; events.append(event)
                break
            if audit:
                assembly = after
                result['assembly'] = assembly
            else:
                assembly[position] = requested
            births += 1
            event.update(action='GROW', birth=True, validation=evidence)
        retained.append((position, requested)); events.append(event)
    return result


def validate_trace(system, word, *, initial=None, allow_agree=False, audit=False):
    result = replay_literal(system, word, initial=initial, audit=audit)
    for event in result['events']:
        if event['action'] == 'AGREE' and not allow_agree:
            raise ValueError('occupied site is not a fresh matching agreement')
        if event['action'] in ('WRONG_OWNER', 'NO_LEGAL_ATTACHMENT'):
            raise ReplayValidationError(result)
    return {'status': 'MATCH', 'assembly': result['assembly'],
            'actions': [event['action'] for event in result['events']],
            'alias_map': result['alias_map'],
            'initial_producibility': result['initial_producibility']}


def validate_word(system, parent, word, *, audit=False):
    def normalized(node):
        p, name = node
        p = _point(p, system.dimension)
        if system.identity_mode == 'physical':
            name = system.aliases.get(name, name)
        if name not in system.types:
            raise ValueError('word type outside canonical inventory')
        return p, name
    parent = normalized(parent)
    word = [normalized(node) for node in word]
    if system.seed.get(parent[0]) != parent[1]:
        raise ValueError('parent must be a full-seed occurrence')
    previous = parent
    for p, name in word:
        delta = tuple(b - a for a, b in zip(previous[0], p))
        if delta not in system.axes or system.bond_strength(previous[1], name, system.axes.index(delta)) <= 0:
            raise ValueError('path has a nonpositive consecutive bond')
        previous = (p, name)
    return validate_trace(system, word, audit=audit)


def semantic_hash(system):
    rows = sorted(set(tuple(None if g is None else g.label for g in t.faces) for t in system.types.values()), key=repr)
    profiles = {n: tuple(None if g is None else g.label for g in t.faces) for n, t in system.types.items()}
    payload = [system.dimension, system.temperature, sorted((g.label, g.strength) for g in system.glues.values()), rows,
               sorted((p, profiles[t]) for p, t in system.seed.items())]
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()


def policy_hash(system, parameters=None):
    payload = [semantic_hash(system), list(system.types), list(system.seed.items()), system.policy, parameters or {}]
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()
