"""Whole-assembly zone admission and literal Lemma 5.8 pair checks.

The zone is an observation of sim.reference exploration, never a candidate
filter. A bounded search proves containment only when its closure is complete.
"""
from collections import deque
from dataclasses import dataclass
import math
import time

from ..core import validate_trace, validate_word
from ..reference import enumerate_assemblies
from ..core.physical import positive_successors, semantic_hash
from . import engine


def _hypothesis(holds, *, status='exact', **evidence):
    return {'status': status, 'holds': holds, **evidence}


@dataclass(frozen=True)
class FlippedLZone:
    """Scaled paper flipped L, including its infinite upward arm."""
    m: int
    N: int

    def __post_init__(self):
        if any(type(v) is not int or v <= 0 for v in (self.m, self.N)):
            raise ValueError('m and N must be positive integers')

    @property
    def h(self):
        return 10 * self.m

    @property
    def rectangles(self):
        m, N = self.m, self.N
        return ((0, (N + 2) * m - 1, -m, 2 * m - 1),
                (-m, -1, 0, m - 1),
                (N * m, (N + 3) * m - 1, 0, None))

    def __call__(self, point):
        if len(point) != 2 or any(type(x) is not int for x in point):
            return False
        x, y = point
        return any(x0 <= x <= x1 and y0 <= y and (y1 is None or y <= y1)
                   for x0, x1, y0, y1 in self.rectangles)

    def metadata(self):
        return {'kind': 'paper_flipped_L', 'm': self.m, 'N': self.N,
                'h': self.h, 'rectangles_inclusive': self.rectangles,
                'seed_square_inclusive': (0, self.m - 1, 0, self.m - 1),
                'arm_unbounded_upward': True, 'h_is_success_line_not_boundary': True,
                'paper_source': '1702.00353, Section 4 flipped-L zone',
                'ell2_formula': 'paper and maintained harness: 2K(3m+1)+2m+3'}


def check_zone_admission(system, zone, *, witness_trace=None, h=None, **caps):
    """Return YES for exhausted containment, NO for an escape, else UNKNOWN.

    ``system`` is a core PhysicalSystem. ``caps`` are passed unchanged to
    reference.enumerate_assemblies; no path/height/zone pruning is performed.
    A supplied witness_trace is independently replayed and may certify NO even
    when the closure cap prevents discovering it. The returned reference closure
    retains its own reachable states and parents unchanged.
    """
    if system.dimension != 2:
        raise ValueError('MW17 zone admission requires a two-dimensional system')
    if 'zone' in caps:
        raise ValueError('zone must be the explicit zone argument')
    supplied_exit = None
    if witness_trace is not None:
        word = [(tuple(p), t) for p, t in witness_trace]
        validate_trace(system, word)
        for index, (p, t) in enumerate(word):
            if not zone(p):
                supplied_exit = {'placement': (p, t), 'word': word[:index + 1],
                                 'source': 'supplied_legal_trace'}
                break
    raw = enumerate_assemblies(system, zone=zone, **caps)
    summary = raw['summary']
    first = summary['first_outside'] or supplied_exit
    witness = None
    if first is not None:
        word = first['word']
        checked = validate_trace(system, word)
        witness = dict(first, legal_trace=word, trace_validation=checked['status'])
        if 'placement' in first:
            assert all(zone(p) for p, _ in word[:-1]) and not zone(word[-1][0])
        else:
            assert not zone(first['seed_position'])
    complete = summary['closure_status'] == 'COMPLETE'
    contained = first is None if complete or first is not None else None
    status = 'NO' if first is not None else 'YES' if complete else 'UNKNOWN'
    m = zone.m
    hypotheses = {
        'dimension_two': _hypothesis(True),
        'temperature_one': _hypothesis(system.temperature == 1),
        'h_equals_10m': _hypothesis(None if h is None else h == zone.h,
                                   status='unverified' if h is None else 'exact',
                                   declared_h=h, required_h=zone.h),
        'paper_N_equals_10K': _hypothesis(zone.N == 10 * len({t.faces for t in system.types.values()})),
        'harness_plan_N_bound': _hypothesis(zone.N >= 20 * (len({t.faces for t in system.types.values()}) + 1)),
        'seed_stable': _hypothesis(system.seed_validation['seed_stable']),
        'seed_in_origin_m_square': _hypothesis(all(0 <= x < m and 0 <= y < m for x, y in system.seed)),
        'paper_flipped_L': _hypothesis(True, geometry=zone.metadata()),
        'global_no_escape': _hypothesis(contained, status='exact' if contained is not None else 'unverified',
                                       closure_status=summary['closure_status'], cap_reason=summary['cap_reason']),
        'simulation_of_target': _hypothesis(None, status='unverified'),
    }
    return {'status': status, 'first_exit': witness, 'hypotheses': hypotheses,
            'zone': zone.metadata(), 'closure': raw,
            'scope': 'all finite full-seed producible assemblies; no zone or height filter'}



def check_relaxed_zone_admission(system, zone, *, states_cap=10000, seconds=1.0,
                                 path_states_cap=10000):
    """Temperature-one containment via a position/type reachability relaxation.

    Every birth at temperature one has a positive earlier neighbor. Following
    these neighbors back to the full seed puts every producible occurrence in
    this graph. The relaxation even permits revisiting immutable seed sites
    with different types: an outside graph state alone is NOT
    an escape certificate. NO requires an independently replayed simple path.

    YES includes the finite, exhausted reachable state set and its positive
    transitions. Infinite reachable arms stop at a cap and return UNKNOWN.
    The existing whole-assembly API is unchanged; this is an opt-in checker.
    ``seconds`` bounds both searches together, including transition generation.
    """
    if system.dimension != 2:
        raise ValueError('MW17 zone admission requires a two-dimensional system')
    for name, cap in [('states_cap', states_cap), ('path_states_cap', path_states_cap)]:
        if type(cap) is not int or cap < 1:
            raise ValueError(name + ' must be a positive integer')
    if (isinstance(seconds, bool) or not isinstance(seconds, (int, float))
            or not math.isfinite(seconds) or seconds < 0):
        raise ValueError('seconds must be finite and nonnegative')
    started = time.monotonic()
    deadline = started + seconds
    roots = [(p, t) for p, t in system.seed.items()]
    parents, queue, edges = {}, deque(), []
    result = {'status': 'UNKNOWN', 'first_exit': None, 'relaxed_exit': None,
              'certificate': None, 'system_hash': semantic_hash(system),
              'caps': {'states_cap': states_cap, 'seconds': seconds,
                       'path_states_cap': path_states_cap},
              'closure': {'status': 'UNKNOWN', 'states': 0, 'edges': 0,
                          'cap_reason': None},
              'path_search': {'states': 0, 'cap_reason': None},
              'scope': 'all finite full-seed producible assemblies at temperature one'}

    def finish():
        result['closure']['states'] = len(parents)
        result['closure']['edges'] = len(edges)
        result['elapsed_seconds'] = time.monotonic() - started
        return result

    if system.temperature != 1:
        result['closure']['cap_reason'] = 'unsupported_temperature'
        return finish()
    if not system.seed_validation['seed_stable']:
        result['closure']['cap_reason'] = 'unstable_seed'
        return finish()
    for node in roots:
        if not zone(node[0]):
            checked = validate_trace(system, [])
            result.update(status='NO', first_exit={
                'seed_position': node[0], 'legal_trace': [],
                'trace_validation': checked['status'], 'source': 'full_seed'})
            return finish()
    for node in roots:
        if len(parents) >= states_cap:
            result['closure']['cap_reason'] = 'states_cap'
            return finish()
        parents[node] = None
        queue.append(node)

    def successors(node):
        # Literal relaxed graph: no occupancy pruning, even at seed sites.
        yield from positive_successors(system, node)

    outside = None
    while queue and outside is None:
        if time.monotonic() >= deadline:
            result['closure']['cap_reason'] = 'seconds'
            return finish()
        node = queue.popleft()
        for nxt in successors(node):
            if time.monotonic() >= deadline:
                result['closure']['cap_reason'] = 'seconds'
                return finish()
            edges.append((node, nxt))
            if nxt in parents:
                continue
            if len(parents) >= states_cap:
                result['closure']['cap_reason'] = 'states_cap'
                return finish()
            parents[nxt] = node
            queue.append(nxt)
            if not zone(nxt[0]):
                outside = nxt
                break
    if outside is None:
        result['status'] = 'YES'
        result['closure']['status'] = 'COMPLETE'
        result['certificate'] = {
            'kind': 'finite_positive_position_type_closure',
            'roots': roots, 'states': list(parents), 'edges': edges,
            'seed_coordinates_relaxed': True,
            'all_states_in_zone': True, 'queue_exhausted': True}
        return finish()

    relaxed_path = []
    node = outside
    while node is not None:
        relaxed_path.append(node)
        node = parents[node]
    relaxed_path.reverse()
    result['closure']['status'] = 'OUTSIDE_REACHED'
    result['relaxed_exit'] = {'placement': outside, 'walk': relaxed_path,
                              'spurious': None}

    def certify(path):
        word = path[1:]
        checked = validate_trace(system, word)
        result.update(status='NO', first_exit={
            'placement': path[-1], 'legal_trace': word,
            'trace_validation': checked['status'], 'source': 'validated_simple_seed_path'})

    # First try the shortest relaxed witness itself before an additional search.
    word = relaxed_path[1:]
    if len({p for p, _ in word}) == len(word) and all(p not in system.seed for p, _ in word):
        certify(relaxed_path)
        return finish()
    result['relaxed_exit']['spurious'] = True
    result['relaxed_exit']['reason'] = 'walk_revisits_occupied_coordinate'
    occupied = dict(system.seed)
    collisions = []
    for index, (position, tile) in enumerate(word, start=1):
        if position in occupied:
            collisions.append({'walk_index': index, 'position': position,
                               'existing_type': occupied[position],
                               'requested_type': tile,
                               'immutable_seed': position in system.seed})
        else:
            occupied[position] = tile
    result['relaxed_exit']['collisions'] = collisions
    pending = deque((root, (root,), frozenset(system.seed)) for root in roots)
    searched = 0
    while pending:
        if time.monotonic() >= deadline:
            result['path_search']['cap_reason'] = 'seconds'
            break
        if searched >= path_states_cap:
            result['path_search']['cap_reason'] = 'path_states_cap'
            break
        node, path, occupied = pending.popleft()
        searched += 1
        for nxt in successors(node):
            if time.monotonic() >= deadline:
                result['path_search']['cap_reason'] = 'seconds'
                break
            if nxt[0] in occupied:
                continue
            candidate = path + (nxt,)
            if not zone(nxt[0]):
                certify(candidate)
                result['path_search']['states'] = searched
                return finish()
            # Bound queued paths as well as processed paths to control memory.
            if searched + len(pending) >= path_states_cap:
                result['path_search']['cap_reason'] = 'path_states_cap'
                continue
            pending.append((nxt, candidate, occupied | {nxt[0]}))
        if result['path_search']['cap_reason'] == 'seconds':
            break
    result['path_search']['states'] = searched
    result['path_search']['exhausted'] = not pending and result['path_search']['cap_reason'] is None
    return finish()



def check_simple_path_zone_admission(system, zone, *, path_states_cap=10000, seconds=1.0):
    """Exact temperature-one containment by all simple seed-rooted paths.

    Every producible tile has a positive ancestry path to the full seed. It
    can be chosen simple by following strictly earlier births, stopping at
    the first seed occurrence. Conversely every such simple positive path
    replays legally at temperature one, even in the presence of mismatches.
    This separate method therefore certifies YES only after all fresh-site
    continuations have been exhausted. No height or zone pruning is used.
    """
    if system.dimension != 2:
        raise ValueError('MW17 zone admission requires a two-dimensional system')
    if type(path_states_cap) is not int or path_states_cap < 1:
        raise ValueError('path_states_cap must be a positive integer')
    if (isinstance(seconds, bool) or not isinstance(seconds, (int, float))
            or not math.isfinite(seconds) or seconds < 0):
        raise ValueError('seconds must be finite and nonnegative')
    started = time.monotonic()
    deadline = started + seconds
    records, pending = [], deque()
    result = {'status': 'UNKNOWN', 'first_exit': None, 'certificate': None,
              'system_hash': semantic_hash(system),
              'caps': {'path_states_cap': path_states_cap, 'seconds': seconds},
              'closure': {'status': 'UNKNOWN', 'states': 0, 'expanded': 0,
                          'cap_reason': None},
              'scope': 'all finite full-seed producible assemblies at temperature one'}

    def finish():
        result['closure']['states'] = len(records)
        result['elapsed_seconds'] = time.monotonic() - started
        return result

    def escape(index):
        path = []
        while index is not None:
            record = records[index]
            path.append((record['position'], record['type']))
            index = record['parent']
        path.reverse()
        checked = validate_trace(system, path[1:])
        result.update(status='NO', first_exit={
            'placement': path[-1], 'legal_trace': path[1:],
            'trace_validation': checked['status'], 'source': 'validated_simple_seed_path'})

    if system.temperature != 1 or not system.seed_validation['seed_stable']:
        result['closure']['cap_reason'] = ('unsupported_temperature' if system.temperature != 1
                                           else 'unstable_seed')
        return finish()
    for p, tile in system.seed.items():
        if not zone(p):
            checked = validate_trace(system, [])
            result.update(status='NO', first_exit={'seed_position': p, 'legal_trace': [],
                          'trace_validation': checked['status'], 'source': 'full_seed'})
            return finish()
    for p, tile in system.seed.items():
        if len(records) >= path_states_cap:
            result['closure']['cap_reason'] = 'path_states_cap'
            return finish()
        index = len(records)
        records.append({'position': p, 'type': tile, 'parent': None})
        pending.append((index, frozenset(system.seed)))
    while pending:
        if time.monotonic() >= deadline:
            result['closure']['cap_reason'] = 'seconds'
            return finish()
        index, occupied = pending.popleft()
        record = records[index]
        node = record['position'], record['type']
        for p, tile in positive_successors(system, node):
            if time.monotonic() >= deadline:
                result['closure']['cap_reason'] = 'seconds'
                return finish()
            if p in occupied:
                continue
            if len(records) >= path_states_cap:
                result['closure']['cap_reason'] = 'path_states_cap'
                return finish()
            child = len(records)
            records.append({'position': p, 'type': tile, 'parent': index})
            if not zone(p):
                escape(child)
                return finish()
            pending.append((child, occupied | {p}))
        result['closure']['expanded'] += 1
    result['status'] = 'YES'
    result['closure']['status'] = 'COMPLETE'
    result['certificate'] = {
        'kind': 'finite_complete_simple_seed_path_trie', 'records': records,
        'all_records_in_zone': True, 'queue_exhausted': True,
        'continuation_rule': 'every positive successor is occupied or a recorded child',
        'occupied_rule': 'full immutable seed plus non-root ancestors'}
    return finish()


def check_lemma58_pair(system, path, i, j, zone, *, ell2, relaxed_l=False,
                      seed_parent=None):
    """Check the six direct geometric fields, without an after-ell index guard.

    Coordinates use twice the vertical line abscissa. The right-of-line case
    requires east-facing south-visible edges with positive displacement.
    Supply ``seed_parent`` for maintained native words, which exclude the seed;
    otherwise path[0] must itself be a seed occurrence. Indices always refer
    to the supplied path. A relaxed line never upgrades the printed frame.
    Missing visible ell crossing gives UNKNOWN; geometry_status records only
    the six diagnostic fields under an explicit edge-oriented sign.
    """
    if system.dimension != 2 or type(ell2) is not int or ell2 % 2 != 1:
        raise ValueError('a two-dimensional system and odd integer ell2 are required')
    path = [(tuple(p), system.aliases[t]) for p, t in path]
    if not path or not (type(i) is int and type(j) is int and 0 <= i < j < len(path) - 1):
        raise ValueError('pair indices must name two ordered edges of a nonempty path')
    legal = (validate_word(system, seed_parent, path) if seed_parent is not None
             else validate_word(system, path[0], path[1:]))
    m = zone.m
    crossing = engine.ell_glue(path,ell2)
    sign = crossing['sign'] if crossing else (1 if engine.heading(path[i][0],path[i+1][0])=='E' else -1)
    literal = engine.literal_pair_checks(system,path,i,j,m=m,ell2=ell2,sign=sign)
    canonical_checks = literal['checks']
    # Backward-compatible field names; literal_checks below records the six canonical fields.
    checks = dict(zip(('right_of_l','horizontal_distance','direction_of_displacement',
                       'both_south_visible_east_edges','same_positive_glue_type','vertical_distance'),
                      canonical_checks.values()))
    dx, dy = literal['delta']
    K = len({tile.faces for tile in system.types.values()})
    required_ell2 = 2 * K * (3 * m + 1) + 2 * m + 3
    hypotheses = {name: _hypothesis(value) for name, value in checks.items()}
    hypotheses.update({
        'legal_seed_rooted_path': _hypothesis(legal['status'] == 'MATCH'),
        'h_successful': _hypothesis(path[-1][0][1] == zone.h and
                                    all(p[1] != zone.h for p, _ in path[:-1])),
        'temperature_one': _hypothesis(system.temperature == 1),
        'printed_l': _hypothesis(ell2 == required_ell2, status='relaxed' if relaxed_l else 'exact',
                                 ell2=ell2, required_ell2=required_ell2),
        'global_no_escape': _hypothesis(None, status='unverified'),
        'simulation_of_target': _hypothesis(None, status='unverified'),
    })
    return {'status': ('YES' if literal['holds'] else 'NO') if crossing is not None else 'UNKNOWN',
            'geometry_status': 'YES' if literal['geometry_holds'] else 'NO', 'checks': checks,
            'i': i, 'j': j, 'delta': (dx, dy), 'ell2': ell2, 'sign': literal['sign'], 'extra_restrictions': [],
            'relaxed_l': relaxed_l, 'hypotheses': hypotheses,
            'literal_checks': canonical_checks, 'visible_ell_crossing_available': crossing is not None,
            'literal_pair_status': literal['literal_pair_status'],
            'weaker_class': None if crossing is not None else 'six geometric fields under an explicitly chosen orientation; actual ell crossing unavailable',
            'legacy_check_names': 'right/east names mean sign-oriented side/direction; see sign and literal_checks',
            'scope': ('direct Lemma 5.8 pair fields; no claim of all lemma premises' if crossing is not None else
                      'GEOMETRY ONLY: geometry_status describes six fields, not a literal Lemma 5.8 pair; crossing unavailable')}
