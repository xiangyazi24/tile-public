"""Executable MW17 premise table, independent of supplied success flags.

HOLDS means checked literally. RELAXED names a changed assumption and checks
its finite consequences directly. Missing evidence is FAILS. No simulation
claim follows from these finite checks: the induction consumes containment.
"""
from collections import Counter, defaultdict

from ..core import validate_word
from ..core.physical import positive_successors, semantic_hash
from . import engine, harness
from .zone_admission import FlippedLZone


def result(status, reason, **evidence):
    if status not in ('HOLDS', 'RELAXED', 'FAILS', 'UNKNOWN'):
        raise ValueError('invalid premise status')
    return {'status': status, 'reason': reason, **evidence}


def _node(system, value):
    p, t = value
    p = tuple(p)
    if len(p) != 2 or any(type(x) is not int for x in p):
        raise ValueError('invalid lattice position')
    return p, system.aliases[t]


def _word(system, value):
    return tuple(_node(system, n) for n in value)


def _members(H):
    return H.get('members', []) if isinstance(H, dict) else H


def _item(item):
    return ((item['original_H_id'], item['word'], item.get('visible_crossing'))
            if isinstance(item, dict) else item)


def _certificate(system, zone, admission):
    """Recheck closure/trie edges against the installed physical inventory.

    Caps and queue_exhausted/status booleans supply no evidence. A trie must
    contain every fresh-coordinate positive continuation at every node.
    """
    if system.dimension != 2 or system.temperature != 1:
        raise ValueError('certificate requires dimension two and temperature one')
    if not system.seed_validation['seed_stable']:
        raise ValueError('unstable full seed')
    if admission.get('system_hash') != semantic_hash(system):
        raise ValueError('missing or mismatched physical system hash')
    cert = admission.get('certificate') or {}
    kind = cert.get('kind')
    roots = set(system.seed.items())
    if kind == 'finite_positive_position_type_closure':
        states = {_node(system, n) for n in cert['states']}
        if set(_node(system, n) for n in cert['roots']) != roots:
            raise ValueError('closure roots differ from full seed')
        if not roots <= states or not all(zone(p) for p, _ in states):
            raise ValueError('missing root or state outside zone')
        supplied = {(_node(system, a), _node(system, b)) for a, b in cert['edges']}
        actual = {(a, _node(system, b)) for a in states for b in positive_successors(system, a)}
        if supplied != actual or any(b not in states for _, b in actual):
            raise ValueError('positive closure has missing/extra edge or successor')
        # Extra unreachable states do not weaken this containment proof.
        return {'kind': kind, 'states': states}
    if kind != 'finite_complete_simple_seed_path_trie':
        raise ValueError('no supported finite exhausted certificate')
    records = cert['records']
    nodes, parents, children, occupied = [], [], defaultdict(set), []
    root_nodes = []
    for i, rec in enumerate(records):
        node = _node(system, (rec['position'], rec['type']))
        parent = rec['parent']
        if not zone(node[0]):
            raise ValueError('trie record outside zone at index ' + str(i))
        if parent is None:
            if node not in roots:
                raise ValueError('trie root not in seed')
            root_nodes.append(node)
            used = frozenset(system.seed)
        else:
            if type(parent) is not int or not 0 <= parent < i:
                raise ValueError('trie parent is not an earlier record')
            if node[0] in occupied[parent]:
                raise ValueError('trie revisits occupied site')
            if node not in set(positive_successors(system, nodes[parent])):
                raise ValueError('trie child has no positive bond')
            if node in children[parent]:
                raise ValueError('duplicate trie child')
            children[parent].add(node)
            used = occupied[parent] | {node[0]}
        nodes.append(node)
        parents.append(parent)
        occupied.append(used)
    if Counter(root_nodes) != Counter(roots):
        raise ValueError('trie roots do not equal full seed exactly')
    for i, node in enumerate(nodes):
        expected = {n for n in positive_successors(system, node) if n[0] not in occupied[i]}
        if expected != children[i]:
            raise ValueError('trie missing/extra continuation at index ' + str(i))
    return {'kind': kind, 'nodes': nodes, 'parents': parents}


def check_zone(system, zone, admission, *, h):
    try:
        if h != zone.h:
            return result('FAILS', 'success line differs from h=10m', actual_h=h, required_h=zone.h)
        checked = _certificate(system, zone, admission)
        return result('HOLDS', 'global containment independently verified from finite certificate',
                      certificate_kind=checked['kind'], geometry=zone.metadata())
    except (ValueError, KeyError, TypeError, IndexError) as exc:
        return result('FAILS', 'global containment certificate rejected', witness=str(exc))


def _exact_h(system, zone, checked):
    """Exhaust every simple positive path to its first h, with no search caps."""
    found = {}
    if checked['kind'] == 'finite_complete_simple_seed_path_trie':
        nodes, parents = checked['nodes'], checked['parents']
        for i, node in enumerate(nodes):
            if node[0][1] != zone.h:
                continue
            path, cursor = [], i
            while parents[cursor] is not None:
                path.append(nodes[cursor])
                cursor = parents[cursor]
            path.reverse()
            if not path or any(p[1] == zone.h for p, _ in path[:-1]):
                continue
            found.setdefault(tuple(path), nodes[cursor][0])
    else:
        pending = [(root, (), frozenset(system.seed), root[0]) for root in system.seed.items()]
        while pending:
            node, path, used, parent = pending.pop()
            for nxt in positive_successors(system, node):
                if nxt[0] in used:
                    continue
                candidate = path + (nxt,)
                if nxt[0][1] == zone.h:
                    found.setdefault(candidate, parent)
                else:
                    pending.append((nxt, candidate, used | {nxt[0]}, parent))
    return found


def check_complete_h(system, zone, H, admission):
    try:
        exact = _exact_h(system, zone, _certificate(system, zone, admission))
        supplied = set()
        for index, member in enumerate(_members(H)):
            path = _word(system, member['path'])
            parent = tuple(member['seed_parent'])
            if validate_word(system, (parent, system.seed[parent]), path).get('status') != 'MATCH':
                return result('FAILS', 'H member physical replay mismatch', member=index)
            if not path or path[-1][0][1] != zone.h or any(p[1] == zone.h for p, _ in path[:-1]):
                return result('FAILS', 'member violates Definition 5.7', member=index)
            supplied.add(path)
        missing, extra = set(exact) - supplied, supplied - set(exact)
        if missing or extra:
            return result('FAILS', 'supplied H differs from uncapped exact enumeration',
                          exact_count=len(exact), supplied_count=len(supplied),
                          missing_witness=next(iter(missing), None), extra_witness=next(iter(extra), None))
        return result('HOLDS', 'H equals every first-h simple seed-rooted seed-disjoint path; no enumeration caps',
                      exact_count=len(exact), supplied_count=len(supplied),
                      identity='physical typed positioned words; seed-parent multiplicity is not a distinct paper path',
                      path_convention='seed-rooted and seed-disjoint; full printed path-set normalization is not proved')
    except (ValueError, KeyError, TypeError, IndexError) as exc:
        return result('FAILS', 'complete-H evidence rejected', witness=str(exc))


def receiver_profiles_match(system, path, pair):
    """Compare complete physical receiver profiles, not sender glue labels."""
    if not pair:
        return False
    try:
        i, j = pair['i'], pair['j']
        if not (type(i) is int and type(j) is int and 0 <= i < j < len(path)-1):
            return False
        return (system.types[system.aliases[path[i+1][1]]].faces ==
                system.types[system.aliases[path[j+1][1]]].faces)
    except (KeyError, TypeError, IndexError):
        return False


def check_pairs(system, zone, H, items, calls, *, ell2, require_receiver_equality=False, require_after_ell=False):
    """The shared literal six-condition predicate for every selected native pair.

    Stronger receiver/after-ell guards are explicit extra restrictions, not Lemma5.8.
    """
    try:
        members = _members(H)
        normalized = [_item(it) for it in items]
        ids = [it[0] for it in normalized]
        if Counter(ids) != Counter(range(len(members))):
            return result('FAILS', 'native order omits or duplicates H members',
                          missing_native_ids=sorted(set(range(len(members))) - set(ids)), actual_ids=ids)
        by_pos = defaultdict(list)
        for call in calls:
            pos = call['item_pos']
            if type(pos) is not int or not 0 <= pos < len(normalized):
                raise ValueError('selected pair references absent native item')
            by_pos[pos].append(call)
        rows = []
        for pos, (hid, raw, _) in enumerate(normalized):
            path = _word(system, raw)
            if path != _word(system, members[hid]['path']):
                return result('FAILS', 'ordered native differs from H member', native_id=hid)
            if not by_pos[pos]:
                return result('FAILS', 'native has no selected Lemma 5.8 pair', native_id=hid, item_pos=pos)
            parent = tuple(members[hid]['seed_parent'])
            if validate_word(system, (parent, system.seed[parent]), path).get('status') != 'MATCH':
                return result('FAILS', 'native physical replay mismatch', native_id=hid)
            g = engine.ell_glue(path, ell2)
            if g is None:
                return result('FAILS', 'native has no visible crossing on actual ell', native_id=hid)
            eps = g['sign']
            for call in by_pos[pos]:
                pair = call['pair']; i, j = pair['i'], pair['j']
                if not (type(i) is int and type(j) is int and 0 <= i < j < len(path)-1):
                    raise ValueError('invalid selected edge indices')
                dx = path[j][0][0] - path[i][0][0]
                dy = path[j][0][1] - path[i][0][1]
                if 'delta' in pair and tuple(pair['delta']) != (dx, dy):
                    return result('FAILS', 'selected pair displacement metadata differs from actual native',
                                  native_id=hid, expected_delta=(dx,dy), supplied_delta=pair['delta'])
                literal = engine.literal_pair_checks(system,path,i,j,m=zone.m,ell2=ell2)
                checks = dict(literal['checks'])
                checks['h_successful'] = bool(path) and path[-1][0][1]==zone.h and all(p[1]!=zone.h for p,_ in path[:-1])
                restrictions = list(pair.get('extra_restrictions', []))
                if require_receiver_equality or 'receiver_full_profile_equality' in restrictions:
                    if 'receiver_full_profile_equality' not in restrictions:
                        restrictions.append('receiver_full_profile_equality')
                    checks['extra_receiver_full_profile_equality'] = receiver_profiles_match(system,path,pair)
                if require_after_ell or 'indices_after_selected_ell_crossing' in restrictions:
                    if 'indices_after_selected_ell_crossing' not in restrictions:
                        restrictions.append('indices_after_selected_ell_crossing')
                    checks['extra_indices_after_selected_ell_crossing'] = i > g['index'] and j > g['index']
                row = {'native_id':hid,'item_pos':pos,'i':i,'j':j,'sign':eps,'checks':checks,'delta':(dx,dy),'extra_restrictions':restrictions}
                rows.append(row)
                if not all(checks.values()):
                    return result('FAILS', 'selected native pair violates Lemma 5.8', witness=row)
        return result('HOLDS', 'literal Lemma 5.8 conclusions 1-6 checked for every selected native pair at actual ell',
                      native_count=len(normalized), selected_pair_count=len(rows), pairs=rows,
                      extra_restrictions=sorted({x for row in rows for x in row['extra_restrictions']}))
    except (ValueError, KeyError, TypeError, IndexError, AssertionError) as exc:
        return result('FAILS', 'pair evidence rejected', witness=str(exc))


def check_ell(system, zone, ell2, pairs):
    required = 2*len({t.faces for t in system.types.values()})*(3*zone.m+1)+2*zone.m+3
    if type(ell2) is not int or ell2 % 2 != 1:
        return result('FAILS', 'ell must be a half-integer vertical line', actual_ell2=ell2)
    if ell2 == required:
        return result('HOLDS', 'literal Lemma 5.8 line', actual_ell2=ell2, required_ell2=required)
    return result('RELAXED', 'ell replaced by supplied half-integer; pair consequences are separately checked',
                  weakening='omit printed pigeonhole line placement', actual_ell2=ell2, required_ell2=required,
                  direct_consequences='pair', pair_consequences_status=pairs['status'],
                  native_count=pairs.get('native_count'), weaker_class='supplied half-integer ell, without printed pigeonhole placement')


def check_arm(system, zone, zone_check, complete_h, pairs):
    required = 10*len({t.faces for t in system.types.values()})
    if zone.N == required:
        return result('HOLDS', 'literal N=10|U|', actual_N=zone.N, required_N=required)
    if any(r['status'] != 'HOLDS' for r in (zone_check, complete_h, pairs)):
        return result('FAILS', 'changed arm placement has unverified containment/H/pair consequences', actual_N=zone.N, required_N=required)
    return result('RELAXED', 'N replaced by supplied value; containment, exact H and pair conclusions checked directly',
                  weakening='omit N=10|U| placement and simulation-width inference', actual_N=zone.N, required_N=required,
                  direct_consequences=['zone','complete-H','pair'])


def check_seed(system, zone):
    outside = [p for p in system.seed if not (0<=p[0]<zone.m and 0<=p[1]<zone.m)]
    stable = system.seed_validation['seed_stable']
    if outside or not stable:
        return result('FAILS', 'seed outside origin supertile or unstable', outside_positions=outside, stable=stable)
    return result('HOLDS', 'full seed lies in origin m by m supertile and is stable', stable=True)


def check_simulation(zone_check, system=None, zone=None, admission=None):
    evidence = {'witness': 'no representation/function/dynamics simulation certificate'}
    if system is not None and zone is not None and admission is not None:
        try:
            checked = _certificate(system, zone, admission)
            nodes = checked.get('states', checked.get('nodes', []))
            support = {p for p, _ in nodes}
            evidence = {'witness': 'finite globally reachable support cannot represent the unbounded target arm at fixed finite scale',
                        'finite_support_size': len(support),
                        'max_reachable_y': max(p[1] for p in support),
                        'certificate_kind': checked['kind']}
        except (ValueError, KeyError, TypeError, IndexError):
            pass
    return result('FAILS' if 'finite_support_size' in evidence else 'UNKNOWN', 'full simulation hypothesis is not established; the paper impossibility theorem fixes N=10|U|',
                  **evidence,
                  induction_consumes='Cases 1-3 use global no-escape in the flipped-L zone',
                  outside_induction='target path existence and terminal-shape obligations also belong to full simulation',
                  consumed_consequence_status=zone_check['status'])


def evaluate_system(description, admission, H, items, calls, schedule):
    """Build the nine-entry table for one installed system and literal schedule."""
    try:
        description = harness.resolve(description)
        S = harness.from_json(description)
        z = description['zone']
        if z.get('kind') != 'flippedL' or z.get('m') != description['m']:
            raise ValueError('description lacks the literal scaled flipped-L geometry')
        zone = FlippedLZone(z['m'], z['N']); physical = S.physical_system
    except (ValueError, KeyError, TypeError) as exc:
        return {name:result('FAILS','invalid installed system/frame',witness=str(exc)) for name in
                ('zone','complete-H','pair','ell','arm','E-construction','seed','order','simulation')}
    zone_r = check_zone(physical,zone,admission,h=description['h'])
    h_r = check_complete_h(physical,zone,H,admission)
    pair_r = check_pairs(physical,zone,H,items,calls,ell2=description['ell2'])
    from .premise_construction import check_e_construction, check_order
    # A caller's complete flag never upgrades the construction domain.
    verified_H = dict(H) if isinstance(H,dict) else {'members':H}
    verified_H['complete'] = h_r['status']=='HOLDS'
    return {'zone':zone_r,'complete-H':h_r,'pair':pair_r,
            'ell':check_ell(physical,zone,description['ell2'],pair_r),
            'arm':check_arm(physical,zone,zone_r,h_r,pair_r),
            'E-construction':check_e_construction(S,verified_H,items,calls),
            'seed':check_seed(physical,zone), 'order':check_order(S,verified_H,items,schedule),
            'simulation':check_simulation(zone_r,physical,zone,admission)}
