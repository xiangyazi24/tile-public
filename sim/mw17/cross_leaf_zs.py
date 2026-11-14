"""Fixed local cross-leaf controls; no frame or physical-H claim is implicit.

The 126 geometry is transcribed as data and compiled by the maintained compiler.
Its historical engine is never imported. All calls use one immutable enumerated
local domain. A missing REP or non-GOOD call invalidates call totality.
"""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import signal
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = 'sim.mw17'

from . import actual_history, engine, history, hosts, observe, ord2, shift4_zs
from .copied_period import compile_host, expand
from ..core import replay_literal


def named(points, prefix, ends=None):
    return [(p, (ends or {}).get(p, prefix + str(i))) for i, p in enumerate(points)]


def join(*parts):
    out = []
    for part in parts:
        out.extend(part[1:] if out and part and out[-1] == part[0] else part)
    return out


def p9_126(repair='baseline'):
    """Literal 126 geometry, optionally one fixed stable seed-blocker repair."""
    P = named(expand([(-2, 2), (31, 2)]), 'P', {(-2, 2): 'F', (31, 2): 'M'})
    A = named(expand([(-2, 2), (-2, 3), (31, 3), (31, 2)]), 'A', {(-2, 2): 'F', (31, 2): 'M'})
    common = named(expand([(31, 2), (31, -1), (30, -1), (30, 1), (-1, 1), (-1, 0), (0, 0)]),
                   'C', {(31, 2): 'M', (0, 0): 'T0'})
    row = [((x, 0), 'T' + str(x)) for x in range(13)]
    row += [((x, 0), 'T' + str(x - 9)) for x in range(13, 22)] + [((22, 0), 'B22')]
    tail = named(expand([(22, 0), (22, -2), (80, -2), (80, 30)]), 'O', {(22, 0): 'B22'})
    words = {n: join(w, common, row, tail) for n, w in [('P', P), ('A', A)]}
    branches = []
    for r in range(2):
        first = named(expand([(6, 0), (6, -1), (21, -1), (21, -4)]), 'V%d_' % r, {(6, 0): 'T6'})
        suffix = repair == 'suffix-repair'
        y = -8 if suffix else -4
        route = ([(21, -4), (22, -4), (22, -6), (81, -6), (81, -9),
                  (80, -9), (80, -7), (39, -7), (39, -8)] if suffix else
                 [(21, -4), (22, -4), (22, -2), (81, -2), (81, -5),
                  (80, -5), (80, -3), (39, -3), (39, -4)])
        detour = named(expand(route), 'D%d_' % r,
                       {(21, -4): first[-1][1], (39, y): 'U%d_0' % r})
        urow = [((39 + x, y), 'U%d_%d' % (r, x)) for x in range(13)]
        urow += [((x, y), 'U%d_%d' % (r, x - 48)) for x in range(52, 61)]
        urow += [((61, y), 'B%d_61' % r)]
        utail = named(expand([(61, y), (61, y - 2), (90, y - 2), (90, 30)]), 'W%d_' % r,
                      {(61, y): 'B%d_61' % r})
        branches.append(join(first, detour, urow, utail))
    for n in ('P', 'A'):
        w = words[n]
        k = w.index(((6, 0), 'T6'))
        for r, branch in enumerate(branches):
            words['S_%s%d' % (n, r)] = w[:k + 1] + branch[1:]
        y = named(expand([(18, 0), (18, -3), (39, -3), (39, 4), (90, 4), (90, 30)]),
                  'Y', {(18, 0): 'T9'})
        k = w.index(((18, 0), 'T9'))
        words['Y' + n] = w[:k + 1] + y[1:]
    seed = [((-3, 2), 'Z')]
    bonds = []
    if repair in ('seed-block', 'suffix-repair'):
        cells = expand([(-3, 2), (-4, 2), (-4, -8), (4, -8), (4, -1)])[1:]
        seed += [(p, 'SB' + str(i)) for i, p in enumerate(cells)]
        bonds = [(i, i + 1) for i in range(len(seed) - 1)]
    elif repair != 'baseline':
        raise ValueError('unknown fixed repair')
    model = compile_host('497-126-' + repair, words, {n: 0 for n in words}, seed, bonds,
                         {'m': 3, 'h': 30, 'ell2': 1, 'zone': {'kind': 'box', 'box': [-10, 140, -12, 40]}},
                         {}, designate=False, scope='LOCAL control; uncalibrated frame; no confinement claim')
    model['rank'] = {t: i for i, t in enumerate(sorted(model['table_NESW']))}
    model['code_exception_words'] = [model['paths'][n] for n in ('S_P0', 'S_A1', 'S_P1', 'S_A0')]
    return model


def system(model):
    S = shift4_zs.system(model)
    exceptions = {tuple(hosts._word(w)): i for i, w in enumerate(model.get('code_exception_words', []))}
    def code(word):
        if tuple(word) in exceptions:
            return (exceptions[tuple(word)],)
        return (4 + int.from_bytes(b'\x01' + json.dumps(word, separators=(',', ':')).encode(), 'big'),)
    S.code = code
    return S


def p1_control(receipt, repair):
    """Two fixed controls; rank swap keeps the full inventory and input H."""
    audit = json.loads(Path(receipt).read_text())['result']['endpoint_audit']
    model = json.loads(json.dumps(audit['model']))
    if repair == 'remove-J':
        del model['table_NESW']['J']
        del model['rank']['J']
        model['paths'] = {str(i): [[p[0], p[1], t] for p, t in audit['catalog']['census']['words'][i]['path']]
                          for i in (0, 2)}
    elif repair == 'rank-swap':
        model['rank']['J'], model['rank']['P12_00'] = model['rank']['P12_00'], model['rank']['J']
    else:
        raise ValueError('unknown P1 control')
    model['id'] = '497-' + model['id'] + '-' + repair
    model['K'] = len({tuple(row) for row in model['table_NESW'].values()})
    model['designated_pairs'] = {}
    model['scope'] = 'LOCAL fixed control; original seed above h; no frame claim'
    return model


def disjoint_union(receipt, h, suffix=False):
    """One fixed independent-components control; its unmet frame stays explicit."""
    old = json.loads(Path(receipt).read_text())['result']['endpoint_audit']['model']
    small = p9_126('suffix-repair' if suffix else 'seed-block')
    shift = lambda w: [((x - 100, y), 'L_' + t) for x, y, t in w]
    seed = shift(old['seed'])
    added = expand([(-104, -4), (-104, -10), (4, -10), (4, -1)])[1:]
    seed += [(p, 'Bridge' + str(i)) for i, p in enumerate(added)]
    positions = {p: i for i, (p, _) in enumerate(seed)}
    bonds = [(i, positions[q]) for i, (p, _) in enumerate(seed)
             for q in ((p[0] + 1, p[1]), (p[0], p[1] + 1)) if q in positions]
    words = {'L_' + n: shift(w) for n, w in old['paths'].items()}
    starts = {n: positions[(-104, 0)] for n in words}
    approach = named(expand([(-103, -9), (-80, -9), (-80, 4), (-3, 4), (-3, 2)]),
                     'Approach', {(-3, 2): 'Z'})
    right = {}
    for n, raw in small['paths'].items():
        w = [((x, y), t) for x, y, t in raw]
        end = next(i for i, (p, _) in enumerate(w) if p[1] == h)
        right[n] = approach + w[:end + 1]
        words['R_' + n] = right[n]
        starts['R_' + n] = positions[(-104, -9)]
    m = compile_host('497-independent-union-h' + str(h), words, starts, seed, bonds,
        {'m': 1, 'h': h, 'ell2': -205, 'zone': {'kind': 'box', 'box': [-110, 140, -12, max(7, h)]}},
        {}, designate=False, scope='Independent-component LOCAL control, no full-frame claim')
    left_order = sorted(old['rank'], key=old['rank'].get)
    order = ['L_' + t for t in left_order] + [t for t in m['table_NESW'] if not t.startswith('L_')]
    m['rank'] = {t: i for i, t in enumerate(order)}
    tri = lambda w: [[p[0], p[1], t] for p, t in w]
    m['code_exception_words'] = [tri(right[n]) for n in ('S_P0', 'S_A1', 'S_P1', 'S_A0')]
    return m


def equal_type(S, a, b):
    return all(S.types[a][d] == S.types[b][d] for d in 'NESW')


def first_conflict(S, E, native):
    positions = dict(native)
    return next((i for i, (p, t) in enumerate(E)
                 if p in positions and not equal_type(S, t, positions[p])), None)


def separator_witnesses(S, EW, EP, P, *, cP, kP, cW):
    """Static full-word test, never an assertion that EW is actually installed."""
    native = dict(P)
    rows = []
    for b, (p, t) in enumerate(EP):
        if b > cP:
            break
        for a, (q, u) in enumerate(EW):
            if p != q or equal_type(S, t, u):
                continue
            conflicts = p in native and not equal_type(S, u, native[p])
            rows.append({'a': a, 'b': b, 'position': p, 'owner': u, 'request': t,
                         'cP': cP, 'kP': kP, 'cW': cW, 'a_le_cW': a <= cW,
                         'b_gt_kP': b > kP, 'owner_on_native_P': p in native,
                         'owner_conflicts_native_P': conflicts,
                         'branch': 'NATIVE_CONFLICT' if conflicts else
                         'BEFORE_C_OFF_NATIVE' if b < cP and p not in native else
                         'AT_C_NATIVE_EQUAL' if b == cP and p in native else 'OTHER'})
    return rows


def leaf_chronology(S, D, calls, first_index=None):
    """Stable leaf-priority sort of the actual printed order; maximal core replay."""
    entries = {r.get('catalog_index', r.get('index')): r for r in calls}
    printed = engine.order_H(S, [{'path': w} for w in D])
    order = sorted(printed, key=lambda item: {'P8a': 0, 'P4': 1, 'P9': 2}[
        entries[item[0]]['certificate']['leaf']])
    if first_index is not None:
        order = [r for r in order if r[0] == first_index] + [r for r in order if r[0] != first_index]
    alpha = dict(S.physical_system.seed)
    owners = {p: {'kind': 'SEED', 'type': t} for p, t in alpha.items()}
    rows = []
    prior = []
    for rank, (index, P, g) in enumerate(order):
        cert = entries[index]['certificate']
        E = hosts._word(cert['E'])
        cP = first_conflict(S, E, P)
        before_blocked = [not observe._compatible(S, alpha, Q) for Q in prior]
        row = {'rank': rank, 'index': index, 'leaf': cert['leaf'], 'cP': cP,
               'kP': cert['k'], 'prior_processed_blocked': before_blocked,
               'all_prior_processed_blocked': all(before_blocked)}
        if not observe._compatible(S, alpha, P):
            row['action'] = 'SKIP_INCOMPATIBLE'
        else:
            replay = replay_literal(S.physical_system, E, initial=alpha)
            stop = replay['stop']
            row.update(action='REPLAY', stop=stop, retained_word=replay['retained_word'],
                       retained_count=len(replay['retained_word']),
                       fresh_births=sum(e['action'] == 'GROW' for e in replay['events']))
            if stop and stop['position'] in owners:
                row['stop_owner'] = owners[stop['position']]
            for event in replay['events']:
                if event['action'] == 'GROW':
                    owners[event['position']] = {'kind': 'REPLAY', 'rank': rank, 'index': index,
                        'leaf': cert['leaf'], 'a': event['index'], 'cW': cP,
                        'type': event['requested_type']}
            alpha = replay['assembly']
            row['own_conflict_after_replay'] = not observe._compatible(S, alpha, P)
            row['compatible_catalog_after'] = [n for n, Q in enumerate(D)
                                               if observe._compatible(S, alpha, Q)]
        rows.append(row)
        prior.append(P)
    static = []
    for ix, (_, W, _) in enumerate(order):
        wi = order[ix][0]; wc = entries[wi]['certificate']; EW = hosts._word(wc['E'])
        for pi, P, _ in order[ix + 1:]:
            pc = entries[pi]['certificate']
            if wc['leaf'] == pc['leaf']:
                continue
            EP = hosts._word(pc['E'])
            mismatch = separator_witnesses(S, EW, EP, P,
                cP=first_conflict(S, EP, P), kP=pc['k'], cW=first_conflict(S, EW, W))
            bad = [r for r in mismatch if not r['owner_conflicts_native_P']]
            if bad:
                static.append({'earlier': wi, 'current': pi,
                               'cell': wc['leaf'] + '->' + pc['leaf'],
                               'first_failure': bad[0], 'failure_count': len(bad),
                               'scope': 'FULL_WORD_STATIC; may be absent from actual retained history'})
    return {'order_scope': 'LEAF_ORDER' if first_index is None else 'FIXED_ALTERNATIVE_P9_FIRST_NOT_LEAF_ORDER',
            'printed_order': [i for i, _, _ in printed],
            'LEAF_ORDER': [i for i, _, _ in order], 'steps': rows,
            'static_separator_failures': static,
            'final_all_blocked': all(not observe._compatible(S, alpha, Q) for Q in D)}


def probe(model, checkpoint):
    S = system(model)
    classes = {}
    for t, faces in S.types.items():
        classes.setdefault(tuple(faces[d] for d in 'NESW'), []).append(t)
    aliases = [ts for ts in classes.values() if len(ts) > 1]
    out = {'model': model, 'scope': 'exact local catalog only; frame and physical-H unpaid',
           'calls': [], 'full_type_alias_classes': aliases,
           'status': 'UNKNOWN_IN_PROGRESS'}
    if aliases:
        out['status'] = 'UNKNOWN_SYMBOLIC_PHYSICAL_ALIAS_MISMATCH'
        return out
    c = actual_history.local_first_height(S, node_cap=30000, seconds=1, max_words=200)
    out['census'] = c
    checkpoint(out)
    if c['status'] != 'COMPLETE_LOCAL_H':
        return out
    D = tuple(r['path'] for r in c['words'])
    for i, w in enumerate(D):
        pairs = engine.rep_pairs(S, w, S.m)[0]
        entry = {'index': i, 'length': len(w), 'REP_count': len(pairs)}
        if pairs:
            p = min(pairs, key=lambda p: (p['j'], p['i']))
            cert, bound = history.lemma_510_bounded(S, D, w, p, bounds=(60,))
            entry.update(pair=p, certificate=cert, period_bound=bound, good=ord2.good(cert))
        out['calls'].append(entry)
        checkpoint(out)
    out['all_calls_GOOD'] = bool(D) and all(r.get('good') for r in out['calls'])
    out['status'] = 'COMPLETE_ALL_GOOD_LOCAL_CALLS' if out['all_calls_GOOD'] else 'CALL_DOMAIN_FAILED_OR_EMPTY'
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--repair', choices=['baseline', 'seed-block', 'suffix-repair', 'P1-remove-J', 'P1-rank-swap', 'union-h7', 'union-h5', 'suffix-union-h5'], default='baseline')
    p.add_argument('--P1-receipt', type=Path)
    p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    if args.out.exists():
        raise FileExistsError(args.out)
    resource.setrlimit(resource.RLIMIT_CPU, (9, 10))
    signal.alarm(40)
    start = time.process_time()
    source = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    def save(out):
        out['source_sha256'] = source
        out['cpu_seconds'] = time.process_time() - start
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(out, separators=(',', ':')))
    if args.repair.startswith('P1-'):
        model = p1_control(args.P1_receipt, args.repair[3:])
    elif args.repair.startswith('union-'):
        model = disjoint_union(args.P1_receipt, int(args.repair[-1]))
    elif args.repair == 'suffix-union-h5':
        model = disjoint_union(args.P1_receipt, 5, suffix=True)
    else:
        model = p9_126(args.repair)
    save(probe(model, save))


if __name__ == '__main__':
    main()
