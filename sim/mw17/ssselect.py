#!/usr/bin/env python3
"""Lemma 2 selector of 20-pro-S4 (file name `ssselect.py`: a module called select.py would shadow the stdlib `select`
as soon as this directory is on sys.path).

Per class (lowest-glue height, sign) of the complete H: every member P has the domain Calls(P) of ALL its permitted calls =
every valid REP pair whose Lemma 5.10 call returns a record (leaf P4/P8a/P9; the P5/P8 semantics are engine2's, unchanged).
Edges come from the canonical test (ssgraph.canonical_edge, Lemma 1).  Backtracking "choose a sink last" with domain
filtering by Safe returns an acyclic choice vector plus order, or FAIL with the exhaustive certificate.  ONE-STEP (4.1) is
logged separately: its failure is an all-assignment obstruction, CLAIMED, with the full witness table (valid only when the
call lists are complete: `truncated_calls` false and no escape-only member).  On success the SS-ORDER schedule (SKIP +
reference replay, certificates fixed, classes combined by the coarse keys) is run and GB4 (final assembly conflicts with
every H member, nowhere-h, produced by replay) is checked.  Stdlib only.
python3 -I ssselect.py [--fixtures] [--validation] [--desc FILE.json]"""
from .provenance import recorded
import os, sys, json, argparse
from . import harness as H
from . import history as history
from . import ssgraph as ssgraph
X = H.X
RECORD_LEAVES = ('P4', 'P8a', 'P9')


def build_domains(ctx, max_pairs):
    items, pairs = ctx['items'], ctx['pairs']
    doms, info, truncated = {}, {}, False
    for pos, (n, P, g) in enumerate(items):
        calls, esc = [], 0
        for pi in range(min(len(pairs[pos]), max_pairs)):
            c = history._cert(ctx, pos, pi)
            if c.get('leaf') in RECORD_LEAVES:
                calls.append({'pi': pi, 'leaf': c['leaf'], 'E': c['E'], 'k': c['k'], 'cert': c})
            else:
                esc += 1
        if len(pairs[pos]) > max_pairs:
            truncated = True
        doms[pos] = calls
        info[pos] = {'H_index': n, 'pairs': len(pairs[pos]), 'permitted_calls': len(calls), 'escape_calls': esc}
    return doms, info, truncated


class Edges:
    def __init__(self, items, doms):
        self.items, self.doms, self.memo = items, doms, {}

    def edge(self, p, ci, a, di):
        key = (p, ci, a, di)
        if key not in self.memo:
            c, d = self.doms[p][ci], self.doms[a][di]
            self.memo[key] = ssgraph.canonical_edge(self.items[p][1], c['E'], c['k'], d['E'], d['k'])
        return self.memo[key]


def solve(X_, D, ed, memo, budget):
    """X_ tuple of remaining item positions, D {pos: tuple of call indices}.  -> (order list first..last, choice dict) or
    (None, certificate)."""
    if not X_:
        return [], {}, None
    key = (X_, tuple(D[p] for p in X_))
    if key in memo:
        return memo[key]
    budget[0] -= 1
    cert = []
    for p in X_:
        for ci in D[p]:
            rest = tuple(a for a in X_ if a != p)
            D2, blocked = {}, None
            for a in rest:
                keep = tuple(di for di in D[a] if ed.edge(p, ci, a, di) is None)
                if not keep:
                    blocked = a
                    break
                D2[a] = keep
            if blocked is not None:
                cert.append({'last': (p, ci), 'empty_domain_of': blocked,
                             'edge_witnesses': {di: ed.edge(p, ci, blocked, di) for di in D[blocked]}})
                continue
            if budget[0] <= 0:
                cert.append({'last': (p, ci), 'budget_exhausted': True})
                continue
            order, choice, sub = solve(rest, D2, ed, memo, budget)
            if order is not None:
                order = order + [p]
                choice = dict(choice)
                choice[p] = ci
                memo[key] = (order, choice, None)
                return memo[key]
            cert.append({'last': (p, ci), 'recursion_failed': sub})
    memo[key] = (None, None, cert)
    return memo[key]


def one_step(X_, D, ed):
    """ONE-STEP: exists (P,c) such that every other A has some d with Safe(P,c;A,d).  Returns (holds, witnessing (P,c) or table)."""
    table = []
    for p in X_:
        for ci in D[p]:
            bad = None
            for a in X_:
                if a == p:
                    continue
                if all(ed.edge(p, ci, a, di) is not None for di in D[a]):
                    bad = a
                    break
            if bad is None:
                return True, {'P': p, 'call': ci}
            table.append({'P': p, 'call': ci, 'target_A': bad,
                          'edge_witnesses_per_call_of_A': {di: ed.edge(p, ci, bad, di) for di in D[bad]}})
    return False, table


def crosscheck_all_calls(ctx, max_pairs=50):
    """Existential edge test (ssgraph.edge_witness) versus Lemma 1 canonical test, for EVERY ordered pair of permitted calls of
    different members of the same class.  Must agree edge for edge."""
    items = ctx['items']
    doms, _, _ = build_domains(ctx, max_pairs)
    n = bad = edges = 0
    dis = []
    for p, (np_, P, gp) in enumerate(items):
        for a, (na, A, ga) in enumerate(items):
            if p == a or (gp['y'], gp['sign']) != (ga['y'], ga['sign']):
                continue
            for ci, c in enumerate(doms[p]):
                for di, d in enumerate(doms[a]):
                    ex = ssgraph.edge_witness(P, c['E'], c['k'], d['E'], d['k']) is not None
                    cw = ssgraph.canonical_edge(P, c['E'], c['k'], d['E'], d['k']) is not None
                    n += 1
                    edges += ex
                    if ex != cw:
                        bad += 1
                        dis.append((p, ci, a, di, ex, cw))
    return {'ordered_call_pairs': n, 'edges': edges, 'disagreements': bad, 'agree': bad == 0, 'examples': dis[:5]}


@recorded
def run_schedule(S, items, certs, order):
    alpha = dict(S.seed)
    rows = []
    for st, pos in enumerate(order):
        n, P, g = items[pos]
        c = certs[pos]
        if X.conflicts(alpha, P):
            rows.append({'stage': st, 'item_pos': pos, 'action': 'SKIP', 'P_blocked_after': True})
            continue
        F, alpha = X.replay(S, alpha, c['E'])
        rows.append({'stage': st, 'item_pos': pos, 'action': 'REPLAY', 'leaf': c['leaf'], 'f_s': len(F) - 1, 'E_len': len(c['E']),
                     'complete': len(F) == len(c['E']), 'P_blocked_after': X.conflicts(alpha, P), 'alpha_size': len(alpha)})
    return {'rows': rows, 'final_alpha_size': len(alpha), 'nowhere_h': all(p[1] != S.h for p in alpha),
            'conflicts_every_H': all(X.conflicts(alpha, P) for n, P, g in items)}


@recorded
def run_select(S, ctx, max_pairs=50, node_budget=20000, edge_factory=None):
    """Full selector on a prepared context (history.prepare).  JSON-safe dict (E words are not included)."""
    if not ctx['H']:
        return {'status': 'NOT_APPLICABLE', 'reason': 'H empty'}
    items = ctx['items']
    doms, info, trunc = build_domains(ctx, max_pairs)
    ed = edge_factory(items, doms) if edge_factory else Edges(items, doms)   # SIM-D: optional Dret/Dfull edge test
    classes = {}
    for pos, (n, P, g) in enumerate(items):
        classes.setdefault((g['y'], g['sign']), []).append(pos)
    out = {'status': 'SUCCESS', 'truncated_calls': trunc, 'confined': not ctx['escapes'], 'members': info, 'classes': []}
    full_order, choice_all, certs_sel = [], {}, [None] * len(items)
    for cl in sorted(classes, key=lambda c: (-c[0], -c[1])):
        X_ = tuple(classes[cl])
        D = {p: tuple(range(len(doms[p]))) for p in X_}
        entry = {'class': list(cl), 'members': list(X_), 'domain_sizes': {p: len(D[p]) for p in X_}}
        empty = [p for p in X_ if not D[p]]
        if empty:
            entry.update(status='DOMAIN_EMPTY', empty_members=empty,
                         note='no permitted (non-escape) call for these members: not an edge obstruction, S4 Lemma 2 does not apply')
            out['classes'].append(entry)
            out['status'] = 'DOMAIN_EMPTY' if out['status'] == 'SUCCESS' else out['status']
            continue
        holds, w = one_step(X_, D, ed)
        entry['one_step'] = {'holds': holds, ('witness' if holds else 'table'): w}
        budget = [node_budget]
        order, choice, cert = solve(X_, D, ed, {}, budget)
        if order is None:
            entry['status'] = 'FAIL' if budget[0] > 0 else 'UNKNOWN(budget)'
            entry['certificate'] = cert
            out['status'] = 'FAIL' if entry['status'] == 'FAIL' and out['status'] in ('SUCCESS', 'DOMAIN_EMPTY') else (
                out['status'] if out['status'] != 'SUCCESS' else 'UNKNOWN')
            if not holds:
                complete = (not trunc) and all(info[p]['escape_calls'] == 0 for p in X_)
                entry['ONE_STEP_obstruction'] = {
                    'claim': 'CLAIMED all-assignment obstruction: every (P,c) has a target A all of whose permitted calls give an edge, so every '
                             'complete choice vector has a directed cycle (20-pro-S4 4.1); needs second-party reproduction; not a refutation of '
                             'Theorem 1.1',
                    'call_lists_exhaustive': complete}
        else:
            entry['status'] = 'SUCCESS'
            entry['order'] = order
            entry['choice'] = {p: doms[p][ci]['pi'] for p, ci in choice.items()}
            full_order += order
            for p, ci in choice.items():
                choice_all[p] = doms[p][ci]['pi']
                certs_sel[p] = doms[p][ci]['cert']
        out['classes'].append(entry)
    if out['status'] == 'SUCCESS':
        out['order'] = full_order
        out['choice'] = choice_all
        sch = run_schedule(S, items, certs_sel, full_order, internal_computation=True)
        out['ss_order_run'] = sch
        out['GB4'] = {'holds_in_this_instance': bool(sch['conflicts_every_H'] and sch['nowhere_h']),
                      'confined': out['confined'],
                      'note': 'GB4 conclusion is meaningful only if the instance is globally confined and the history complete'}
    return out


def brief(r):
    """A display projection of computation data, not a certified public claim."""
    if r.get('schema_version'):
        r = r['computation']
    b = {'status': r['status'], 'truncated_calls': r.get('truncated_calls'), 'confined': r.get('confined')}
    b['classes'] = [{'class': c['class'], 'status': c['status'], 'domain_sizes': c['domain_sizes'],
                     'one_step_holds': (c.get('one_step') or {}).get('holds'), 'order': c.get('order'), 'choice': c.get('choice'),
                     'ONE_STEP_obstruction': bool(c.get('ONE_STEP_obstruction'))} for c in r.get('classes', [])]
    if 'GB4' in r:
        b['GB4'] = r['GB4']
        b['order'] = r['order']
        b['choice'] = r['choice']
    return b


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixtures', action='store_true')
    ap.add_argument('--validation', action='store_true')
    ap.add_argument('--desc', nargs='*', default=[])
    ap.add_argument('--max-pairs', type=int, default=50)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__))
    jobs = []
    if a.fixtures:
        for fn in ('hd53.json', 'hd53eta.json', 'hd53-own-p8a-child.json', 'dot-s1.json'):
            jobs.append((fn, H.load(os.path.join(here, 'fixtures', fn))))
    if a.validation:
        from . import _g3_builder as G
        S0 = G.PC1()
        jobs.append(('PC1', H.to_json(S0, None)))
        for variant in ('T1', 'T2'):
            for order in (True, False):
                S0, _ = G.template(variant, 30, 10.5, order)
                jobs.append(('%s-N30-%s' % (variant, 'AP' if order else 'PA'), H.to_json(S0, {'kind': 'flippedL', 'm': 2, 'N': 30})))
    for f in a.desc:
        jobs.append((f, H.load(f)))
    allr = {}
    for name, d in jobs:
        S = H.from_json(d)
        ctx = history.prepare(S, d.get('m', 1), 2000000)
        r = run_select(S, ctx, a.max_pairs)
        r['computation']['crosscheck'] = crosscheck_all_calls(ctx, a.max_pairs) if ctx['H'] else None
        allr[name] = r
        b = brief(r)
        print('==', name, json.dumps(b, default=str)[:700])
        print('   canonical vs existential edge test (computation only):', r['computation']['crosscheck'])
    if a.out:
        H.dump(allr, a.out)


if __name__ == '__main__':
    main()
