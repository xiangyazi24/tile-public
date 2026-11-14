#!/usr/bin/env python3
"""Case 3 residual-search harness (SIM-A).  Stdlib only; run with python3 -I.

Wraps the maintained MW17 policy layer, promoted from the pinned engine2 oracle.
Physical matching delegates to sim.core; the frozen oracle is test-only data.
JSON description <-> System, canonical hash, bounded run and level classification.

Description (JSON-serialisable dict):
  name, h, ell2, m, note,
  types : {name: [N, E, S, W]}   (label string or null)
  seed  : {"x,y": type}
  rank  : {name: int}            (smaller = earlier in the type-only tie break, as engine2.System.rank)
  zone  : {"kind":"box","box":[x0,x1,y0,y1]} | {"kind":"flippedL","m":int,"N":int}
"""
import os, sys, json, time, hashlib, threading, ctypes, resource

HERE = os.path.dirname(os.path.abspath(__file__))
from . import engine as X
from .provenance import recorded
from ..core import seed_audit

SIDES = 'NESW'
LEVEL_NUM = {'L0': 0, 'L1': 1, 'L2': 2, 'L3': 3, 'L4loc': 3.5, 'L4': 4, 'L5loc': 4.5, 'L5': 5}
DEFAULT_EXCHANGE_CAP = 300000     # engine2 default is 3e6; lowered here (in memory only) so one eval stays bounded


class WallExceeded(BaseException):
    pass


# ---------------- zones ----------------
def make_zone(spec):
    if spec['kind'] == 'box':
        return None, tuple(spec['box'])
    if spec['kind'] == 'flippedL':
        m, N = spec['m'], spec['N']

        def z(p):
            bx, by = p[0] // m, p[1] // m
            return (0 <= bx <= N + 1 and -1 <= by <= 1) or (bx, by) == (-1, 0) or (N <= bx <= N + 2 and by >= 0)
        return z, None
    raise ValueError('unknown zone kind %r' % (spec,))


# ---------------- plan constants (S-P1 section 1) ----------------
def plan_values(K, m):
    """Paper h/ell; legacy wide-arm plan N=20(K+1), RELAXED versus paper N=10K.

    This helper is not a certificate of the literal theorem frame.
    """
    return {'h': 10 * m, 'ell2': 2 * K * (3 * m + 1) + 2 * m + 3, 'N': 20 * (K + 1)}


def full_row_identity(d):
    """Expose duplicate full profiles without merging names or rewriting ranks."""
    groups = {}
    for name, row in d['types'].items():
        groups.setdefault(tuple(row), []).append(name)
    aliases = [names for names in groups.values() if len(names) > 1]
    return {'named_types': len(d['types']), 'distinct_full_rows': len(groups),
            'duplicate_profiles': aliases, 'injective': not aliases}


def final_type_count(d):
    """Physical inventory size for every frame check, independent of plan mode.

    This counts full rows without changing legacy symbolic names or ranks.
    """
    return full_row_identity(d)['distinct_full_rows']


def validate_description(d):
    from ..core.versions import validate_versions
    validate_versions(d.get('versions', {}))
    for name, row in d['types'].items():
        if len(row) != 4:
            raise ValueError('expected complete NESW row: ' + name)
        if any(face is not None and (not isinstance(face, str) or not face) for face in row):
            raise ValueError('positive labels must be nonempty strings; blank is null; convert legacy numeric ports explicitly')
    audit = full_row_identity(d)
    if d.get('plan') and not audit['injective']:
        raise ValueError('plan=true has duplicate full tile rows: ' + repr(audit['duplicate_profiles']))
    return audit


def apply_plan(d):
    """Set h and ell2 in place from K = distinct full NESW rows.

    resolve() uses the same K for a symbolic zone N="plan"; an explicit N is
    preserved. The plan flag requests automatic reframing, not a different
    definition of physical inventory size. Names, aliases and ranks stay intact.
    """
    pv = plan_values(final_type_count(d), d.get('m', 1))
    d['h'], d['ell2'] = pv['h'], pv['ell2']
    return d


def resolve(d):
    """Copy of d with the symbolic plan zone size resolved; this is what from_json builds."""
    if d['zone'].get('kind') == 'flippedL' and d['zone'].get('N') == 'plan':
        d = dict(d)
        d['zone'] = dict(d['zone'], N=plan_values(final_type_count(d), d.get('m', 1))['N'])
    return d


def plan_constants(d):
    """Do the plan constants hold?  Reports each of h, ell_x, N (seed/frame conditions are NOT checked here)."""
    d = resolve(d)
    K, m = final_type_count(d), d.get('m', 1)
    pv = plan_values(K, m)
    z = d['zone']
    out = {'K': K, 'm': m, 'h': d['h'], 'ell_x': d['ell2'] / 2, 'required_h': pv['h'], 'required_ell_x': pv['ell2'] / 2,
           'seed_frame_checked': False, 'full_row_identity': full_row_identity(d),
           'frame_class': 'legacy wide-arm plan; literal theorem requires N=10K',
           'paper_required_N':10*K}
    out['h_ok'] = d['h'] == pv['h']
    out['ell_ok'] = d['ell2'] == pv['ell2']
    if z['kind'] == 'flippedL':
        out['N'], out['required_N_min'] = z['N'], pv['N']
        out['N_ok'] = z['N'] >= pv['N'] and z.get('m') == m
        out['paper_arm_status'] = 'HOLDS' if z['N']==10*K and z.get('m')==m else 'RELAXED'
    else:
        out['N_ok'] = False
        out['note'] = 'box zone: not the plan zone'
    out['holds'] = bool(out['h_ok'] and out['ell_ok'] and out['N_ok'])
    return out


# ---------------- JSON <-> System ----------------
def from_json(d):
    validate_description(d)
    d = resolve(d)
    zone, box = make_zone(d['zone'])
    types = {n: tuple(p) for n, p in d['types'].items()}
    seed = {tuple(int(c) for c in k.split(',')): v for k, v in d['seed'].items()}
    rank = {n: d['rank'][n] for n in types} if d.get('rank') else None
    system = X.System(d.get('name', 'sys'), types, seed, d['h'], d['ell2'], box=box, rank=rank,
                    note=d.get('note', ''), zone=zone, m=d.get('m', 1))
    # Retain the actual callable's frozen geometry for the literal entry point.
    from copy import deepcopy
    system.zone_description = deepcopy(d['zone'])
    return system


def to_json(S, zone_spec, name=None, note=None):
    """Description of an engine2.System.  zone_spec must be given (the System holds a lambda or a box)."""
    if zone_spec is None:
        assert S.zone is None and S.box is not None, 'zone spec required for a callable zone'
        zone_spec = {'kind': 'box', 'box': list(S.box)}
    return {'name': name or S.name, 'h': S.h, 'ell2': S.ell2, 'm': S.m, 'note': note if note is not None else S.note,
            'types': {n: [S.types[n][s] for s in SIDES] for n in S.types},
            'seed': {'%d,%d' % p: t for p, t in S.seed.items()},
            'rank': {n: S.rank[n] for n in S.types}, 'zone': zone_spec}


def normalise_rank(d):
    order = sorted(d['types'], key=lambda n: (d['rank'][n], n))
    d['rank'] = {n: i for i, n in enumerate(order)}
    return d


def canonical_form(d):
    """Rename-invariant (approximately) normal form: types sorted by (rank, port-pattern, seed use); labels renamed
    by first occurrence in that scan.  Conservative: equal forms are isomorphic systems; isomorphic systems whose
    types tie on (rank is a permutation, so never) may still differ only if ranks differ, hence none are missed."""
    names = sorted(d['types'], key=lambda n: (d['rank'][n], n))
    lab = {}
    tys = []
    for n in names:
        row = []
        for p in d['types'][n]:
            if p is None:
                row.append(0)
            else:
                lab.setdefault(p, len(lab) + 1)
                row.append(lab[p])
        tys.append(row)
    idx = {n: i for i, n in enumerate(names)}
    seed = sorted((k, idx[v]) for k, v in d['seed'].items())
    return [tys, seed, d['h'], d['ell2'], d.get('m', 1), d['zone']]


def canonical_hash(d):
    s = json.dumps(canonical_form(d), sort_keys=True, separators=(',', ':'))
    return hashlib.sha256(s.encode()).hexdigest()[:16]


def valid_seed(d):
    """Seed is a valid assembly: types exist, inside the zone, tiles connected by positive bonds, no zero-size."""
    if not d['seed']:
        return False
    try:
        S = from_json(d)
    except Exception:
        return False
    if any(t not in S.types for t in S.seed.values()):
        return False
    if any(not S.inbox(p) for p in S.seed):
        return False
    return seed_audit(S.physical_system)['seed_stable']


# ---------------- run with wall budget ----------------
def _run_in_thread(fn, wall, stack_mb=256):
    """Run fn() in a big-stack thread; raise WallExceeded in it after `wall` seconds (async exception)."""
    box = {}
    tid = []

    def target():
        tid.append(threading.get_ident())
        try:
            box['v'] = fn()
        except BaseException as e:   # noqa: BLE001 - WallExceeded and engine errors alike
            box['e'] = e
    old = threading.stack_size()
    threading.stack_size(stack_mb * 1024 * 1024)
    th = threading.Thread(target=target, daemon=True)
    try:
        th.start()
    finally:
        threading.stack_size(old)
    th.join(wall)
    if th.is_alive():
        ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(tid[0]), ctypes.py_object(WallExceeded))
        th.join(30)
        box.setdefault('e', WallExceeded())
    if 'e' in box:
        raise box['e']
    return box['v']


def maxrss_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / 1e6 if sys.platform == 'darwin' else r / 1e3


# ---------------- classification ----------------
def _scfpe_outputs(res):
    return (len(res['SCFPE_1_protected_departures']), len(res['SCFPE_2_exchanges_superset']),
            len(res.get('SCFPE_2_exchanges_kernel', [])), 1 if res['SCFPE_3_escape_in_alpha'] else 0)


def _is_target(res):
    a, b, c, e = _scfpe_outputs(res)
    return a == 0 and b == 0 and c == 0 and e == 0


def classify(rep):
    """-> dict(level, level_num, inconclusive, caps, outputs, notes) from an engine2 report."""
    caps, notes = [], []
    if rep['outcome'] == 'H empty' or rep['census']['H_count'] == 0:
        return {'level': 'L0', 'level_num': 0, 'inconclusive': False, 'caps': [], 'outputs': 0, 'notes': []}
    level = 'L1'
    cert_leaves = []
    for p in rep.get('paths', []):
        l = p['lemma_5_10']
        if isinstance(l, dict):
            cert_leaves.append(l.get('leaf'))
            if l.get('leaf') == 'ESCAPE' and 'period bound' in str(l.get('reason', '')):
                caps.append('lemma_510_period_bound')
    if any(x in ('P4', 'P8a', 'P9') for x in cert_leaves):
        level = 'L2'
    replayed = [h for h in rep.get('history', []) if 'f_s' in h]
    if level == 'L2' and len(replayed) >= 2:
        level = 'L3'
    outputs = 0
    res = rep.get('residual')
    locs = rep.get('local_residuals') or []
    best = level
    if locs and LEVEL_NUM['L4loc'] > LEVEL_NUM[best]:
        best = 'L4loc'
    for l in locs:
        outputs = sum(_scfpe_outputs(l))
        if l.get('SCFPE_2_capped'):
            caps.append('exchange_search_cap(local)')
        elif _is_target(l) and LEVEL_NUM['L5loc'] > LEVEL_NUM[best]:
            best = 'L5loc'
    if res is not None:
        outputs = sum(_scfpe_outputs(res))
        if LEVEL_NUM['L4'] > LEVEL_NUM[best]:
            best = 'L4'
        if res.get('SCFPE_2_capped'):
            caps.append('exchange_search_cap')
        elif _is_target(res):
            best = 'L5'
    if res is None and not locs:
        pass
    return {'level': best, 'level_num': LEVEL_NUM[best], 'inconclusive': bool(caps), 'caps': sorted(set(caps)),
            'outputs': outputs, 'notes': notes}


def summarise(rep):
    keep = {k: rep.get(k) for k in ('types', 'h', 'ell_x', 'm', 'schedule', 'census', 'completeness', 'outcome', 'seconds')}
    keep['history'] = [{k: v for k, v in h.items() if k != 'own_cut'} for h in rep.get('history', [])]
    keep['leaves'] = [(p['lemma_5_10'].get('leaf') if isinstance(p['lemma_5_10'], dict) else None) for p in rep.get('paths', [])]
    return keep


def _box_crossing_unknown(d, ctx):
    """A box (allocation envelope) crossing at a position that is still inside the declared true zone is UNKNOWN."""
    tz = d.get('true_zone')
    if not tz or not ctx['escapes']:
        return None
    zf, box = make_zone(resolve(dict(d, zone=tz))['zone'])
    inside = (lambda p: zf(p)) if zf else (lambda p: box[0] <= p[0] <= box[1] and box[2] <= p[1] <= box[3])
    if any(inside(p) for p in ctx['escape_last']):
        return 'box_crossing_inside_true_zone'
    return None


def status3(found, unknown_reasons, policy):
    if unknown_reasons:
        return 'UNKNOWN'
    if found:
        return 'FOUND'
    return 'EXHAUSTED-NONE'


@recorded
def evaluate(d, wall=60.0, census_cap=200000, exchange_cap=DEFAULT_EXCHANGE_CAP, skip=False, all_rep=False,
             max_pairs=8, max_assign=32, with_ss=True, keep_rep=False, lazy=True, with_conn=True, with_sel=True):
    """Run the engine2 semantics on description d (history.run_policy; pair-0 policy is cross-checked against
    engine2.run_instance by validate.py).  Result: status OK/CAP/WALL/ERROR, level, and the three-valued verdict
    status3 in {FOUND, EXHAUSTED-NONE, UNKNOWN} for the target (a global C-RES residual, L4/L5) within the declared
    class and REP-call policy.  Any cap (census, exchange_search, lemma_510 period bound, wall, assignment/pair
    caps) or a box crossing inside the true zone makes it UNKNOWN, never L5 and never EXHAUSTED-NONE."""
    from . import history, ssgraph
    history.REAL_EXCHANGE.__defaults__ = (None, exchange_cap)
    history.LAZY[0] = lazy
    t0 = time.time()
    out = {'hash': canonical_hash(d), 'types': len(d['types']), 'status': 'OK', 'plan_constants': plan_constants(d),
           'policy': 'all-rep(max_pairs=%d,max_assign=%d)' % (max_pairs, max_assign) if all_rep else 'first-pair (engine2)',
           'ss_cycle': False}
    components = [{'id':'ssgraph','required':with_ss,'status':'UNSUPPLIED'},
                  {'id':'connectors','required':with_conn,'status':'UNSUPPLIED'},
                  {'id':'ssselect','required':with_sel,'status':'UNSUPPLIED'}]
    out['required_components'] = components
    component = {c['id']:c for c in components}

    def fail(status, caps, **kw):
        out.update(status=status, level=None, level_num=-1, inconclusive=True, caps=caps, outputs=0, status3='UNKNOWN',
                   unknown_reasons=caps or [status], **kw)
        out['seconds'] = round(time.time() - t0, 3)
        return out
    try:
        S = from_json(d)
        reps, info, ctx = _run_in_thread(lambda: history.run_policy(S, d.get('m', 1), all_rep=all_rep, max_pairs=max_pairs,
                                                                   max_assign=max_assign, skip=skip, census_cap=census_cap), wall)
    except WallExceeded:
        return fail('WALL', ['wall'])
    except RuntimeError as e:
        if 'census cap' in str(e):
            return fail('CAP', ['census_cap'])
        return fail('ERROR', [], error=repr(e))
    except (AssertionError, KeyError, ValueError, IndexError, TypeError, RecursionError) as e:
        return fail('ERROR', [], error=repr(e))
    cls = [classify(r) for r in reps]
    caps = sorted({c for x in cls for c in x['caps']})
    unknown = list(caps)
    bc = _box_crossing_unknown(d, ctx)
    if bc:
        unknown.append(bc)
    if info['truncated']:
        unknown.append('rep_assignments_truncated')
    found_global = any(x['level'] in ('L4', 'L5') and not x['inconclusive'] for x in cls)
    bi = max(range(len(reps)), key=lambda i: (cls[i]['level_num'], not cls[i]['inconclusive']))
    best, rep = cls[bi], reps[bi]
    cyc_i = None
    if with_ss:
        try:
            ssg = [ssgraph.ssgraph(S, r['_ctx']['items'], r['_ctx']['certs']) if '_ctx' in r else None for r in reps]
            cyc_i = next((i for i, g in enumerate(ssg) if g and g['ss_cycle']), None)
            out['ssgraph'] = ssg[cyc_i if cyc_i is not None else bi]
            out['ss_cycle'] = cyc_i is not None
            component['ssgraph']['status'] = 'MATCH'
        except Exception as e:
            out['ssgraph'] = {'error': repr(e)}
            component['ssgraph']['status'] = 'ERROR'
            unknown.append('ssgraph_error')
    if with_conn and best['level_num'] >= 3.5 and '_ctx' in rep:
        try:
            from . import connectors
            cr = connectors.run_all(S, rep['_ctx'])
            for r_ in cr:                   # keep the printed record bounded
                ce = r_.get('component_ear')
                if ce and len(ce['negative']) > 200:
                    ce['negative_truncated_from'] = len(ce['negative'])
                    ce['negative'] = ce['negative'][:200]
            out['connectors'] = cr
            out['connectors_summary'] = connectors.summary(cr)
            component['connectors']['status'] = 'MATCH'
        except Exception as e:
            out['connectors'] = {'error': repr(e)}
            component['connectors']['status'] = 'ERROR'
            unknown.append('connectors_error')
    elif with_conn:
        component['connectors'].update(status='MATCH', scope='not applicable: no selected residual')
    if with_sel and best['level_num'] >= 3.5:
        try:
            from . import ssselect
            sel = ssselect.run_select(S, ctx, internal_computation=True)
            out['select'] = ssselect.brief(sel)
            if sel['status'] in ('FAIL', 'UNKNOWN'):
                out['select_full'] = sel
            incomplete = str(sel.get('status','')).startswith('UNKNOWN') or bool(sel.get('truncated_calls'))
            component['ssselect']['status'] = 'UNKNOWN' if incomplete else 'MATCH'
            if incomplete:
                unknown.append('ssselect_incomplete')
        except Exception as e:
            out['select'] = {'error': repr(e)}
            component['ssselect']['status'] = 'ERROR'
            unknown.append('ssselect_error')
    elif with_sel:
        component['ssselect'].update(status='MATCH', scope='not applicable: no selected residual')
    out.update({k: best[k] for k in ('level', 'level_num', 'caps', 'outputs', 'notes')})
    out['caps'] = caps
    out['inconclusive'] = bool(unknown)
    out['unknown_reasons'] = unknown
    out['status'] = 'CAP' if unknown else 'OK'
    out['status3'] = status3(found_global, unknown, out['policy'])
    out['assignments'] = info
    out['summary'] = summarise(rep)
    out['replay_krb'] = [dict(stage=q['stage'], **q['krb']) for q in rep.get('history', []) if 'krb' in q]
    out['summary']['ss_cycle'] = out['ss_cycle']
    out['outcome'] = rep['outcome']
    if keep_rep:
        out['_rep'] = reps[0]
    out['seconds'] = round(time.time() - t0, 3)
    return out


def load(path):
    with open(path) as f:
        return json.load(f)


def dump(d, path):
    with open(path, 'w') as f:
        json.dump(d, f, indent=1, sort_keys=True)


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description='evaluate one system description (JSON file)')
    ap.add_argument('desc')
    ap.add_argument('--wall', type=float, default=60)
    ap.add_argument('--census-cap', type=int, default=200000)
    a = ap.parse_args()
    r = evaluate(load(a.desc), wall=a.wall, census_cap=a.census_cap)
    r.pop('summary', None)
    print(json.dumps(r, indent=1))
