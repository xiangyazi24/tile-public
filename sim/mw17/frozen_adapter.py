"""Lossless import of frozen N2 sparse, unit-strength NESW inventories.

``load_frozen(path, receipt_path=None)`` binds original bytes; ``convert_frozen``
accepts in-memory data. The returned physical schema is canonical, whereas
``legacy`` and ``engine_system()`` retain names, aliases, ranks and insertion
order. ``legacy.zone.kind == 'unbounded-box'`` is an adapter description, not
accepted harness JSON: use engine_system(), never invent a finite envelope.
Frame rejection is independent of the ability to simulate the local system.
No source checker/builder is imported and no observation is a raw-call proof.
"""
from dataclasses import dataclass
import copy
import hashlib
import json
from pathlib import Path

from ..core.physical import PhysicalSystem
from . import engine
from .harness import plan_values

ADAPTER_VERSION = 'n2-frozen-sparse/1.0.0'


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _json_bytes(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':')).encode()


@dataclass
class FrozenConversion:
    physical: dict
    legacy: dict
    frame: dict
    provenance: dict
    source_observations: dict

    def engine_system(self):
        """Exact source zone, including the unbounded upper half-strip."""
        d = self.legacy
        z = d['zone']
        bounds = z['box']
        def inside(p):
            return all((lo is None or lo <= v) and (hi is None or v <= hi)
                       for v, lo, hi in ((p[0], bounds[0], bounds[1]),
                                         (p[1], bounds[2], bounds[3])))
        return engine.System(d['name'], d['types'],
                             {tuple(map(int, p.split(','))): t for p, t in d['seed'].items()},
                             d['h'], d['ell2'], rank=d['rank'], zone=inside, m=d['m'])


def convert_frozen(source, *, source_id='memory', source_sha256=None, receipt=None,
                   receipt_sha256=None):
    """Import complete source, preserving source parameters; reject malformed input.

    Omitted directions and explicit null alone are blank. Nonempty string labels
    have strength one. Integer zero is rejected (it is not this format's blank).
    Unstable seeds remain representable and are explicitly rejected by frame.
    Receipt-only input raises ValueError rather than becoming a system.
    """
    if not all(k in source for k in ('tiles', 'seed', 'frame', 'type_order')):
        raise ValueError('RECEIPT_ONLY_OR_MISSING_FULL_SYSTEM')
    source = copy.deepcopy(source)
    names = source['type_order']
    if len(names) != len(set(names)) or set(names) != set(source['tiles']):
        raise ValueError('type_order must enumerate the full inventory exactly once')
    rows, glues = {}, {}
    for name in names:
        sparse = source['tiles'][name]
        if not isinstance(sparse, dict) or set(sparse) - set('NESW'):
            raise ValueError('expected sparse NESW tile faces')
        row = [sparse.get(d) for d in 'NESW']
        if any(v is not None and (not isinstance(v, str) or not v) for v in row):
            raise ValueError('only omitted/null ports are blank; labels must be strings')
        rows[name] = row
        glues.update({v: 1 for v in row if v is not None})
    f = source['frame']
    for key in ('h', 'ell_x2', 'm', 'xmin', 'xmax', 'ymin', 'ymax'):
        if key not in f or (f[key] is not None and type(f[key]) is not int):
            raise ValueError('missing or invalid source frame: ' + key)
    if f['m'] is None or f['m'] <= 0 or f['h'] is None or f['ell_x2'] is None:
        raise ValueError('positive m and integer h/ell_x2 required')
    bounds = [f[k] for k in ('xmin', 'xmax', 'ymin', 'ymax')]
    if any(lo is not None and hi is not None and lo > hi
           for lo, hi in ((bounds[0], bounds[1]), (bounds[2], bounds[3]))):
        raise ValueError('inverted source box')
    seed = [(r['pos'], r['tile']) for r in source['seed']]
    system = PhysicalSystem(2, glues, rows, seed, require_stable_seed=False)
    K = len(system.types)
    pv = plan_values(K, f['m'])
    cross = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
    cross_ok = all((p[0] // f['m'], p[1] // f['m']) in cross for p in system.seed)
    reasons = ['SOURCE_ZONE_IS_NOT_FLIPPED_L']
    if f['h'] != pv['h']:
        reasons.append('SOURCE_HEIGHT_DIFFERS_FROM_FINAL_K_FRAME')
    if f['ell_x2'] != pv['ell2']:
        reasons.append('SOURCE_ELL2_DIFFERS_FROM_FINAL_K_FRAME')
    if not system.seed_validation['seed_stable']:
        reasons.append('FULL_SEED_UNSTABLE')
    if not cross_ok:
        reasons.append('FULL_SEED_OUTSIDE_FIVE_BLOCK_CROSS')
    if system.alias_groups:
        reasons.append('SYMBOLIC_ALIASES_NOT_INJECTIVE')
    if any(v is None for v in bounds):
        reasons.append('UNBOUNDED_BOX_UNSUPPORTED_BY_HARNESS_JSON')
    provenance = {'adapter': ADAPTER_VERSION, 'source_id': source_id,
                  'source_sha256': source_sha256 or _digest(_json_bytes(source)),
                  'hash_scope': 'raw-file-bytes' if source_sha256 else 'canonical-json',
                  'receipt_sha256': receipt_sha256,
                  'blank': 'omitted direction or null', 'strength': 'all listed labels strength one',
                  'aliases': dict(system.aliases), 'source_frame': f}
    legacy = {'name': source.get('case', source_id), 'types': rows,
              'seed': {f'{p[0]},{p[1]}': t for p, t in seed},
              'rank': {n: i for i, n in enumerate(names)},
              'h': f['h'], 'ell2': f['ell_x2'], 'm': f['m'],
              'zone': {'kind': 'unbounded-box' if any(v is None for v in bounds) else 'box',
                       'box': bounds}, 'adapter_provenance': provenance}
    physical = {'schema_version': 1, 'model_id': ADAPTER_VERSION,
                'dimension': 2, 'temperature': 1, 'glues': glues,
                'types': {n: rows[n] for n in system.types},
                'seed': [[list(p), t] for p, t in system.seed.items()],
                'provenance': provenance}
    frame = {'status': 'NOT-CONVERTIBLE', 'scope': 'required flipped-L frame',
             'reasons': reasons, 'K_final': K, 'required': pv,
             'seed_stable': system.seed_validation['seed_stable'], 'seed_cross': cross_ok,
             'local_simulation': 'CONVERTED'}
    observations = {'natives': source.get('natives'), 'receipt': copy.deepcopy(receipt)}
    return FrozenConversion(physical, legacy, frame, provenance, observations)


def load_frozen(path, *, receipt_path=None):
    raw = Path(path).read_bytes()
    receipt_raw = Path(receipt_path).read_bytes() if receipt_path is not None else None
    return convert_frozen(json.loads(raw), source_id=Path(path).name, source_sha256=_digest(raw),
                          receipt=json.loads(receipt_raw) if receipt_raw else None,
                          receipt_sha256=_digest(receipt_raw) if receipt_raw else None)


def compare_observations(converted, *, census_cap=20000):
    """Bounded local first-h native/order and supplied-word replay comparison.

    A successful replay compares stored E words, not Lemma 5.10 selection.
    Missing observations remain UNSUPPLIED. Census caps raise, never pass.
    """
    S = converted.engine_system()
    H, escapes, dead, count, positions = S.census(cap=census_cap, stop_on_zone_exit=False)
    triples = lambda P: [[p[0], p[1], t] for p, t in P]
    H.sort(key=lambda r: (len(r['path']), triples(r['path'])))
    actual = {'N' + str(i): triples(r['path']) for i, r in enumerate(H)}
    supplied = converted.source_observations['receipt']
    out = {'scope': 'LOCAL_OFF_FRAME', 'census': 'COMPLETE', 'prefixes': count,
           'native_count': len(H), 'escape_prefixes': len(escapes),
           'natives': 'UNSUPPLIED', 'order': 'UNSUPPLIED', 'recorded_order_replay': 'UNSUPPLIED'}
    if supplied is None:
        return out
    selected = supplied['selected']
    expected = {k: v['native'] for k, v in selected['selected'].items()}
    out['natives'] = 'MATCH' if actual == expected else 'MISMATCH'
    order = ['N' + str(i) for i, _, _ in engine.order_H(S, H)]
    out['maintained_order'] = order
    out['order'] = 'MATCH' if order == selected['formal_order'] else 'MISMATCH'
    alpha = dict(S.seed)
    steps = []
    for name in supplied['replay']['order']:
        P = [(tuple(t[:2]), t[2]) for t in expected[name]]
        if engine.conflicts(alpha, P):
            steps.append({'native': name, 'status': 'skip',
                          'first_conflict': next([p[0], p[1], t] for p, t in P
                                                 if p in alpha and alpha[p] != t)})
            continue
        E = [(tuple(t[:2]), t[2]) for t in selected['selected'][name]['return']['E']]
        F, alpha = engine.replay(S, alpha, E)
        stop = None
        if len(F) < len(E):
            p, requested = E[len(F)]
            stop = [len(F), [p[0], p[1], requested], alpha[p]]
        steps.append({'native': name, 'status': 'live', 'retained_length': len(F),
                      'stop': stop})
    expected_steps = [{k: r[k] for k in steps[i]} for i, r in enumerate(supplied['replay']['steps'])]
    survivors = [n for n, P in expected.items()
                 if not engine.conflicts(alpha, [(tuple(t[:2]), t[2]) for t in P])]
    out['recorded_order_replay'] = ('MATCH' if steps == expected_steps
                                    and survivors == supplied['replay']['survivors']
                                    and len(alpha) == supplied['replay']['assembly_size'] else 'MISMATCH')
    out['survivors'] = survivors
    out['raw_call_selection'] = 'NOT_RUN'
    return out
