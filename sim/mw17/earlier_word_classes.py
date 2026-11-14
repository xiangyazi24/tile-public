"""Classify every complete-catalog word that precedes a named original (473 step 1; LOCAL-ONLY).

For a host (its compiled full NESW table and named paths) and its saved complete
local catalog with printed order, every catalog word ranked strictly before a
named original receives one label:

  CHORD      every positioned full tile of the word is a tile of ONE named path N
             (the word is not N) and it has a bond native to no named path; such
             bonds join non-consecutive tiles of N.
  PUMP       at the word's first non-native bond a -> b, the whole remaining word
             is the translate of a run of a named path N that starts after another
             occurrence N[x] of a's full type, where a is itself a tile of N
             (a same-type pair of one path; translated copy to the word's end).
  PORT_LEAK  some non-native bond uses a face that no named occurrence of that
             full type needs AT THAT POSITION, but an occurrence of the same full
             type at another position needs (a port inherited from a reuse).
  OTHER      none of the above; detail NATIVE_SPLICE when every bond is a bond of
             some named path (a splice at common full tiles), else LOCAL_FACE_SWITCH.

Native bond: a positioned full-tile pair consecutive in some named path, or a
named path's first tile attached to the seed. Face needs come from the named
paths only (seed tiles are private). Full-row identity is used throughout, so
physically identical aliases count as one type. Measurement on saved receipts,
not a proof; the labels describe this literal table only.
"""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2])); __package__ = 'sim.mw17'
from . import actual_history as ah, engine, hosts, shift4_zs

OPP = {'N': 'S', 'S': 'N', 'E': 'W', 'W': 'E'}
LABELS = ('CHORD', 'PUMP', 'PORT_LEAK', 'OTHER')


def row(S, t):
    return tuple(S.types[t][d] for d in 'NESW')


def seed_parents(S, tile):
    p, t = tile
    out = []
    for d, (dx, dy) in engine.DIRS.items():
        q = (p[0] + dx, p[1] + dy)
        if q in S.seed and S.bonds((q, S.seed[q]), tile):
            out.append(d)
    return out


class NamedIndex:
    """Positioned full tiles, native bonds and per-position face needs of the named paths."""

    def __init__(self, S, named):
        self.S = S
        self.named = {n: [(tuple(p), row(S, t)) for p, t in A] for n, A in named.items()}
        self.tiles = {n: set(A) for n, A in self.named.items()}
        self.index = {n: {tile: i for i, tile in enumerate(A)} for n, A in self.named.items()}
        self.native = set()
        self.roots = set()
        self.need = collections.defaultdict(set)      # (row, dir) -> {positions}
        self.occurrences = collections.defaultdict(list)  # row -> [(name, index, pos)]
        for n, A in self.named.items():
            raw = named[n]
            if A:
                self.roots.add(A[0])
                for d in seed_parents(S, (tuple(raw[0][0]), raw[0][1])):
                    self.need[(A[0][1], d)].add(A[0][0])
            for i, (p, k) in enumerate(A):
                self.occurrences[k].append((n, i, p))
            for a, b in zip(A, A[1:]):
                self.native.add((a, b))
                d = engine.heading(a[0], b[0])
                self.need[(a[1], d)].add(a[0])
                self.need[(b[1], OPP[d])].add(b[0])

    def face_status(self, k, d, p):
        where = self.need.get((k, d), set())
        if p in where:
            return 'LOCAL'
        return 'LEAK' if where else 'UNNEEDED'


def _translate(tile, v):
    return ((tile[0][0] + v[0], tile[0][1] + v[1]), tile[1])


def pump_witness(ix, A, r):
    """A[r+1..] equals N[x+1..] translated by pos A[r] - pos N[x], with A[r] in N and row(N[x]) = row(A[r])."""
    a = A[r]; tail = A[r + 1:]
    for n, N in ix.named.items():
        if a not in ix.tiles[n]:
            continue
        y = ix.index[n][a]
        for x, nx in enumerate(N):
            if x == y or nx[1] != a[1] or x + len(tail) >= len(N):
                continue
            v = engine.sub(a[0], nx[0])
            if all(_translate(N[x + 1 + s], v) == tail[s] for s in range(len(tail))):
                return {'path': n, 'pair': sorted([x, y]), 'occurrence_index': x, 'departure_index_in_path': y,
                        'translation': list(v), 'copied_length': len(tail)}
    return None


def classify_word(S, ix, word):
    """One label plus the bond-level evidence for a saved catalog word."""
    A = [(tuple(p), row(S, t)) for p, t in word]
    bonds = []
    if A[0] not in ix.roots:
        for d in seed_parents(S, (tuple(word[0][0]), word[0][1])):
            bonds.append({'index': -1, 'kind': 'ROOT', 'tile': A[0], 'dir': d,
                          'face': ix.face_status(A[0][1], d, A[0][0])})
    for r, (a, b) in enumerate(zip(A, A[1:])):
        if (a, b) in ix.native:
            continue
        d = engine.heading(a[0], b[0])
        bonds.append({'index': r, 'kind': 'BOND', 'from': a, 'to': b, 'dir': d,
                      'from_face': ix.face_status(a[1], d, a[0]),
                      'to_face': ix.face_status(b[1], OPP[d], b[0])})
    owners = [n for n, T in ix.tiles.items() if all(t in T for t in A)]
    out = {'tiles': len(A), 'non_native_bonds': bonds, 'single_path_owners': owners}
    chord = [n for n in owners if A != ix.named[n]] if any(b['kind'] == 'BOND' for b in bonds) else []
    if chord:
        n = chord[0]; I = ix.index[n]
        shortcuts = [{'index': b['index'], 'path_indices': [I[b['from']], I[b['to']]]}
                     for b in bonds if b['kind'] == 'BOND']
        return dict(out, label='CHORD', path=n, shortcut_bonds=shortcuts,
                    all_shortcuts_nonconsecutive=all(abs(s['path_indices'][0] - s['path_indices'][1]) > 1 for s in shortcuts))
    first = next((b for b in bonds if b['kind'] == 'BOND'), None)
    if first is not None:
        w = pump_witness(ix, A, first['index'])
        if w is not None:
            return dict(out, label='PUMP', first_non_native=first, pump=w)
    leaks = [b for b in bonds if 'LEAK' in (b.get('from_face'), b.get('to_face'), b.get('face'))]
    if leaks:
        b = leaks[0]
        if b['kind'] == 'ROOT':
            k, d, side = b['tile'][1], b['dir'], 'root'
        elif b['from_face'] == 'LEAK':
            k, d, side = b['from'][1], b['dir'], 'from'
        else:
            k, d, side = b['to'][1], OPP[b['dir']], 'to'
        donors = sorted({(n, i, p) for n, i, p in ix.occurrences[k] if p in ix.need[(k, d)]})
        site = b['tile'] if side == 'root' else b[side]
        offsets = sorted({tuple(engine.sub(site[0], p)) for n, i, p in donors})
        return dict(out, label='PORT_LEAK', first_leak=b, leak_side=side, leak_face_dir=d, leak_site=list(site[0]),
                    donor_occurrences=[[n, i, list(p)] for n, i, p in donors], donor_offsets=[list(v) for v in offsets])
    detail = 'NATIVE_SPLICE' if not bonds else 'LOCAL_FACE_SWITCH'
    return dict(out, label='OTHER', detail=detail)


def classify_catalog(model, catalog):
    """Per named original: labels of every catalog word ranked strictly before it."""
    S = shift4_zs.system(model)
    named = {n: hosts._word(w) for n, w in model['paths'].items()}
    ix = NamedIndex(S, named)
    census, order = catalog['census'], catalog['order']
    if census.get('status') != 'COMPLETE_LOCAL_H' or order.get('status') != 'COMPLETE_LOCAL_ORDER':
        return {'status': 'UNSUPPLIED_INCOMPLETE_CATALOG', 'census_status': census.get('status'),
                'order_status': order.get('status')}
    words = [hosts._word(r['path']) for r in census['words']]
    indices = order['indices']
    keys = [ah.physical_key(S, words[i]) for i in indices]
    ranks = {n: next((r for r, k in enumerate(keys) if k == ah.physical_key(S, A)), None) for n, A in named.items()}
    top = max((r for r in ranks.values() if r is not None), default=-1)
    rows = []
    for rank in range(top):
        c = classify_word(S, ix, words[indices[rank]])
        c.update(rank=rank, catalog_index=indices[rank],
                 named_words=[n for n, A in named.items() if ah.physical_key(S, A) == keys[rank]])
        rows.append(c)
    per_original = {}
    for n, r in ranks.items():
        earlier = [x for x in rows[:r] if not x['named_words']] if r is not None else []
        per_original[n] = {'rank': r, 'earlier_unnamed': len(earlier),
                           'counts': {lab: sum(x['label'] == lab for x in earlier) for lab in LABELS},
                           'first_earlier': None if not earlier else {k: earlier[0][k] for k in ('rank', 'label')}}
    leaks = collections.Counter()
    for x in rows:
        if x['label'] == 'PORT_LEAK' and not x['named_words']:
            leaks[(x['leak_side'], x['leak_face_dir'], tuple(x['leak_site']), tuple(map(tuple, x['donor_offsets'])))] += 1
    leak_sites = [{'side': s, 'face': d, 'site': list(p), 'donor_offsets': [list(v) for v in o], 'words': n}
                  for (s, d, p, o), n in sorted(leaks.items(), key=lambda kv: -kv[1])]
    return {'status': 'MEASURED', 'id': model['id'], 'catalog_words': len(words), 'named_ranks': ranks,
            'per_original': per_original, 'leak_sites': leak_sites, 'rows': rows,
            'scope': 'LOCAL-ONLY saved complete local catalog; labels describe this literal table only'}


def load_receipt(path):
    raw = Path(path).read_bytes()
    raw = gzip.decompress(raw) if str(path).endswith('.gz') else raw
    d = json.loads(raw)
    r = d['result']
    r = r.get('endpoint_audit', r) if 'catalog' not in r else r
    return hashlib.sha256(raw).hexdigest(), r['model'], r['catalog']


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--receipt', action='append', required=True)
    p.add_argument('--out', required=True)
    a = p.parse_args(argv)
    out = Path(a.out)
    if out.exists():
        raise ValueError('refusing receipt overwrite')
    source = ah.source_manifest()
    rec = {'status': 'UNKNOWN_IN_PROGRESS', 'source_before': source, 'hosts': []}
    for path in a.receipt:
        sha, model, catalog = load_receipt(path)
        res = classify_catalog(model, catalog)
        res.update(receipt=str(path), receipt_decoded_sha256=sha)
        rec['hosts'].append(res)
    rec['source_after'] = ah.source_manifest()
    rec['status'] = 'MEASURED' if rec['source_after'] == source else 'INVALIDATED_SOURCE_CHANGE'
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(rec, indent=1, sort_keys=True, default=list) + '\n')
    for h in rec['hosts']:
        print(h['id'], h['status'], h.get('named_ranks'),
              {n: v['counts'] for n, v in h.get('per_original', {}).items()})


if __name__ == '__main__':
    main()
