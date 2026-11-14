"""Seeded aTAM simulator (any temperature, d = 2 or 3).

UNTRUSTED discovery aid: runs are for building intuition, generating
manifests, and sanity-checking dynamics claims before formalization. A run
proves nothing; producibility claims go through Lean.

Model (matches the frozen semantics): tiles have one glue per oriented face;
a glue is (label, strength) with strength ≥ 0; two abutting faces contribute
their common strength iff label AND strength agree; a placement at an empty
cell is legal iff the sum of contributions over occupied neighbours reaches
the temperature. One tile per step, nondeterminism resolved by a seeded RNG
or a caller-provided chooser.
"""
from __future__ import annotations
import random
from dataclasses import dataclass, field
from .manifest import Manifest
from pathlib import Path
from types import SimpleNamespace
import sys

# Explicit repository bootstrap for this historical standalone package.
_SIM_ROOT = Path(__file__).resolve().parents[2]
if str(_SIM_ROOT) not in sys.path:
    sys.path.insert(0, str(_SIM_ROOT))
from sim.core import legal_attachments, seed_audit
from sim.core.adapters import from_tileviz as _from_tileviz
from sim.core.physical import _match as _core_match

AXES2 = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)]
AXES3 = AXES2 + [(0, 0, 1), (0, 0, -1)]
OPP = {"E": "W", "W": "E", "N": "S", "S": "N", "U": "D", "D": "U"}
DIRNAME = {(1, 0, 0): "E", (-1, 0, 0): "W", (0, 1, 0): "N", (0, -1, 0): "S",
           (0, 0, 1): "U", (0, 0, -1): "D"}


@dataclass(frozen=True)
class Glue:
    label: str
    strength: int


NULL = Glue("", 0)


@dataclass(frozen=True)
class TileType:
    name: str
    glues: tuple  # dict-like: mapping dir-name -> Glue, frozen as tuple of pairs
    role: str = "simtile"

    def glue(self, dirname):
        for k, v in self.glues:
            if k == dirname:
                return v
        return NULL


def tile(name, role="simtile", **kw):
    """tile('armT', E=('g4',2), W=('g4',2))"""
    glues = tuple((k, Glue(lbl, s)) for k, (lbl, s) in kw.items())
    return TileType(name, glues, role)


def _match(a: Glue, b: Glue) -> int:
    return _core_match(a, b)


@dataclass
class System:
    tiles: list
    seed: dict            # {(x,y,z): TileType}
    temperature: int = 2
    dim: int = 2
    seed_mode: str = 'legacy-exploratory'

    def axes(self):
        return AXES2 if self.dim == 2 else AXES3


@dataclass
class Run:
    system: System
    rng: random.Random = field(default_factory=lambda: random.Random(0))
    chooser: object = None      # optional fn(candidates) -> candidate
    assembly: dict = field(default_factory=dict)
    history: list = field(default_factory=list)

    def __post_init__(self):
        if self.system.seed_mode not in ('stable', 'legacy-exploratory'):
            raise ValueError('seed_mode must be stable or legacy-exploratory')
        self.assembly = dict(self.system.seed)
        self._core, self._slot_names, self._seed_names = self._context()
        self.seed_validation = seed_audit(self._core)
        self.seed_validation['compatibility_mode'] = self.system.seed_mode

    def _context(self, extra=None):
        # Names need not be unique in historical tileviz inputs. Source list
        # slots remain policy identities; physical aliases are core-normalized.
        tiles = list(self.system.tiles)
        proxies = [SimpleNamespace(name='slot:%d' % i, glue=t.glue)
                   for i, t in enumerate(tiles)]
        seed, seed_names = {}, {}
        for p, tile_type in self.system.seed.items():
            index = next((i for i,t in enumerate(tiles) if self._profile(t) == self._profile(tile_type)), None)
            if index is None:
                raise ValueError('legacy seed type absent from source inventory; no parity claim')
            seed[p] = proxies[index]
            seed_names[p] = proxies[index].name
        if extra is not None and extra not in tiles:
            proxies.append(SimpleNamespace(name='extra:strength-only', glue=extra.glue))
        source = SimpleNamespace(tiles=proxies, seed=seed, dim=self.system.dim,
                                 temperature=self.system.temperature)
        core = _from_tileviz(source, require_stable_seed=self.system.seed_mode == 'stable')
        return core, [p.name for p in proxies[:len(tiles)]], seed_names

    def _position(self, p):
        if self.system.dim == 3:
            return tuple(p)
        plane = self._core.provenance['2d_plane_z']
        if len(p) != 3 or p[2] != plane:
            raise ValueError('2D compatibility assembly must remain in its recorded z plane')
        return tuple(p[:2])

    def _source_slot(self, tile_type):
        return next((i for i,t in enumerate(self.system.tiles) if self._profile(t) == self._profile(tile_type)), None)

    def _profile(self, tile_type):
        directions=('E','W','N','S') if self.system.dim==2 else ('E','W','N','S','U','D')
        return tuple(tile_type.glue(d) for d in directions)

    def _assembly(self, core=None):
        core = core or self._core
        result = {}
        for p,t in self.assembly.items():
            slot = self._source_slot(t)
            if slot is None:
                raise ValueError('assembly tile absent from fixed source inventory')
            result[self._position(p)] = core.aliases['slot:%d' % slot]
        return result

    def strength(self, pos, t: TileType) -> int:
        slot = self._source_slot(t)
        core = self._core if slot is not None else self._context(extra=t)[0]
        name = 'slot:%d' % slot if slot is not None else 'extra:strength-only'
        return core.strength(self._assembly(core), self._position(pos), core.aliases[name])[0]

    def frontier(self):
        physical = {(v['position'],v['type']) for v in legal_attachments(self._core,self._assembly())}
        # Only ordering/alias expansion lives here. Legality is entirely core-owned.
        cands, seen = [], set()
        for (x, y, z) in self.assembly:
            for dx, dy, dz in self.system.axes():
                q = (x + dx, y + dy, z + dz)
                if q in self.assembly or q in seen:
                    continue
                seen.add(q)
                for i,t in enumerate(self.system.tiles):
                    if (self._position(q), self._core.aliases[self._slot_names[i]]) in physical:
                        cands.append((q, t))
        return cands

    def nondeterministic_sites(self):
        """Sites where >1 tile type can currently attach — WebTAS's
        report-nondeterminism; mirrors the determinism side condition the
        Lean statements carry."""
        from collections import defaultdict
        d = defaultdict(set)
        for pos, t in self.frontier():
            d[pos].add(t.name)
        return {p: ns for p, ns in d.items() if len(ns) > 1}

    def step(self) -> bool:
        cands = self.frontier()
        if not cands:
            return False
        pick = (self.chooser or (lambda cs: self.rng.choice(cs)))(cands)
        if pick is None:
            return False
        pos, t = pick
        self.assembly[pos] = t
        self.history.append((pos, t.name))
        return True

    def run(self, max_steps=10000):
        n = 0
        while n < max_steps and self.step():
            n += 1
        return n

    def to_manifest(self, title="") -> Manifest:
        m = Manifest(title=title)
        for (x, y, z), t in sorted(self.assembly.items()):
            m.cell(x, y, t.role, z=z,
                   label=t.name if len(t.name) <= 2 else None)
        # positive bonds
        for (x, y, z), t in self.assembly.items():
            for dx, dy, dz in self.system.axes():
                if (dx, dy, dz) not in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                    continue  # each undirected edge once
                q = (x + dx, y + dy, z + dz)
                nb = self.assembly.get(q)
                if nb is not None:
                    d = DIRNAME[(dx, dy, dz)]
                    if _match(t.glue(d), nb.glue(OPP[d])) > 0:
                        from .manifest import Bond
                        m.bonds.append(Bond((x, y, z), q))
        return m
