"""Coordinate manifests — the interchange format between provers, simulators
and renderers.

A manifest is finite, explicit, JSON-serializable coordinate data. It is the
artifact of record; every image is derived. The same data is what a Lean
certificate consumes. The renderer is an explanatory aid; an image does not
establish a mathematical claim.

Schema v0 (see README). Cells are unit squares anchored at integer (x, y)
on layer z; ports are ORIENTED faces (owner cell + direction), matching the
formalization's face semantics (D2/D17).
"""
from __future__ import annotations
from dataclasses import dataclass, field, asdict
import json

DIRS = {"N": (0, 1), "S": (0, -1), "E": (1, 0), "W": (-1, 0),
        "U": (0, 0), "D": (0, 0)}  # U/D cross layers; drawn as markers


@dataclass
class Cell:
    x: int
    y: int
    role: str
    z: int = 0
    label: str | None = None


@dataclass
class Bond:
    a: tuple  # (x, y, z)
    b: tuple


@dataclass
class PortFace:
    x: int
    y: int
    dir: str          # N/S/E/W/U/D — owner cell + direction
    z: int = 0
    color: str = "darkgreen"
    label: str | None = None


@dataclass
class Outline:
    x0: float
    y0: float
    x1: float
    y1: float
    z: int = 0
    color: str = "black"
    ls: str = "-"
    label: str | None = None


@dataclass
class Polyline:
    pts: list
    z: int = 0
    color: str = "black"
    lw: float = 2.5
    ls: str = "-"
    label: str | None = None


@dataclass
class Annot:
    x: float
    y: float
    text: str
    z: int = 0
    color: str = "black"
    fs: int = 9
    ha: str = "left"


@dataclass
class Manifest:
    title: str = ""
    cells: list = field(default_factory=list)       # [Cell]
    bonds: list = field(default_factory=list)       # [Bond]
    ports: list = field(default_factory=list)       # [PortFace]
    outlines: list = field(default_factory=list)    # [Outline]
    polylines: list = field(default_factory=list)   # [Polyline]
    annots: list = field(default_factory=list)      # [Annot]
    blockgrid: int | None = None                    # macroblock size m
    xlim: tuple | None = None
    ylim: tuple | None = None
    legend: list = field(default_factory=list)      # [(role, label)]

    # -- construction helpers -------------------------------------------
    def cell(self, x, y, role, z=0, label=None):
        self.cells.append(Cell(x, y, role, z, label))
        return self

    def block(self, bx, by, m, role, z=0, label=None):
        """Fill an m×m macroblock at block coordinates (bx, by)."""
        for i in range(m):
            for j in range(m):
                self.cells.append(Cell(bx * m + i, by * m + j, role, z))
        if label:
            self.cells[-1].label = label
        return self

    def layers(self):
        zs = sorted({c.z for c in self.cells} | {p.z for p in self.ports}
                    | {o.z for o in self.outlines} | {l.z for l in self.polylines}
                    | {0})
        return zs

    def occupied(self):
        return {(c.x, c.y, c.z) for c in self.cells}

    def extent(self):
        if self.xlim and self.ylim:
            return self.xlim, self.ylim
        xs = [c.x for c in self.cells] or [0]
        ys = [c.y for c in self.cells] or [0]
        return (min(xs) - 1, max(xs) + 2), (min(ys) - 1, max(ys) + 2)

    # -- JSON round trip -------------------------------------------------
    def to_json(self, path=None):
        s = json.dumps(asdict(self), indent=1, ensure_ascii=False)
        if path:
            with open(path, "w") as f:
                f.write(s)
        return s

    @staticmethod
    def from_json(s):
        d = json.loads(s)
        m = Manifest(title=d.get("title", ""))
        for k, cls in (("cells", Cell), ("bonds", Bond), ("ports", PortFace),
                       ("outlines", Outline), ("polylines", Polyline),
                       ("annots", Annot)):
            setattr(m, k, [cls(**e) for e in d.get(k, [])])
        for k in ("blockgrid", "xlim", "ylim", "legend"):
            setattr(m, k, d.get(k))
        m.legend = m.legend or []
        return m

    def validate(self):
        """Cheap sanity: no duplicate occupancy and every displayed bond joins
        two occupied unit-adjacent cells. This is an untrusted data check, not
        a substitute for the Lean certificate predicate."""
        errs = []
        occ = set()
        for c in self.cells:
            k = (c.x, c.y, c.z)
            if k in occ:
                errs.append(f"duplicate cell {k}")
            occ.add(k)
        for b in self.bonds:
            (x1, y1, z1), (x2, y2, z2) = tuple(b.a), tuple(b.b)
            if abs(x1-x2) + abs(y1-y2) + abs(z1-z2) != 1:
                errs.append(f"bond not unit-adjacent: {b.a}-{b.b}")
            for e in (tuple(b.a), tuple(b.b)):
                if e not in occ:
                    errs.append(f"bond endpoint unoccupied: {e}")
        return errs
