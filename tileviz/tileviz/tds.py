"""TDS/TDP import/export — the Patitz-group de-facto interchange format
(ISU TAS 2011 → PyTAS → WebTAS/3DWebTAS 2025 → 3D-IU generator all speak it).

Format (normative references: 3DWebTAS tileset_3D.mjs fromTDS();
PyTASAssembly.LoadTileSet — reimplemented here, NOT copied: those trees ship
no license):

  .tds  — records terminated by CREATE:
      TILENAME <name>            (no spaces)
      LABEL <label>
      NORTHBIND <int> / EASTBIND / SOUTHBIND / WESTBIND / UPBIND / DOWNBIND
      NORTHLABEL <glue>          ("-99" = null glue, strength forced 0)
      TILECOLOR <color>          (rest of line)
      TEXTCOLOR <color>
      CREATE
    any UP*/DOWN* line makes the tile set 3D.

  .tdp  — line 1: companion .tds filename; then 'Temperature=<int>'
    (case-insensitive); then '<tilename> <x> <y> [<z>]' per seed tile.

KNOWN FORMAT DEFECTS handled here (survey 2026-08-09):
  * no glue FUNCTION — strength lives per-tile-per-side, so label→strength
    conflicts are representable and every existing tool accepts them
    silently. `strict=True` (default) rejects them; this is exactly the
    mismatch that would make a Lean theorem and a simulation disagree.
  * duplicate TILENAME: strict error (PyTAS silently renames).
  * 3DWebTAS's own SAVE path drops z and UP/DOWN glues — never trust
    round-trips through it; this writer is z-faithful.
"""
from __future__ import annotations
from .atam import TileType, Glue, tile as _mk_tile, System

_SIDES = ["NORTH", "EAST", "SOUTH", "WEST", "UP", "DOWN"]
_D = {"NORTH": "N", "EAST": "E", "SOUTH": "S", "WEST": "W",
      "UP": "U", "DOWN": "D"}
NULL_LABEL = "-99"


class TDSError(ValueError):
    pass


def load_tds(path, strict=True, role="simtile"):
    """Parse a .tds file → (tiles, is3d). strict: enforce one strength per
    glue label and unique tile names."""
    tiles, is3d = [], False
    cur = {"binds": {}, "labels": {}}
    names = set()
    glue_strength = {}

    def flush(lineno):
        nonlocal is3d
        if "name" not in cur:
            if cur["binds"] or cur["labels"]:
                raise TDSError(f"line {lineno}: CREATE without TILENAME")
            return
        name = cur["name"]
        if name in names:
            if strict:
                raise TDSError(f"line {lineno}: duplicate TILENAME {name!r}")
        names.add(name)
        kw = {}
        for side in _SIDES:
            lbl = cur["labels"].get(side, NULL_LABEL)
            s = cur["binds"].get(side, 0)
            if lbl == NULL_LABEL:
                s = 0
            if lbl != NULL_LABEL and s >= 0:
                if strict and lbl in glue_strength and glue_strength[lbl] != s:
                    raise TDSError(
                        f"line {lineno}: glue {lbl!r} strength {s} conflicts "
                        f"with earlier {glue_strength[lbl]} — the format "
                        "cannot express a glue function; fix the tile set")
                glue_strength.setdefault(lbl, s)
                kw[_D[side]] = (lbl, s)
            if side in ("UP", "DOWN") and (side in cur["binds"]
                                           or side in cur["labels"]):
                is3d = True
        tiles.append(_mk_tile(name, role=role, **kw))
        cur.clear(); cur.update({"binds": {}, "labels": {}})

    with open(path) as f:
        for i, raw in enumerate(f, 1):
            line = raw.strip()
            if not line:
                continue
            head, _, rest = line.partition(" ")
            head = head.upper()
            if head == "CREATE":
                flush(i)
            elif head == "TILENAME":
                cur["name"] = rest.split(" ")[0]
            elif head == "LABEL":
                cur["label"] = rest
            elif head.endswith("BIND") and head[:-4] in _SIDES:
                try:
                    cur["binds"][head[:-4]] = int(rest.split(" ")[0])
                except ValueError:
                    raise TDSError(f"line {i}: bad strength {rest!r}")
            elif head.endswith("LABEL") and head[:-5] in _SIDES:
                cur["labels"][head[:-5]] = rest.split(" ")[0]
            # TILECOLOR/TEXTCOLOR/unknown: display-only, ignored
    flush("EOF")
    return tiles, is3d


def load_tdp(path, tds_search=None, strict=True):
    """Parse a .tdp file → System. tds_search: directory for the companion
    .tds (default: alongside the .tdp)."""
    import os
    with open(path) as f:
        lines = [l.strip() for l in f if l.strip()]
    if not lines:
        raise TDSError("empty .tdp")
    tds_path = os.path.join(tds_search or os.path.dirname(path) or ".",
                            lines[0])
    tiles, is3d = load_tds(tds_path, strict=strict)
    byname = {t.name: t for t in tiles}
    temp, seed = None, {}
    for l in lines[1:]:
        if l.lower().startswith("temperature="):
            temp = int(l.split("=", 1)[1])
            continue
        parts = l.split()
        name, coords = parts[0], [int(v) for v in parts[1:]]
        if name not in byname:
            raise TDSError(f"seed tile {name!r} not in tile set")
        x, y = coords[0], coords[1]
        z = coords[2] if len(coords) > 2 else 0
        if z != 0:
            is3d = True
        seed[(x, y, z)] = byname[name]
    if temp is None:
        raise TDSError("missing Temperature=")
    return System(tiles, seed, temperature=temp, dim=3 if is3d else 2)


def save_tds(tiles, path):
    """Write a z-faithful .tds (unlike 3DWebTAS's save path)."""
    inv = {v: k for k, v in _D.items()}
    with open(path, "w") as f:
        for t in tiles:
            f.write(f"TILENAME {t.name}\nLABEL {t.name}\n")
            for k, g in t.glues:
                f.write(f"{inv[k]}BIND {g.strength}\n")
                f.write(f"{inv[k]}LABEL {g.label}\n")
            f.write("CREATE\n")
    return path


def save_tdp(system, path, tds_filename):
    with open(path, "w") as f:
        f.write(tds_filename + "\n")
        f.write(f"Temperature={system.temperature}\n")
        for (x, y, z), t in sorted(system.seed.items()):
            f.write(f"{t.name} {x} {y} {z}\n" if system.dim == 3
                    else f"{t.name} {x} {y}\n")
    return path
