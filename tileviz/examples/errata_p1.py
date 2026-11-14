#!/usr/bin/env python3
"""ERRATA P1 — west-bypass counterconfiguration (cell level, m=3).
The bond chain a–u–…–v–d crosses the box's WEST-column ports only; literal
condition (1) never fires, blocking the printed p.20 separator inference."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from tileviz import Manifest, Bond, PortFace, Outline, render_png, render_tikz

M = 3


def west_bypass_chain(m=M):
    """Ordered microcell path through the west macroblock column.

    This coordinate list is shared by the static manifest and the explanatory
    video so the two renderers cannot silently illustrate different routes.
    It is finite input data, not a proof of bond legality or separation.
    """
    return [(m - 1, m)] + [(m - 1, j) for j in range(m - 1, -1, -1)] + [
        (m - 1, -1)
    ]


def build(m=M):
    man = Manifest(title=f"ERRATA P1 — west bypass (2D, m={m}): a bond chain enters the north port over "
                         "the WEST column, exits its south port, never touching a keystone-block face. "
                         "Literal condition (1) never fires; the printed p.20 separator inference is blocked.")
    man.block(1, 1, m, "finger")
    man.block(1, -1, m, "finger")
    man.block(1, 0, m, "keystone")
    ch = west_bypass_chain(m)
    chs = set(ch)
    for by in (1, 0, -1):
        for i in range(m):
            for j in range(m):
                if (i, by*m+j) not in chs:
                    man.cell(i, by*m+j, "fuzz")
    labels = {(m-1, m): "a", (m-1, m-1): "u", (m-1, 0): "v", (m-1, -1): "d"}
    for (x, y) in ch:
        man.cell(x, y, "fuzztile", label=labels.get((x, y)))
    next(c for c in man.cells if (c.x, c.y, c.z) == (m, m, 0)).label = "a⁺"
    next(c for c in man.cells if (c.x, c.y, c.z) == (m, -1, 0)).label = "d⁺"
    man.bonds += [Bond((ch[i][0], ch[i][1], 0), (ch[i+1][0], ch[i+1][1], 0))
                  for i in range(len(ch)-1)]
    man.bonds += [Bond((m-1, m, 0), (m, m, 0)), Bond((m-1, -1, 0), (m, -1, 0))]
    # port faces: printed reading covers only the keystone block (red);
    # BoxPortCritical adds the west column (green)
    for i in range(m):
        man.ports += [PortFace(m+i, m-1, "N", color="crimson"),
                      PortFace(m+i, 0, "S", color="crimson"),
                      PortFace(i, m-1, "N", color="darkgreen"),
                      PortFace(i, 0, "S", color="darkgreen")]
    man.outlines.append(Outline(0, 0, 2*m, m, color="black", ls="--",
                                label="box P (row 0, both columns)"))
    man.blockgrid = m
    man.xlim = (-1, 2*m+3)
    man.ylim = (-m-2, 2*m+2)
    man.legend = [("keystone", "keystone block (represented)"),
                  ("finger", "finger blocks (represented)"),
                  ("fuzz", "west column: legal clean fuzz"),
                  ("fuzztile", "placed fuzz tiles (the chain)")]
    return man


if __name__ == "__main__":
    out = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(out, exist_ok=True)
    man = build()
    man.to_json(f"{out}/errata-p1.json")
    print(render_png(man, f"{out}/errata-p1.png"))
    print(render_tikz(man, f"{out}/errata-p1.tikz"))
    print("validate:", man.validate())
