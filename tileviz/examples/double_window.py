#!/usr/bin/env python3
"""DoubleWindowConfinement geometry (block level): moat, cuts, three-orbit
patch sites; S flips {P−c, P}, S+c flips {P, P+c}."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from tileviz import Manifest, Outline, Polyline, Annot, render_png


def build(N=13, X1=4, c=6):
    X2 = X1 + c
    m = Manifest(title=f"DoubleWindowConfinement (block level, N={N}, X₁={X1}, c={c}): halfspace "
                       "boundary y₀ + cut X₁; orbit sites P−c, P, P+c; S flips {P−c,P}, S+c flips {P,P+c}")
    occupied = set()
    def put(x, y, role, label=None):
        if (x, y) not in occupied:
            m.cell(x, y, role, label=label)
            occupied.add((x, y))
    for x in range(0, N+1):
        put(x, 3, "represented"); put(x, -3, "represented")
    for y in (1, 2, -1, -2):
        put(0, y, "represented")
    put(0, 0, "seed")
    for y in (1, 2, -1, -2):
        put(N, y, "finger")
    put(N, 0, "keystone")
    put(N+1, 0, "notcond", "¬(2)")
    put(N+2, 0, "notcond", "E5")
    for x in range(0, N+1):            # live fuzz lanes
        for y in (2, -2, 4, -4):
            put(x, y, "fuzz")
    for y in range(-3, 4):
        if y:
            put(N+1, y, "fuzz")
    for x in (-1, 1):
        for y in (-2, -1, 0, 1, 2):
            put(x, y, "fuzz")
    put(N-1, 0, "fuzz"); put(N-1, 1, "fuzz"); put(N-1, -1, "fuzz")
    for x in range(2, N-1):            # moat
        for y in (-1, 0, 1):
            put(x, y, "moat")
    m.outlines += [
        Outline(N-1-c, 0, N+1-c, 1, color="crimson", label="P−c (dummy, moat)"),
        Outline(N-1, 0, N+1, 1, color="crimson", label="P (pattern s)"),
        Outline(N-1+c, 0, N+1+c, 1, color="crimson", ls="--", label="P+c (empty east)"),
    ]
    m.polylines += [
        Polyline([[X1, -5], [X1, 0], [N+c+2, 0]], color="black", lw=3,
                 label="∂S (cut X₁ + y₀)"),
        Polyline([[X2, -5], [X2, 0]], color="gray", lw=2.5, ls="--",
                 label="cut X₂ = X₁+c"),
    ]
    m.annots += [
        Annot(2.2, 1.5, "moat: rows −1..+1 clean-forbidden (E1)", color="darkgreen"),
        Annot(X1+.15, -4.5, "A0 = cross slots rows −2..−4", fs=8),
    ]
    m.xlim = (-2, N+c+3); m.ylim = (-6, 6)
    m.legend = [("represented", "represented (W)"), ("fuzz", "fuzz-live"),
                ("moat", "moat (E1)"), ("notcond", "empty: ¬(2)/E5"),
                ("finger", "fingers"), ("keystone", "keystone")]
    return m


if __name__ == "__main__":
    out = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(out, exist_ok=True)
    man = build()
    man.to_json(f"{out}/double-window.json")
    print(render_png(man, f"{out}/double-window.png", figw=15))
    print("validate:", man.validate())
