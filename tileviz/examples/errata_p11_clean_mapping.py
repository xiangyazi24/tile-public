#!/usr/bin/env python3
"""Three-dimensional audit diagram for the page-11 clean-map repair.

The diagram works at *macroblock-coordinate* level.  The blue cube is a
represented block, yellow cubes are legal one-face fuzz positions, and pale
red/gray cubes are empty address markers at simulator L1 distance two.  The
markers are rendered as cubes only so their 3D coordinates can be inspected;
they do not assert occupancy or producibility.

The coordinate manifest is explanatory data, not a Lean certificate.  The
formal statements are in ``Tile/Blocks/Clean.lean`` and
``Tile/Negative/ThreeD/Clean.lean``.
"""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from tileviz import (CameraPreset3D, Manifest, render_interactive3d,
                     render_isometric, render_png)


def build() -> Manifest:
    manifest = Manifest(
        title=(
            "Page-11 clean mapping: full simulator L1 distance retains "
            "macro-height"
        )
    )

    # Occupied examples allowed by the repaired clean predicate.
    manifest.cell(0, 0, "represented", z=0, label="represented")
    manifest.cell(0, 0, "fuzztile", z=1, label="L1=1")
    manifest.cell(1, 0, "fuzztile", z=0, label="L1=1")

    # Empty coordinate markers.  Their roles and labels explicitly say that
    # these are sites ruled out by the repaired predicate, not occupied tiles.
    manifest.cell(0, 0, "empty2", z=2, label="EMPTY L1=2")
    manifest.cell(1, 0, "notcond", z=1, label="EMPTY L1=2")

    manifest.legend = [
        ("represented", "represented target macroblock"),
        ("fuzztile", "legal occupied one-face fuzz"),
        ("empty2", "empty address marker: remote height"),
        ("notcond", "empty address marker: diagonal"),
    ]
    return manifest


def main() -> None:
    output = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(output, exist_ok=True)
    manifest = build()
    errors = manifest.validate()
    if errors:
        raise ValueError(f"clean-map manifest invalid: {errors}")

    stem = os.path.join(output, "errata-p11-clean-mapping")
    manifest.to_json(stem + ".manifest.json")
    camera = CameraPreset3D(
        azimuth_deg=42,
        elevation_deg=25,
        distance=2.2,
        visible_layers=[0, 1, 2],
        show_bonds=False,
        show_ports=False,
        show_labels=True,
    )
    camera.to_json(stem + ".camera.json")
    print(render_isometric(manifest, stem + "-iso.png"))
    print(render_isometric(manifest, stem + "-iso.svg"))
    print(render_png(manifest, stem + "-layers.png"))
    print(render_interactive3d(manifest, stem + "-interactive.html", camera))
    print("validate: []")


if __name__ == "__main__":
    main()
