#!/usr/bin/env python3
"""Visualize the rejected and repaired counter end-of-word routes.

The two manifests in this example compare two coordinate families.
The rejected manifest marks the two cells reused by
successive returns.  The repaired manifest shows the three-lane staircase and
the two serialized delimiter blockers.  Neither manifest proves path
freshness, attachment legality, or aTAM producibility; those claims belong to
the corresponding Lean declarations.
"""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from tileviz import (Bond, CameraPreset3D, Manifest, render_interactive3d,
                     render_isometric, render_png)


def rejected_route(width: int, row: int) -> list[tuple[int, int, int]]:
    """Return the original route whose four-plane descent reuses cells."""
    x_end = 4 * width
    y = -2 * row
    head_offsets = [
        (-1, 0, 0), (0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0),
        (1, -1, 0), (1, -2, 0), (1, -2, 1), (0, -2, 1),
        (0, -2, 2), (1, -2, 2), (2, -2, 2), (2, -2, 1),
        (2, -2, 0), (2, -2, -1), (1, -2, -1), (0, -2, -1),
        (0, -2, -2), (1, -2, -2), (2, -2, -2), (3, -2, -2),
        (3, -2, -1), (3, -2, 0), (3, -2, 1), (3, -2, 2),
        (3, -2, 3), (3, -2, 4), (3, -2, 5),
    ]
    head = [(x_end + dx, y + dy, z) for dx, dy, z in head_offsets]
    rail = [(x, y - 2, 5) for x in range(x_end + 2, -3, -1)]
    tail = [(-2, y - 2, z) for z in range(4, -1, -1)]
    return head + rail + tail + [(-1, y - 2, 0), (0, y - 2, 0)]


def repaired_route(width: int, row: int) -> list[tuple[int, int, int]]:
    """Return the accepted staircase repair, with a 38-cell fixed head."""
    x_end = 4 * width
    y = -2 * row
    head = [
        (x_end - 1, y, 0), (x_end, y, 0), (x_end, y + 1, 0),
        (x_end + 1, y + 1, 0), (x_end + 1, y, 0),
        (x_end + 2, y, 0), (x_end + 2, y - 1, 0),
        (x_end + 3, y - 1, 0), (x_end + 3, y - 2, 0),
        (x_end + 3, y - 2, 1), (x_end + 2, y - 2, 1),
        (x_end + 1, y - 2, 1), (x_end, y - 2, 1),
        (x_end, y - 2, 2), (x_end + 1, y - 2, 2),
        (x_end + 2, y - 2, 2), (x_end + 3, y - 2, 2),
        (x_end + 4, y - 2, 2), (x_end + 4, y - 2, 1),
        (x_end + 4, y - 2, 0), (x_end + 4, y - 2, -1),
        (x_end + 3, y - 2, -1), (x_end + 2, y - 2, -1),
        (x_end + 1, y - 2, -1), (x_end, y - 2, -1),
        (x_end, y - 2, -2), (x_end + 1, y - 2, -2),
        (x_end + 2, y - 2, -2), (x_end + 3, y - 2, -2),
        (x_end + 4, y - 2, -2), (x_end + 5, y - 2, -2),
        (x_end + 5, y - 2, -1), (x_end + 5, y - 2, 0),
        (x_end + 5, y - 2, 1), (x_end + 5, y - 2, 2),
        (x_end + 5, y - 2, 3), (x_end + 5, y - 2, 4),
        (x_end + 5, y - 2, 5),
    ]
    rail = [(x, y - 2, 5) for x in range(x_end + 4, -3, -1)]
    tail = [(-2, y - 2, z) for z in range(4, -1, -1)]
    return head + rail + tail + [(-1, y - 2, 0), (0, y - 2, 0)]


def _add_path_bonds(manifest: Manifest,
                    paths: list[list[tuple[int, int, int]]]) -> None:
    """Add each route edge once, even when rejected routes share an edge."""
    seen: set[tuple[tuple[int, int, int], tuple[int, int, int]]] = set()
    for path in paths:
        for left, right in zip(path, path[1:]):
            edge = tuple(sorted((left, right)))
            if edge not in seen:
                manifest.bonds.append(Bond(left, right))
                seen.add(edge)


def build_rejected(width: int = 2) -> Manifest:
    """Build two consecutive rejected returns with reused cells in red."""
    first = rejected_route(width, 0)
    second = rejected_route(width, 1)
    first_set, second_set = set(first), set(second)
    overlap = first_set & second_set
    manifest = Manifest(
        title="Rejected EOW return: two cells are reused by the next row"
    )
    for position in sorted(first_set | second_set):
        if position in overlap:
            role, label = "notcond", "×2"
        elif position in first_set:
            role, label = "simtile", None
        else:
            role, label = "fuzztile", None
        manifest.cell(*position[:2], role, z=position[2], label=label)
    _add_path_bonds(manifest, [first, second])
    manifest.legend = [
        ("simtile", "return r"),
        ("fuzztile", "return r+1"),
        ("notcond", "same lattice cell claimed twice"),
    ]
    return manifest


def build_repaired(width: int = 2) -> Manifest:
    """Build two disjoint repaired returns and mark their delimiter blockers."""
    first = repaired_route(width, 0)
    second = repaired_route(width, 1)
    if set(first) & set(second):
        raise ValueError("repaired routes unexpectedly overlap")
    x_end = 4 * width
    blockers = {
        (x_end, -2, 1), (x_end, -2, -1),
        (x_end, -4, 1), (x_end, -4, -1),
    }
    seals = {(x_end + 5, -2, 5), (x_end + 5, -4, 5)}
    manifest = Manifest(
        title="Repaired EOW return: a three-lane staircase prevents reuse"
    )
    for position in first:
        role = "highlight" if position in blockers else (
            "seed" if position in seals else "arm"
        )
        label = "B" if position in blockers else ("S" if position in seals else None)
        manifest.cell(*position[:2], role, z=position[2], label=label)
    for position in second:
        role = "highlight" if position in blockers else (
            "seed" if position in seals else "fuzztile"
        )
        label = "B" if position in blockers else ("S" if position in seals else None)
        manifest.cell(*position[:2], role, z=position[2], label=label)
    _add_path_bonds(manifest, [first, second])
    manifest.legend = [
        ("arm", "repaired return r"),
        ("fuzztile", "repaired return r+1"),
        ("highlight", "serialized next-row blockers"),
        ("seed", "return-rail seal"),
    ]
    return manifest


def _write_views(name: str, manifest: Manifest, camera: CameraPreset3D,
                 output: str) -> None:
    """Validate one manifest, then emit all static and interactive views."""
    errors = manifest.validate()
    if errors:
        raise ValueError(f"{name} manifest invalid: {errors}")
    stem = os.path.join(output, name)
    manifest.to_json(stem + ".manifest.json")
    camera.to_json(stem + ".camera.json")
    render_png(manifest, stem + "-layers.png")
    render_isometric(manifest, stem + "-isometric.svg")
    render_interactive3d(manifest, stem + "-interactive.html", camera)


if __name__ == "__main__":
    output = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(output, exist_ok=True)
    default_camera = CameraPreset3D(
        azimuth_deg=42,
        elevation_deg=24,
        distance=2.35,
        visible_layers=list(range(-2, 6)),
        show_ports=False,
        show_labels=True,
    )
    _write_views("counter-eow-rejected", build_rejected(), default_camera, output)
    _write_views("counter-eow-repaired", build_repaired(), default_camera, output)
    print("validated and rendered both EOW coordinate manifests")
