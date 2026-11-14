#!/usr/bin/env python3
"""Researcher-facing Manim 3D explanation of the page-11 typed repair.

Usage:
    python3 errata_p11_clean_mapping_video.py low_quality
    python3 errata_p11_clean_mapping_video.py high_quality --narrate

The manifest and storyboard are the reproducible explanatory records.  The
render is not a proof of cleanliness, occupancy, or aTAM producibility.
"""
from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from errata_p11_clean_mapping import build
from tileviz import CameraPreset3D, Storyboard3D
from tileviz.manim3d import render_manifest3d
from tileviz.narrate import narrate3d


def storyboard(first: CameraPreset3D) -> Storyboard3D:
    layers = [0, 1, 2]
    board = Storyboard3D(
        title="Page 11: why clean mapping must retain simulator height",
        outro=(
            "The animation explains the repair. The Lean predicate and its "
            "derived confinement lemmas carry the mathematical claim."
        ),
    )
    board.shot(
        "Blue is represented; yellow sites are legal one-face fuzz. Pale "
        "cubes mark empty candidate addresses, not occupied tiles.",
        first,
        move_time=1.8,
        hold=1.4,
        focus=(0, 0, 0),
        narration=(
            "Work at macroblock coordinates. The blue block represents one "
            "target tile. Yellow blocks show two legal occupied fuzz sites, "
            "each one simulator face away. Pale cubes are only empty address "
            "markers; they do not claim occupancy."
        ),
    )
    board.shot(
        "The direct z-shadow at (0,0,1) has full simulator L1 distance 1.",
        CameraPreset3D(
            azimuth_deg=30,
            elevation_deg=18,
            distance=2.05,
            visible_layers=layers,
            show_bonds=False,
            show_ports=False,
            show_labels=True,
        ),
        move_time=2.2,
        hold=1.2,
        focus=(0, 0, 1),
        narration=(
            "The direct vertical shadow at zero, zero, one is one face from "
            "the represented block. The repaired clean predicate therefore "
            "allows it as fuzz."
        ),
    )
    board.shot(
        "The remote site (0,0,2) has full L1 distance 2, although projection "
        "erases its height.",
        CameraPreset3D(
            azimuth_deg=55,
            elevation_deg=16,
            distance=2.2,
            layer_gap=.75,
            visible_layers=layers,
            show_bonds=False,
            show_ports=False,
            show_labels=True,
        ),
        move_time=2.6,
        hold=1.5,
        focus=(0, 0, 2),
        narration=(
            "Now explode the height layers. The remote site at height two is "
            "two simulator faces away, so it must be empty. A projected "
            "distance calculation sends both heights to the same target "
            "coordinate and loses exactly this distinction."
        ),
    )
    board.shot(
        "The diagonal site (1,0,1) also has full L1 distance 2; projection "
        "sees only the planar distance 1.",
        CameraPreset3D(
            azimuth_deg=128,
            elevation_deg=23,
            distance=2.1,
            layer_gap=.55,
            visible_layers=layers,
            show_bonds=False,
            show_ports=False,
            show_labels=True,
        ),
        move_time=2.5,
        hold=1.5,
        focus=(1, 0, 1),
        narration=(
            "The diagonal site moves once in x and once in z, so its full L "
            "one distance is two and it is forbidden. Projection sees only "
            "the planar move and incorrectly reports distance one."
        ),
    )
    board.shot(
        "The conservative typed repair measures one-face distance in the "
        "simulator macrogrid, then projects represented blocks to the target.",
        CameraPreset3D(
            azimuth_deg=42,
            elevation_deg=25,
            distance=2.2,
            layer_gap=.2,
            visible_layers=layers,
            show_bonds=False,
            show_ports=False,
            show_labels=True,
        ),
        move_time=2.4,
        hold=1.8,
        narration=(
            "The conservative typed repair keeps the one-face test in the "
            "three-dimensional simulator macrogrid. Projection is used only "
            "to identify which target block is represented. This yields the "
            "height confinement consumed by the machine-checked proof."
        ),
    )
    return board


def main(quality: str, narrated: bool, voice: str | None) -> None:
    output = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(output, exist_ok=True)
    stem = os.path.join(output, "errata-p11-clean-mapping-manim")
    camera_path = os.path.join(output, "errata-p11-clean-mapping.camera.json")
    first = (
        CameraPreset3D.from_json(camera_path)
        if os.path.exists(camera_path)
        else CameraPreset3D(
            azimuth_deg=42,
            elevation_deg=25,
            distance=2.2,
            visible_layers=[0, 1, 2],
            show_bonds=False,
            show_ports=False,
            show_labels=True,
        )
    )
    manifest = build()
    board = storyboard(first)
    manifest.to_json(os.path.join(output, "errata-p11-clean-mapping.manifest.json"))
    if narrated:
        narrate3d(
            board,
            os.path.join(output, "errata-p11-clean-mapping-narration"),
            voice=voice or "en-US-AndrewNeural",
        )
    board.to_json(stem + ".storyboard3d.json")
    print(render_manifest3d(manifest, board, stem, quality=quality))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("quality", nargs="?", default="low_quality")
    parser.add_argument("--narrate", action="store_true")
    parser.add_argument("--voice", default=None)
    args = parser.parse_args()
    main(args.quality, args.narrate, args.voice)
