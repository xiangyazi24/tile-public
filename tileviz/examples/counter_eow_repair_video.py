#!/usr/bin/env python3
"""Render two Manim 3D explanations of the counter EOW route repair.

Usage:
    python3 counter_eow_repair_video.py low_quality
    python3 counter_eow_repair_video.py high_quality --narrate

The coordinate manifests and storyboards are reproducible explanatory data.
The videos are not evidence for path freshness or attachment legality.
"""
from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from counter_eow_repair import build_rejected, build_repaired
from tileviz import CameraPreset3D, Storyboard3D
from tileviz.manim3d import render_manifest3d
from tileviz.narrate import narrate3d


LAYERS = list(range(-2, 6))


def rejected_storyboard() -> Storyboard3D:
    """Explain the shift-by-two collision in the rejected return."""
    board = Storyboard3D(
        title="Why the first end-of-word return geometry fails",
        outro=(
            "This is a defect in our reconstructed coordinates, not in a "
            "printed tile table. Lean records the two exact equalities."
        ),
    )
    board.shot(
        "Start wide: two consecutive returns occupy four nearby y-planes.",
        CameraPreset3D(42, 24, 2.35, visible_layers=LAYERS,
                       show_ports=False, show_labels=False),
        move_time=1.8,
        hold=1.2,
    )
    board.shot(
        "Both descents use the same x-z lane while rows shift by two in y.",
        CameraPreset3D(93, 12, 2.05, layer_gap=.35,
                       visible_layers=LAYERS, show_ports=False,
                       show_labels=True),
        move_time=2.5,
        hold=1.6,
        focus=(9, -1, 0),
    )
    board.shot(
        "The red cells belong to both paths, so a placement plan repeats them.",
        CameraPreset3D(128, 18, 1.85, layer_gap=.55,
                       visible_layers=[0], show_bonds=True,
                       show_ports=False, show_labels=True),
        move_time=2.3,
        hold=2.7,
        focus=(9, -2, 0),
    )
    board.shot(
        "The route is rejected before it enters the formal construction.",
        CameraPreset3D(42, 24, 2.35, visible_layers=LAYERS,
                       show_ports=False, show_labels=True),
        move_time=2.0,
        hold=1.6,
    )
    return board


def repaired_storyboard() -> Storyboard3D:
    """Explain how the accepted staircase keeps consecutive returns disjoint."""
    board = Storyboard3D(
        title="The repaired end-of-word return geometry",
        outro=(
            "The staircase explains the geometry. Lean must still prove "
            "Nodup, every contact ledger, and the exact attachment semantics."
        ),
    )
    board.shot(
        "Start wide: both complete returns remain visible, including the rails.",
        CameraPreset3D(42, 24, 2.45, visible_layers=LAYERS,
                       show_ports=False, show_labels=False),
        move_time=1.8,
        hold=1.3,
    )
    board.shot(
        "The entry descends through three x-lanes, two consecutive y-planes each.",
        CameraPreset3D(96, 13, 2.05, visible_layers=[0],
                       show_bonds=True, show_ports=False, show_labels=False),
        move_time=2.5,
        hold=1.7,
        focus=(10, -1, 0),
    )
    board.shot(
        "A shift by two cannot reuse a lane that contains only consecutive planes.",
        CameraPreset3D(132, 18, 1.95, layer_gap=.35,
                       visible_layers=[0], show_bonds=True,
                       show_ports=False, show_labels=False),
        move_time=2.4,
        hold=2.6,
        focus=(11, -2, 0),
    )
    board.shot(
        "The z-loop installs both blockers before the highlighted rail seal.",
        CameraPreset3D(46, 17, 2.1, layer_gap=.75,
                       visible_layers=LAYERS, show_bonds=True,
                       show_ports=False, show_labels=True),
        move_time=2.7,
        hold=1.8,
        focus=(13, -2, 5),
    )
    board.shot(
        "Restore the wide view: the repair keeps one fixed finite route shape.",
        CameraPreset3D(42, 24, 2.45, visible_layers=LAYERS,
                       show_ports=False, show_labels=True),
        move_time=2.4,
        hold=1.7,
    )
    return board


def _render(name: str, manifest, board: Storyboard3D, output: str,
            quality: str, narrated: bool, voice: str | None) -> None:
    """Persist and render one validated manifest/storyboard pair."""
    errors = manifest.validate()
    if errors:
        raise ValueError(f"{name} manifest invalid: {errors}")
    stem = os.path.join(output, name)
    manifest.to_json(stem + ".manifest.json")
    if narrated:
        narrate3d(board, stem + "-narration",
                  voice=voice or "en-US-AndrewNeural")
    board.to_json(stem + ".storyboard3d.json")
    print(render_manifest3d(manifest, board, stem, quality=quality))


def main(quality: str, narrated: bool, voice: str | None) -> None:
    """Render the rejected and repaired videos at the selected quality."""
    output = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(output, exist_ok=True)
    _render("counter-eow-rejected-manim", build_rejected(),
            rejected_storyboard(), output, quality, narrated, voice)
    _render("counter-eow-repaired-manim", build_repaired(),
            repaired_storyboard(), output, quality, narrated, voice)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("quality", nargs="?", default="low_quality")
    parser.add_argument("--narrate", action="store_true")
    parser.add_argument("--voice", default=None)
    arguments = parser.parse_args()
    main(arguments.quality, arguments.narrate, arguments.voice)
