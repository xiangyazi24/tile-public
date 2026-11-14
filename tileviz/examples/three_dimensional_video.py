#!/usr/bin/env python3
"""Manim 3D tour of the same manifest as ``three_dimensional.py``.

The first camera is loaded from ``out/three-dimensional.camera.json`` when it
exists.  That is the file downloaded by the interactive viewer, so a useful
browser angle becomes a reproducible opening shot without re-entering angles.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from three_dimensional import build
from tileviz import CameraPreset3D, Storyboard3D
from tileviz.manim3d import render_manifest3d
from tileviz.narrate import narrate3d


def storyboard(first):
    all_layers = [-1, 0, 1]
    board = Storyboard3D(
        title="A three-dimensional tile assembly",
        outro=(
            "The picture aids geometric reasoning; the coordinate manifest "
            "and Lean definitions carry the formal claim."
        ),
    )
    board.shot(
        "Rotate the connected assembly: the blue arm lies in z = 0.",
        first,
        move_time=1.8,
        hold=1.0,
    )
    board.shot(
        "A second camera angle exposes adjacency that a fixed projection hides.",
        CameraPreset3D(azimuth_deg=135, elevation_deg=24, distance=2.15,
                       visible_layers=all_layers),
        move_time=3.0,
        hold=1.0,
    )
    board.shot(
        "Explode the z layers without changing their manifest coordinates.",
        CameraPreset3D(azimuth_deg=120, elevation_deg=20, distance=2.3,
                       layer_gap=.85, visible_layers=all_layers),
        move_time=2.5,
        hold=1.5,
    )
    board.shot(
        "Isolate z = +1 and inspect the upper shadow tile.",
        CameraPreset3D(azimuth_deg=52, elevation_deg=32, distance=2.05,
                       layer_gap=.85, visible_layers=[1],
                       show_bonds=False, show_ports=True, show_labels=True),
        move_time=2.4,
        hold=1.5,
        focus=(3, 0, 1),
    )
    board.shot(
        "Restore all layers: the vertical bond joins z = 0 to z = +1.",
        CameraPreset3D(azimuth_deg=42, elevation_deg=28, distance=2.15,
                       layer_gap=.35, visible_layers=all_layers),
        move_time=2.5,
        hold=1.5,
        focus=(3, 0, 1),
    )
    return board


if __name__ == "__main__":
    args = [arg for arg in sys.argv[1:] if arg != "--narrate"]
    quality = args[0] if args else "low_quality"
    narrated = "--narrate" in sys.argv[1:]
    output = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(output, exist_ok=True)
    camera_path = os.path.join(output, "three-dimensional.camera.json")
    first = (CameraPreset3D.from_json(camera_path)
             if os.path.exists(camera_path) else CameraPreset3D())
    assembly = build()
    board = storyboard(first)
    if narrated:
        narrate3d(
            board,
            os.path.join(output, "three-dimensional-narration"),
            voice="en-US-AndrewNeural",
        )
    board.to_json(os.path.join(output, "three-dimensional.storyboard3d.json"))
    print(render_manifest3d(
        assembly,
        board,
        os.path.join(output, "three-dimensional-manim"),
        quality=quality,
    ))
