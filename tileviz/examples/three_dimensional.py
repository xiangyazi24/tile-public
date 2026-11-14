#!/usr/bin/env python3
"""Small connected 3D assembly demonstrating the isometric backend.

The z=±1 tiles are face-adjacent shadow neighbours of a central slice tile.
The image is explanatory output; manifest validation is not a proof of aTAM
producibility or of any Lean predicate.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from tileviz import (Bond, CameraPreset3D, Manifest, PortFace,
                     render_interactive3d, render_isometric, render_png)


def build():
    manifest = Manifest(
        title=(
            "A connected 3D tile assembly: represented z=0 arm with legal "
            "face-adjacent y- and z-shadow tiles"
        )
    )
    manifest.cell(0, 0, "seed", label="σ")
    for x in range(1, 5):
        manifest.cell(x, 0, "arm", label=str(x))
    manifest.cell(3, 1, "fuzztile", label="+y")
    manifest.cell(3, -1, "fuzztile", label="-y")
    manifest.cell(3, 0, "fuzztile", z=1, label="+z")
    manifest.cell(3, 0, "fuzztile", z=-1, label="-z")

    chain = [(x, 0, 0) for x in range(5)]
    manifest.bonds.extend(
        Bond(chain[index], chain[index + 1]) for index in range(len(chain) - 1)
    )
    center = (3, 0, 0)
    manifest.bonds.extend(
        [
            Bond(center, (3, 1, 0)),
            Bond(center, (3, -1, 0)),
            Bond(center, (3, 0, 1)),
            Bond(center, (3, 0, -1)),
        ]
    )
    manifest.ports.extend(
        [
            PortFace(3, 0, "U", z=1, color="darkgreen", label="U"),
            PortFace(3, 0, "D", z=-1, color="crimson", label="D"),
        ]
    )
    manifest.legend = [
        ("seed", "seed"),
        ("arm", "represented arm on z=0"),
        ("fuzztile", "occupied clean-fuzz neighbour"),
    ]
    return manifest


if __name__ == "__main__":
    output = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(output, exist_ok=True)
    assembly = build()
    errors = assembly.validate()
    if errors:
        raise ValueError(f"manifest invalid: {errors}")
    assembly.to_json(os.path.join(output, "three-dimensional.json"))
    camera = CameraPreset3D()
    camera.to_json(os.path.join(output, "three-dimensional.camera.json"))
    print(render_isometric(assembly, os.path.join(output, "three-dimensional-iso.png")))
    print(render_isometric(assembly, os.path.join(output, "three-dimensional-iso.svg")))
    print(render_png(assembly, os.path.join(output, "three-dimensional-layers.png")))
    print(render_interactive3d(
        assembly,
        os.path.join(output, "three-dimensional-interactive.html"),
        camera,
    ))
    print("validate: []")
