"""Mechanical checks for the shared interactive/Manim 3D data path."""
from __future__ import annotations

import json
import math
import os
import tempfile
import unittest

from tileviz import Bond, CameraPreset3D, Manifest, PortFace, Storyboard3D
from tileviz.manim3d import _fit_scale, _scaled_scene_point
from tileviz.render_plotly3d import _figure, render
from tileviz.scene3d import display_z


def small_manifest():
    manifest = Manifest(title="3D smoke test")
    manifest.cell(0, 0, "seed", z=0, label="sigma")
    manifest.cell(0, 0, "fuzztile", z=1, label="shadow")
    manifest.bonds.append(Bond((0, 0, 0), (0, 0, 1)))
    manifest.ports.append(PortFace(0, 0, "U", z=1, label="U"))
    return manifest


class CameraTests(unittest.TestCase):
    def test_plotly_eye_round_trip(self):
        original = CameraPreset3D(
            azimuth_deg=137.0,
            elevation_deg=31.0,
            distance=2.7,
            layer_gap=.8,
            visible_layers=[0, 1],
        )
        recovered = CameraPreset3D.from_plotly_eye(
            original.plotly_eye(),
            layer_gap=original.layer_gap,
            visible_layers=original.visible_layers,
        )
        self.assertTrue(math.isclose(recovered.azimuth_deg,
                                     original.azimuth_deg, abs_tol=1e-9))
        self.assertTrue(math.isclose(recovered.elevation_deg,
                                     original.elevation_deg, abs_tol=1e-9))
        self.assertTrue(math.isclose(recovered.distance,
                                     original.distance, abs_tol=1e-9))

    def test_json_round_trip(self):
        original = CameraPreset3D(layer_gap=.65, visible_layers=[-1, 1],
                                  show_bonds=False)
        self.assertEqual(CameraPreset3D.from_json(original.to_json()), original)

    def test_shared_exploded_transform(self):
        self.assertEqual(display_z(1.5, 1, .75), 2.25)
        self.assertEqual(display_z(-.5, -1, .75), -1.25)


class InteractiveTests(unittest.TestCase):
    def test_nonzero_initial_gap_is_not_double_counted(self):
        gap = .8
        figure = _figure(small_manifest(), CameraPreset3D(layer_gap=gap))
        for trace in figure.data:
            meta = trace.meta
            if not isinstance(meta, dict) or "base_z" not in meta:
                continue
            for actual, base, layer in zip(trace.z, meta["base_z"],
                                           meta["point_layers"]):
                if actual is not None:
                    self.assertTrue(math.isclose(
                        actual, base + gap * layer, abs_tol=1e-9
                    ))

    def test_self_contained_html_has_manipulation_and_export_controls(self):
        with tempfile.TemporaryDirectory() as directory:
            target = os.path.join(directory, "assembly.html")
            render(small_manifest(), target, CameraPreset3D())
            with open(target, encoding="utf-8") as stream:
                document = stream.read()
        self.assertIn("plotly.js", document.lower())
        self.assertIn("Explode z layers", document)
        self.assertIn("download Manim camera preset", document)
        self.assertIn("plotly_click", document)
        self.assertIn("coordinate", document)


class StoryboardTests(unittest.TestCase):
    def test_storyboard_round_trip(self):
        board = Storyboard3D(title="tour", outro="done")
        board.shot("inspect", CameraPreset3D(visible_layers=[1]),
                   focus=(0, 0, 1), narration="spoken inspection")
        recovered = Storyboard3D.from_json(board.to_json())
        self.assertEqual(recovered, board)
        self.assertEqual(recovered.validate({0, 1}), [])


class ManimLayoutTests(unittest.TestCase):
    def test_many_tiles_reduce_scale_using_the_global_extent(self):
        small = small_manifest()
        wide = Manifest(title="wide 3D assembly")
        for x in range(40):
            wide.cell(x, 0, "arm", z=0)
        # Distant shadow layers must also contribute to the widest storyboard
        # state, even if a later local shot hides them.
        wide.cell(20, 0, "fuzztile", z=-2)
        wide.cell(20, 0, "fuzztile", z=2)
        small_scale = _fit_scale(small, max_gap=0.0)
        wide_scale = _fit_scale(wide, max_gap=1.0)
        # Compact gadgets grow only to the explicit legibility cap.
        self.assertEqual(small_scale, 1.6)
        self.assertLess(wide_scale, small_scale)
        self.assertTrue(math.isclose(wide_scale * 40, 5.7, abs_tol=1e-9))

    def test_focus_position_uses_the_same_global_fit_as_the_assembly(self):
        manifest = Manifest(title="offset focus")
        manifest.cell(8, -4, "arm", z=-1)
        manifest.cell(18, 6, "arm", z=3)
        camera = CameraPreset3D(layer_gap=.5)
        scale = .4
        actual = _scaled_scene_point((8, -4, -1), camera, scale, manifest)
        center = (13.5, 1.5, 2.0)
        expected = tuple((value - origin) * scale for value, origin in zip(
            (8.5, -3.5, -1.0), center
        ))
        for result, target in zip(actual, expected):
            self.assertTrue(math.isclose(result, target, abs_tol=1e-9))


if __name__ == "__main__":
    unittest.main()
