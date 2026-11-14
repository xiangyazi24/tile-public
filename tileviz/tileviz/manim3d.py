"""Manim ``ThreeDScene`` bridge for coordinate manifests.

The browser renderer and this video renderer consume the same
``Manifest`` and :mod:`tileviz.scene3d` camera/storyboard JSON.  A researcher
can therefore rotate and explode a configuration interactively, download the
camera preset, and use that preset as the first shot of a reproducible video.

This is an untrusted explanatory backend.  It deliberately performs no aTAM
inference; cells, bonds, and oriented ports are drawn exactly as listed.
"""
from __future__ import annotations

import os
import shutil

from . import style
from .manim_scene import PAD, _audio_len, _mux_subs, _write_srt
from .scene3d import CameraPreset3D, Storyboard3D, display_z


def _manim_color(value):
    """Normalize CSS/matplotlib color names to Manim's accepted hex form."""
    from matplotlib.colors import to_hex
    return to_hex(value)


def _scene_center(manifest, gap):
    if not manifest.cells:
        return (0.0, 0.0, 0.0)
    xs = [cell.x + 0.5 for cell in manifest.cells]
    ys = [cell.y + 0.5 for cell in manifest.cells]
    zs = [display_z(cell.z + 0.5, cell.z, gap) for cell in manifest.cells]
    return ((min(xs) + max(xs)) / 2,
            (min(ys) + max(ys)) / 2,
            (min(zs) + max(zs)) / 2)


def _fit_scale(manifest, max_gap):
    """Fit the complete coordinate extent, enlarging only compact scenes.

    The span is computed over every manifest cell and the largest storyboard
    layer gap.  Large assemblies therefore shrink to a wide global view
    instead of being clipped by a locally chosen camera shot; small gadgets
    may grow modestly so their geometry remains legible.
    """
    if not manifest.cells:
        return 1.0
    xs = [cell.x for cell in manifest.cells]
    ys = [cell.y for cell in manifest.cells]
    zs = [display_z(cell.z, cell.z, max_gap) for cell in manifest.cells]
    span = max(max(xs) - min(xs) + 1,
               max(ys) - min(ys) + 1,
               max(zs) - min(zs) + 1,
               1.0)
    return min(1.6, 5.7 / span)


def _scaled_scene_point(coordinate, camera, scale, manifest):
    """Map one lattice cell center into the fitted Manim scene.

    Assembly cubes are first centered as a group and then fitted to the global
    extent.  A focus marker is a separate mobject, so scaling that marker about
    its own center would resize it without moving it with the assembly.  This
    helper applies the same translation and global scale explicitly to the
    marker's position.
    """
    x, y, z = coordinate
    center = _scene_center(manifest, camera.layer_gap)
    raw = (
        x + .5,
        y + .5,
        display_z(z + .5, z, camera.layer_gap),
    )
    return tuple((value - origin) * scale
                 for value, origin in zip(raw, center))


def _port_face(port, gap):
    """Return a raw Manim square on the owner cell's oriented face."""
    from manim import PI, RIGHT, UP, Square
    import numpy as np

    color = _manim_color(port.color)
    square = Square(side_length=0.86, color=color, stroke_width=5)
    square.set_fill(color, opacity=0.22)
    x, y, z = port.x, port.y, display_z(port.z, port.z, gap)
    if port.dir == "E":
        square.rotate(PI / 2, axis=UP).move_to(np.array([x + 1.005, y + .5, z + .5]))
    elif port.dir == "W":
        square.rotate(PI / 2, axis=UP).move_to(np.array([x - .005, y + .5, z + .5]))
    elif port.dir == "N":
        square.rotate(PI / 2, axis=RIGHT).move_to(np.array([x + .5, y + 1.005, z + .5]))
    elif port.dir == "S":
        square.rotate(PI / 2, axis=RIGHT).move_to(np.array([x + .5, y - .005, z + .5]))
    elif port.dir == "U":
        square.move_to(np.array([x + .5, y + .5, z + 1.005]))
    elif port.dir == "D":
        square.move_to(np.array([x + .5, y + .5, z - .005]))
    else:
        raise ValueError(f"unknown face direction {port.dir!r}")
    return square


def _visible(camera, layers):
    return camera.visible_layers is None or set(layers) <= set(camera.visible_layers)


def _build_assembly(manifest, camera, scale):
    """Build one fixed-order scene state suitable as a Transform target."""
    from manim import Cube, Line3D, Text, VGroup
    import numpy as np

    gap = camera.layer_gap
    center = np.array(_scene_center(manifest, gap))
    group = VGroup()

    # Stable object order is essential: successive scene states are connected
    # by Transform, so corresponding submobjects must denote the same manifest
    # object even when a layer becomes hidden.
    for cell in manifest.cells:
        face, edge, alpha, _ = style.get(cell.role)
        shown = _visible(camera, {cell.z})
        cube = Cube(
            side_length=0.92,
            fill_color=face,
            fill_opacity=alpha if shown else 0.025,
            stroke_color=edge,
            stroke_width=1.3,
        )
        cube.set_stroke(opacity=1.0 if shown else 0.04)
        cube.move_to(np.array([
            cell.x + .5,
            cell.y + .5,
            display_z(cell.z + .5, cell.z, gap),
        ]))
        group.add(cube)

    for bond in manifest.bonds:
        shown = camera.show_bonds and _visible(
            camera, {int(bond.a[2]), int(bond.b[2])}
        )
        start = np.array([
            bond.a[0] + .5,
            bond.a[1] + .5,
            display_z(bond.a[2] + .5, int(bond.a[2]), gap),
        ])
        end = np.array([
            bond.b[0] + .5,
            bond.b[1] + .5,
            display_z(bond.b[2] + .5, int(bond.b[2]), gap),
        ])
        line = Line3D(start=start, end=end, thickness=.035,
                      color="#d62728", resolution=8)
        line.set_opacity(1.0 if shown else 0.0)
        group.add(line)

    for port in manifest.ports:
        shown = camera.show_ports and _visible(camera, {port.z})
        square = _port_face(port, gap)
        square.set_opacity(1.0 if shown else 0.0)
        group.add(square)

    for cell in manifest.cells:
        if cell.label:
            shown = camera.show_labels and _visible(camera, {cell.z})
            label = Text(str(cell.label), font_size=24, color="#111111")
            label.scale(.022)
            label.move_to(np.array([
                cell.x + .5,
                cell.y + .5,
                display_z(cell.z + 1.015, cell.z, gap),
            ]))
            label.set_opacity(1.0 if shown else 0.0)
            group.add(label)

    group.shift(-center)
    group.scale(scale)
    return group


def _focus_cube(coordinate, camera, scale, manifest):
    from manim import Cube, YELLOW
    import numpy as np

    cube = Cube(side_length=1.06, fill_opacity=0.0,
                stroke_color=YELLOW, stroke_width=5)
    if coordinate is None:
        cube.set_opacity(0.0)
        coordinate = (0, 0, 0)
    cube.move_to(np.array(
        _scaled_scene_point(coordinate, camera, scale, manifest)
    ))
    cube.scale(scale)
    return cube


def _fitted_caption(text, font_size=25):
    from manim import Text, config
    import textwrap

    wrapped = "\n".join(textwrap.wrap(text, 58))
    caption = Text(wrapped, font_size=font_size, line_spacing=.8,
                   color="#172033")
    # Leave a full unit of margin on each side.  Text's font bounding box can
    # extend slightly beyond its reported glyph width, especially for titles.
    maximum = config.frame_width - 2.0
    if caption.width > maximum:
        caption.scale(maximum / caption.width)
    return caption


def _narration_start(scene, shot, subtitle_events):
    """Start one shot's audio and record the event for SRT generation."""
    if not shot.audio:
        return
    start = float(getattr(scene.renderer, "time", 0.0))
    scene.add_sound(shot.audio)
    if subtitle_events is not None:
        subtitle_events.append([
            start,
            shot.narration or shot.caption,
            _audio_len(shot.audio),
            shot.audio,
        ])


def _narrated_hold(shot, elapsed):
    if not shot.audio:
        return shot.hold
    return max(shot.hold, _audio_len(shot.audio) + PAD - elapsed)


def build_scene_class(manifest, board, subtitle_events=None):
    """Construct a ``ThreeDScene`` subclass for programmatic rendering."""
    from manim import (Create, FadeIn, FadeOut, ThreeDScene, Transform,
                       UP, DOWN)

    max_gap = max(shot.camera.layer_gap for shot in board.shots)
    scale = _fit_scale(manifest, max_gap)

    class ManifestThreeDScene(ThreeDScene):
        def construct(self):
            first = board.shots[0]
            phi, theta, zoom = first.camera.manim_angles()
            self.set_camera_orientation(phi=phi, theta=theta, zoom=zoom)

            title = _fitted_caption(board.title or manifest.title, 28)
            title.to_edge(UP, buff=.16)
            self.add_fixed_in_frame_mobjects(title)
            self.play(FadeIn(title, run_time=.5))

            assembly = _build_assembly(manifest, first.camera, scale)
            focus = _focus_cube(first.focus, first.camera, scale, manifest)
            caption = _fitted_caption(first.caption)
            caption.to_edge(DOWN, buff=.22)
            self.add_fixed_in_frame_mobjects(caption)
            first_move = max(.8, first.move_time)
            _narration_start(self, first, subtitle_events)
            self.play(Create(assembly, run_time=first_move),
                      FadeIn(caption, run_time=.5),
                      FadeIn(focus, run_time=.5))
            self.wait(_narrated_hold(first, first_move))

            for shot in board.shots[1:]:
                target = _build_assembly(manifest, shot.camera, scale)
                target_focus = _focus_cube(
                    shot.focus, shot.camera, scale, manifest
                )
                next_caption = _fitted_caption(shot.caption)
                next_caption.to_edge(DOWN, buff=.22)
                self.add_fixed_in_frame_mobjects(next_caption)
                phi, theta, zoom = shot.camera.manim_angles()
                _narration_start(self, shot, subtitle_events)
                self.move_camera(
                    phi=phi,
                    theta=theta,
                    zoom=zoom,
                    added_anims=[
                        Transform(assembly, target),
                        Transform(focus, target_focus),
                        FadeOut(caption, run_time=min(.45, shot.move_time)),
                        FadeIn(next_caption, run_time=min(.55, shot.move_time)),
                    ],
                    run_time=shot.move_time,
                )
                self.remove(caption)
                caption = next_caption
                self.wait(_narrated_hold(shot, shot.move_time))

            if board.outro:
                outro = _fitted_caption(board.outro, 27)
                outro.to_edge(DOWN, buff=.22)
                self.add_fixed_in_frame_mobjects(outro)
                if board.outro_audio:
                    start = float(getattr(self.renderer, "time", 0.0))
                    self.add_sound(board.outro_audio)
                    if subtitle_events is not None:
                        subtitle_events.append([
                            start, board.outro, _audio_len(board.outro_audio),
                            board.outro_audio,
                        ])
                self.play(FadeOut(caption), FadeIn(outro))
                self.wait(max(2.0, _audio_len(board.outro_audio) + PAD - 1.0)
                          if board.outro_audio else 2.0)

    return ManifestThreeDScene


def render_manifest3d(manifest, board, out_stem, quality="low_quality",
                      srt=True, sub_lang="eng"):
    """Render MP4 and, when narration exists, SRT plus soft subtitles."""
    from manim import tempconfig

    errors = manifest.validate()
    if errors:
        raise ValueError(f"manifest invalid: {errors}")
    errors = board.validate(set(manifest.layers()))
    if errors:
        raise ValueError(f"3D storyboard invalid: {errors}")

    out_dir = os.path.dirname(os.path.abspath(out_stem)) or "."
    os.makedirs(out_dir, exist_ok=True)
    subtitle_events = [] if srt else None
    scene_class = build_scene_class(manifest, board, subtitle_events)
    with tempconfig({
        "quality": quality,
        "output_file": os.path.basename(out_stem),
        "media_dir": os.path.join(out_dir, ".manim-media-3d"),
        "disable_caching": True,
        "progress_bar": "none",
        "verbosity": "WARNING",
        "background_color": "#f5f7fb",
    }):
        scene = scene_class()
        scene.render()
        source = scene.renderer.file_writer.movie_file_path
        video_end = float(getattr(scene.renderer, "time", 0.0))
    target = out_stem + ".mp4"
    shutil.copy(source, target)
    if srt and subtitle_events:
        srt_path = _write_srt(subtitle_events, out_stem + ".srt", video_end)
        _mux_subs(target, srt_path, sub_lang)
    return target
