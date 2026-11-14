"""Shared three-dimensional view data for interactive and Manim renderers.

The coordinate :class:`~tileviz.manifest.Manifest` remains the artifact of
record.  This module stores only *how a human is looking at it*: camera
direction, exploded-layer spacing, visibility, and a sequence of explanatory
shots.  Keeping that state as JSON is what lets a view chosen interactively in
the browser become a reproducible Manim camera move instead of a hand-redrawn
approximation.

All renderers in this package are untrusted explanatory tools.  Neither a
camera preset nor an animation establishes an aTAM or Lean proposition.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import json
import math


@dataclass
class CameraPreset3D:
    """A renderer-independent orbit-camera and layer-visibility preset.

    ``azimuth_deg`` is measured counter-clockwise from ``+x`` toward ``+y``;
    ``elevation_deg`` is measured above the ``xy`` plane.  ``distance`` is the
    dimensionless Plotly eye radius.  Manim preserves the same viewing ray and
    converts distance to its normalized zoom convention.

    A layer at integer height ``z`` is displayed at vertical offset
    ``layer_gap * z`` in addition to its mathematical coordinate.  Thus a
    positive gap produces an exploded view without changing the manifest.
    """

    azimuth_deg: float = 42.0
    elevation_deg: float = 28.0
    distance: float = 2.15
    layer_gap: float = 0.0
    visible_layers: list[int] | None = None
    show_bonds: bool = True
    show_ports: bool = True
    show_labels: bool = True

    def validate(self) -> list[str]:
        errors = []
        if not -90.0 < self.elevation_deg < 90.0:
            errors.append("elevation_deg must lie strictly between -90 and 90")
        if self.distance <= 0:
            errors.append("distance must be positive")
        if self.layer_gap < 0:
            errors.append("layer_gap must be nonnegative")
        if self.visible_layers is not None and len(set(self.visible_layers)) \
                != len(self.visible_layers):
            errors.append("visible_layers contains a duplicate")
        return errors

    def plotly_eye(self) -> dict[str, float]:
        """Convert the shared spherical convention to a Plotly camera eye."""
        azimuth = math.radians(self.azimuth_deg)
        elevation = math.radians(self.elevation_deg)
        horizontal = self.distance * math.cos(elevation)
        return {
            "x": horizontal * math.cos(azimuth),
            "y": horizontal * math.sin(azimuth),
            "z": self.distance * math.sin(elevation),
        }

    @staticmethod
    def from_plotly_eye(eye: dict[str, float], **kwargs) -> "CameraPreset3D":
        """Recover the shared convention from Plotly's Cartesian eye."""
        x = float(eye["x"])
        y = float(eye["y"])
        z = float(eye["z"])
        distance = math.sqrt(x * x + y * y + z * z)
        if distance == 0:
            raise ValueError("camera eye cannot be the origin")
        return CameraPreset3D(
            azimuth_deg=math.degrees(math.atan2(y, x)),
            elevation_deg=math.degrees(math.asin(z / distance)),
            distance=distance,
            **kwargs,
        )

    def manim_angles(self) -> tuple[float, float, float]:
        """Return ``(phi, theta, zoom)`` for ``ThreeDScene``.

        Manim uses polar angle ``phi`` from ``+z`` and azimuth ``theta`` in the
        ``xy`` plane.  Its zoom is not a physical eye radius, so only the
        monotone framing conversion is backend-specific; the viewing ray is
        exact.
        """
        phi = math.radians(90.0 - self.elevation_deg)
        theta = math.radians(self.azimuth_deg)
        zoom = 1.12 * 2.15 / self.distance
        return phi, theta, zoom

    def to_json(self, path: str | None = None) -> str:
        payload = json.dumps(asdict(self), indent=2, ensure_ascii=False)
        if path:
            with open(path, "w", encoding="utf-8") as stream:
                stream.write(payload)
        return payload

    @staticmethod
    def from_json(source: str) -> "CameraPreset3D":
        """Load from JSON text, or from a path when ``source`` names a file."""
        try:
            with open(source, encoding="utf-8") as stream:
                data = json.load(stream)
        except (OSError, ValueError):
            data = json.loads(source)
        preset = CameraPreset3D(**data)
        errors = preset.validate()
        if errors:
            raise ValueError(f"invalid 3D camera preset: {errors}")
        return preset


def display_z(z: float, layer: int, layer_gap: float) -> float:
    """Shared exploded-view transform used by every 3D backend."""
    return float(z) + float(layer_gap) * int(layer)


@dataclass
class Shot3D:
    """One reproducible explanatory camera/layer state in a Manim video."""

    caption: str
    camera: CameraPreset3D = field(default_factory=CameraPreset3D)
    move_time: float = 2.0
    hold: float = 1.0
    focus: tuple[int, int, int] | None = None
    narration: str | None = None
    audio: str | None = None


@dataclass
class Storyboard3D:
    """A JSON-round-trippable sequence of :class:`Shot3D` states."""

    title: str = ""
    shots: list[Shot3D] = field(default_factory=list)
    outro: str = ""
    outro_audio: str | None = None

    def shot(self, caption: str, camera: CameraPreset3D | None = None,
             move_time: float = 2.0, hold: float = 1.0,
             focus: tuple[int, int, int] | None = None,
             narration: str | None = None) -> "Storyboard3D":
        self.shots.append(
            Shot3D(caption, camera or CameraPreset3D(), move_time, hold, focus,
                   narration)
        )
        return self

    def validate(self, layers: set[int] | None = None) -> list[str]:
        errors = []
        if not self.shots:
            errors.append("storyboard has no shots")
        for index, shot in enumerate(self.shots):
            for error in shot.camera.validate():
                errors.append(f"shot {index}: {error}")
            if shot.move_time < 0 or shot.hold < 0:
                errors.append(f"shot {index}: negative duration")
            if layers is not None and shot.camera.visible_layers is not None:
                unknown = set(shot.camera.visible_layers) - layers
                if unknown:
                    errors.append(f"shot {index}: unknown layers {sorted(unknown)}")
        return errors

    def to_json(self, path: str | None = None) -> str:
        payload = json.dumps(asdict(self), indent=2, ensure_ascii=False)
        if path:
            with open(path, "w", encoding="utf-8") as stream:
                stream.write(payload)
        return payload

    @staticmethod
    def from_json(source: str) -> "Storyboard3D":
        try:
            with open(source, encoding="utf-8") as stream:
                data = json.load(stream)
        except (OSError, ValueError):
            data = json.loads(source)
        board = Storyboard3D(title=data.get("title", ""),
                             outro=data.get("outro", ""),
                             outro_audio=data.get("outro_audio"))
        for raw in data.get("shots", []):
            camera = CameraPreset3D(**raw.get("camera", {}))
            focus = raw.get("focus")
            board.shots.append(
                Shot3D(
                    caption=raw.get("caption", ""),
                    camera=camera,
                    move_time=float(raw.get("move_time", 2.0)),
                    hold=float(raw.get("hold", 1.0)),
                    focus=tuple(focus) if focus is not None else None,
                    narration=raw.get("narration"),
                    audio=raw.get("audio"),
                )
            )
        return board
