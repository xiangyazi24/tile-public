"""tileviz — untrusted rendering & simulation aids for tile self-assembly
formalization. The coordinate manifest is the artifact of record; images and
simulation runs do not establish mathematical claims."""
from .manifest import Manifest, Cell, Bond, PortFace, Outline, Polyline, Annot
from . import style, atam, tds
from .render_mpl import render as render_png
from .render_tikz import render as render_tikz
from .render_iso import render as render_isometric
from .render_plotly3d import render as render_interactive3d
from .scene3d import CameraPreset3D, Shot3D, Storyboard3D
from .manim3d import render_manifest3d

__all__ = ["Manifest", "Cell", "Bond", "PortFace", "Outline", "Polyline",
           "Annot", "style", "atam", "tds", "render_png", "render_tikz",
           "render_isometric", "render_interactive3d", "CameraPreset3D",
           "Shot3D", "Storyboard3D", "render_manifest3d"]
