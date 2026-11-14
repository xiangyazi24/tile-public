"""Offline interactive 3D renderer for coordinate manifests.

The output is one self-contained HTML document: Plotly.js, the coordinate
geometry, the controls, and the current camera-preset exporter all travel in
the file.  A viewer can rotate, zoom, pan, isolate layers, explode the z stack,
toggle bonds/ports/labels, and click a tile to inspect its exact manifest
coordinate.

The HTML is an untrusted explanatory view.  It reads the same finite manifest
as the static and Manim backends, but no interaction or rendered pixel is used
as proof.
"""
from __future__ import annotations

from collections import defaultdict
import html
import json
import os

from . import style
from .scene3d import CameraPreset3D, display_z


_CUBE_VERTICES = (
    (0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0),
    (0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1),
)

_CUBE_TRIANGLES = (
    (0, 2, 1), (0, 3, 2),       # down
    (4, 5, 6), (4, 6, 7),       # up
    (0, 1, 5), (0, 5, 4),       # south
    (3, 7, 6), (3, 6, 2),       # north
    (0, 4, 7), (0, 7, 3),       # west
    (1, 2, 6), (1, 6, 5),       # east
)

_CUBE_EDGES = (
    (0, 1), (1, 2), (2, 3), (3, 0),
    (4, 5), (5, 6), (6, 7), (7, 4),
    (0, 4), (1, 5), (2, 6), (3, 7),
)


def _trace_meta(kind, layers, base_z, role=None, **extra):
    result = {
        "tileviz_kind": kind,
        "layers": sorted(set(int(z) for z in layers if z is not None)),
        "base_z": base_z,
        "point_layers": layers,
    }
    if role is not None:
        result["role"] = role
    result.update(extra)
    return result


def _cube_group(cells, layer_gap):
    xs, ys, zs, layers, hover = [], [], [], [], []
    ii, jj, kk = [], [], []
    for cell in cells:
        offset = len(xs)
        detail = json.dumps(
            {
                "kind": "tile",
                "coordinate": [cell.x, cell.y, cell.z],
                "role": cell.role,
                "label": cell.label,
            },
            ensure_ascii=False,
        )
        for dx, dy, dz in _CUBE_VERTICES:
            xs.append(cell.x + dx)
            ys.append(cell.y + dy)
            zs.append(display_z(cell.z + dz, cell.z, layer_gap))
            layers.append(cell.z)
            hover.append(detail)
        for a, b, c in _CUBE_TRIANGLES:
            ii.append(offset + a)
            jj.append(offset + b)
            kk.append(offset + c)
    return xs, ys, zs, layers, hover, ii, jj, kk


def _cube_edges(cells, layer_gap):
    xs, ys, zs, layers = [], [], [], []
    for cell in cells:
        vertices = [
            (cell.x + dx, cell.y + dy,
             display_z(cell.z + dz, cell.z, layer_gap))
            for dx, dy, dz in _CUBE_VERTICES
        ]
        for first, second in _CUBE_EDGES:
            for index in (first, second):
                x, y, z = vertices[index]
                xs.append(x)
                ys.append(y)
                zs.append(z)
                layers.append(cell.z)
            xs.append(None)
            ys.append(None)
            zs.append(None)
            layers.append(None)
    return xs, ys, zs, layers


def _port_vertices(port, layer_gap):
    x, y, z = port.x, port.y, port.z
    if port.dir == "E":
        raw = [(x + 1, y, z), (x + 1, y + 1, z),
               (x + 1, y + 1, z + 1), (x + 1, y, z + 1)]
    elif port.dir == "W":
        raw = [(x, y, z), (x, y, z + 1),
               (x, y + 1, z + 1), (x, y + 1, z)]
    elif port.dir == "N":
        raw = [(x, y + 1, z), (x, y + 1, z + 1),
               (x + 1, y + 1, z + 1), (x + 1, y + 1, z)]
    elif port.dir == "S":
        raw = [(x, y, z), (x + 1, y, z),
               (x + 1, y, z + 1), (x, y, z + 1)]
    elif port.dir == "U":
        raw = [(x, y, z + 1), (x + 1, y, z + 1),
               (x + 1, y + 1, z + 1), (x, y + 1, z + 1)]
    elif port.dir == "D":
        raw = [(x, y, z), (x, y + 1, z),
               (x + 1, y + 1, z), (x + 1, y, z)]
    else:
        raise ValueError(f"unknown face direction {port.dir!r}")
    return [(px, py, display_z(pz, z, layer_gap)) for px, py, pz in raw]


def _figure(manifest, preset):
    try:
        import plotly.graph_objects as go
    except ImportError as error:
        raise RuntimeError(
            "interactive 3D rendering requires plotly (pip install plotly)"
        ) from error

    figure = go.Figure()
    grouped_cells = defaultdict(list)
    for cell in manifest.cells:
        grouped_cells[(cell.z, cell.role)].append(cell)

    seen_roles = set()
    for (layer, role), cells in sorted(grouped_cells.items()):
        face, edge, alpha, _ = style.get(role)
        xs, ys, zs, point_layers, hover, ii, jj, kk = _cube_group(
            cells, preset.layer_gap
        )
        figure.add_trace(
            go.Mesh3d(
                x=xs, y=ys, z=zs, i=ii, j=jj, k=kk,
                color=face, opacity=alpha, flatshading=True,
                name=next((label for key, label in manifest.legend
                           if key == role), role),
                legendgroup=f"role:{role}",
                showlegend=role not in seen_roles,
                hovertemplate="%{customdata}<extra></extra>",
                customdata=hover,
                meta=_trace_meta("cells", point_layers, zs, role=role),
            )
        )
        seen_roles.add(role)
        ex, ey, ez, edge_layers = _cube_edges(cells, preset.layer_gap)
        figure.add_trace(
            go.Scatter3d(
                x=ex, y=ey, z=ez, mode="lines", line={"color": edge, "width": 3},
                name=f"{role} edges", legendgroup=f"role:{role}",
                showlegend=False, hoverinfo="skip",
                meta=_trace_meta("cell_edges", edge_layers, ez, role=role),
            )
        )

        labels = [cell for cell in cells if cell.label]
        if labels:
            lx = [cell.x + 0.5 for cell in labels]
            ly = [cell.y + 0.5 for cell in labels]
            lz = [display_z(cell.z + 1.03, cell.z, preset.layer_gap)
                  for cell in labels]
            llayers = [cell.z for cell in labels]
            figure.add_trace(
                go.Scatter3d(
                    x=lx, y=ly, z=lz, mode="text",
                    text=[cell.label for cell in labels],
                    textfont={"color": "#111111", "size": 12},
                    showlegend=False, hoverinfo="skip",
                    meta=_trace_meta("labels", llayers, lz, role=role),
                )
            )

    # One invisible center marker per tile gives stable click/hover inspection;
    # Mesh3d click events otherwise report an arbitrary face vertex.
    if manifest.cells:
        cx = [cell.x + 0.5 for cell in manifest.cells]
        cy = [cell.y + 0.5 for cell in manifest.cells]
        cz = [display_z(cell.z + 0.5, cell.z, preset.layer_gap)
              for cell in manifest.cells]
        clayers = [cell.z for cell in manifest.cells]
        details = [
            json.dumps(
                {
                    "kind": "tile",
                    "coordinate": [cell.x, cell.y, cell.z],
                    "role": cell.role,
                    "label": cell.label,
                },
                ensure_ascii=False,
            )
            for cell in manifest.cells
        ]
        figure.add_trace(
            go.Scatter3d(
                x=cx, y=cy, z=cz, mode="markers",
                marker={"size": 12, "opacity": 0.015, "color": "#ffffff"},
                customdata=details,
                hovertemplate="%{customdata}<extra>tile</extra>",
                showlegend=False,
                meta=_trace_meta("inspectors", clayers, cz),
            )
        )

    grouped_bonds = defaultdict(list)
    for bond in manifest.bonds:
        key = tuple(sorted((int(bond.a[2]), int(bond.b[2]))))
        grouped_bonds[key].append(bond)
    for layer_pair, bonds in sorted(grouped_bonds.items()):
        xs, ys, zs, point_layers = [], [], [], []
        for bond in bonds:
            for point in (bond.a, bond.b):
                xs.append(point[0] + 0.5)
                ys.append(point[1] + 0.5)
                zs.append(display_z(point[2] + 0.5, point[2], preset.layer_gap))
                point_layers.append(int(point[2]))
            xs.append(None); ys.append(None); zs.append(None); point_layers.append(None)
        figure.add_trace(
            go.Scatter3d(
                x=xs, y=ys, z=zs, mode="lines",
                line={"color": "#d62728", "width": 8},
                name="bonds", legendgroup="bonds",
                showlegend=layer_pair == sorted(grouped_bonds)[0],
                hoverinfo="skip",
                meta=_trace_meta("bonds", point_layers, zs),
            )
        )

    grouped_ports = defaultdict(list)
    for port in manifest.ports:
        grouped_ports[(port.z, port.color, port.dir)].append(port)
    first_port = True
    for (layer, color, direction), ports in sorted(grouped_ports.items()):
        xs, ys, zs, point_layers, ii, jj, kk, hover = [], [], [], [], [], [], [], []
        for port in ports:
            offset = len(xs)
            detail = json.dumps(
                {
                    "kind": "port",
                    "owner": [port.x, port.y, port.z],
                    "direction": port.dir,
                    "label": port.label,
                },
                ensure_ascii=False,
            )
            for x, y, z in _port_vertices(port, preset.layer_gap):
                xs.append(x); ys.append(y); zs.append(z)
                point_layers.append(port.z); hover.append(detail)
            ii.extend((offset, offset)); jj.extend((offset + 1, offset + 2))
            kk.extend((offset + 2, offset + 3))
        figure.add_trace(
            go.Mesh3d(
                x=xs, y=ys, z=zs, i=ii, j=jj, k=kk,
                color=color, opacity=0.72, flatshading=True,
                name="oriented ports", legendgroup="ports",
                showlegend=first_port, customdata=hover,
                hovertemplate="%{customdata}<extra>port</extra>",
                meta=_trace_meta("ports", point_layers, zs,
                                 direction=direction),
            )
        )
        first_port = False

    for polyline in manifest.polylines:
        px = [point[0] for point in polyline.pts]
        py = [point[1] for point in polyline.pts]
        pz = [display_z(polyline.z + 1.04, polyline.z, preset.layer_gap)] * len(px)
        layers = [polyline.z] * len(px)
        figure.add_trace(
            go.Scatter3d(
                x=px, y=py, z=pz, mode="lines",
                line={"color": polyline.color, "width": polyline.lw * 2},
                name=polyline.label or "polyline", showlegend=False,
                meta=_trace_meta("overlays", layers, pz),
            )
        )

    for outline in manifest.outlines:
        ox = [outline.x0, outline.x1, outline.x1, outline.x0, outline.x0]
        oy = [outline.y0, outline.y0, outline.y1, outline.y1, outline.y0]
        oz = [display_z(outline.z + 1.03, outline.z, preset.layer_gap)] * 5
        layers = [outline.z] * 5
        figure.add_trace(
            go.Scatter3d(
                x=ox, y=oy, z=oz, mode="lines",
                line={"color": outline.color, "width": 6,
                      "dash": "dash" if outline.ls != "-" else "solid"},
                name=outline.label or "outline", showlegend=False,
                meta=_trace_meta("overlays", layers, oz),
            )
        )

    for annot in manifest.annots:
        az = display_z(annot.z + 1.08, annot.z, preset.layer_gap)
        figure.add_trace(
            go.Scatter3d(
                x=[annot.x], y=[annot.y], z=[az], mode="text",
                text=[annot.text], textfont={"color": annot.color,
                                             "size": annot.fs + 3},
                showlegend=False, hoverinfo="skip",
                meta=_trace_meta("labels", [annot.z], [az]),
            )
        )

    # ``trace.z`` contains the preset's initial exploded positions, whereas
    # the browser slider denotes an *absolute* gap.  Store mathematical base
    # coordinates in metadata so reopening a nonzero-gap preset does not add
    # that gap a second time.
    for trace in figure.data:
        meta = trace.meta
        if not isinstance(meta, dict) or "base_z" not in meta:
            continue
        meta["base_z"] = [
            None if z is None else z - preset.layer_gap * int(layer)
            for z, layer in zip(meta["base_z"], meta["point_layers"])
        ]

    eye = preset.plotly_eye()
    figure.update_layout(
        title={"text": manifest.title, "x": 0.5, "xanchor": "center"},
        margin={"l": 0, "r": 0, "t": 62, "b": 0},
        paper_bgcolor="#f5f7fb",
        scene={
            "aspectmode": "data",
            "camera": {"eye": eye, "up": {"x": 0, "y": 0, "z": 1}},
            "xaxis": {"title": "x", "showbackground": False},
            "yaxis": {"title": "y", "showbackground": False},
            "zaxis": {"title": "z", "showbackground": False},
            "bgcolor": "#ffffff",
        },
        legend={"groupclick": "togglegroup", "x": 0.01, "y": 0.99},
        hoverlabel={"font": {"family": "monospace"}},
        uirevision="tileviz-3d",
    )
    return figure


def _controls(manifest, preset):
    layers = manifest.layers()
    roles = sorted({cell.role for cell in manifest.cells})
    visible = set(preset.visible_layers if preset.visible_layers is not None else layers)
    layer_inputs = "".join(
        f'<label><input type="checkbox" class="tv-layer" value="{z}" '
        f'{"checked" if z in visible else ""}>z={z}</label>'
        for z in layers
    )
    role_inputs = "".join(
        f'<label><input type="checkbox" class="tv-role" value="{html.escape(role)}" '
        f'checked>{html.escape(role)}</label>'
        for role in roles
    )
    return f"""
<aside id="tileviz-controls">
  <h1>tileviz 3D controls</h1>
  <section><strong>Layers</strong><div class="checks">{layer_inputs}</div>
    <button id="tv-all-layers">all</button>
    <button id="tv-plane-layer">z=0 only</button>
  </section>
  <section><strong>Roles</strong><div class="checks">{role_inputs}</div></section>
  <section><strong>Geometry</strong><div class="checks">
    <label><input id="tv-bonds" type="checkbox" {"checked" if preset.show_bonds else ""}>bonds</label>
    <label><input id="tv-ports" type="checkbox" {"checked" if preset.show_ports else ""}>ports</label>
    <label><input id="tv-labels" type="checkbox" {"checked" if preset.show_labels else ""}>labels</label>
  </div></section>
  <section><label for="tv-gap"><strong>Explode z layers:</strong>
    <span id="tv-gap-value">{preset.layer_gap:.2f}</span></label>
    <input id="tv-gap" type="range" min="0" max="2.5" step="0.05"
           value="{preset.layer_gap:.2f}">
    <button id="tv-assembled">assembled</button>
    <button id="tv-exploded">exploded</button>
  </section>
  <section class="actions">
    <button id="tv-reset">reset view</button>
    <button id="tv-save-camera">download Manim camera preset</button>
  </section>
  <section><strong>Selected object</strong>
    <pre id="tv-inspector">Click a tile or port in the 3D view.</pre>
  </section>
  <p class="trust">Explanatory view only. The coordinate manifest, not this
  rendering, is the artifact checked by Lean.</p>
</aside>
"""


def _script(preset):
    initial = json.dumps(
        {
            **preset.plotly_eye(),
            "layer_gap": preset.layer_gap,
            "visible_layers": preset.visible_layers,
            "show_bonds": preset.show_bonds,
            "show_ports": preset.show_ports,
            "show_labels": preset.show_labels,
        }
    ).replace("</", "<\\/")
    return f"""
<script>
(() => {{
  const gd = document.getElementById('tileviz-3d');
  const initial = {initial};
  const q = (s) => document.querySelector(s);
  const qa = (s) => Array.from(document.querySelectorAll(s));
  const gap = q('#tv-gap');
  const inspector = q('#tv-inspector');

  function selectedLayers() {{
    return new Set(qa('.tv-layer:checked').map(e => Number(e.value)));
  }}
  function selectedRoles() {{
    return new Set(qa('.tv-role:checked').map(e => e.value));
  }}
  function allowed(meta, layers, roles) {{
    if (!meta || !meta.tileviz_kind) return true;
    const traceLayers = (meta.layers || []).map(Number);
    if (traceLayers.some(z => !layers.has(z))) return false;
    if (meta.role && !roles.has(meta.role)) return false;
    if (meta.tileviz_kind === 'bonds' && !q('#tv-bonds').checked) return false;
    if (meta.tileviz_kind === 'ports' && !q('#tv-ports').checked) return false;
    if (meta.tileviz_kind === 'labels' && !q('#tv-labels').checked) return false;
    return true;
  }}
  function applyScene() {{
    const amount = Number(gap.value);
    q('#tv-gap-value').textContent = amount.toFixed(2);
    const layers = selectedLayers();
    const roles = selectedRoles();
    const indices = [], zValues = [], visible = [];
    gd.data.forEach((trace, index) => {{
      const meta = trace.meta || {{}};
      if (!meta.base_z) return;
      indices.push(index);
      zValues.push(meta.base_z.map((z, point) =>
        z === null ? null : z + amount * Number(meta.point_layers[point])));
      visible.push(allowed(meta, layers, roles));
    }});
    Plotly.restyle(gd, {{z: zValues, visible: visible}}, indices);
  }}

  qa('input').forEach(input => input.addEventListener('change', applyScene));
  gap.addEventListener('input', applyScene);
  q('#tv-all-layers').onclick = () => {{
    qa('.tv-layer').forEach(e => e.checked = true); applyScene();
  }};
  q('#tv-plane-layer').onclick = () => {{
    qa('.tv-layer').forEach(e => e.checked = Number(e.value) === 0); applyScene();
  }};
  q('#tv-assembled').onclick = () => {{ gap.value = 0; applyScene(); }};
  q('#tv-exploded').onclick = () => {{ gap.value = 0.85; applyScene(); }};
  q('#tv-reset').onclick = () => {{
    gap.value = initial.layer_gap;
    qa('.tv-layer').forEach(e => e.checked = initial.visible_layers === null ||
      initial.visible_layers.includes(Number(e.value)));
    q('#tv-bonds').checked = initial.show_bonds;
    q('#tv-ports').checked = initial.show_ports;
    q('#tv-labels').checked = initial.show_labels;
    qa('.tv-role').forEach(e => e.checked = true);
    Plotly.relayout(gd, {{'scene.camera.eye': {{x: initial.x, y: initial.y,
      z: initial.z}}, 'scene.camera.up': {{x: 0, y: 0, z: 1}}}});
    applyScene();
  }};
  gd.on('plotly_click', event => {{
    const raw = event.points[0] && event.points[0].customdata;
    if (!raw) return;
    try {{ inspector.textContent = JSON.stringify(JSON.parse(raw), null, 2); }}
    catch (_) {{ inspector.textContent = String(raw); }}
  }});
  q('#tv-save-camera').onclick = () => {{
    const eye = gd.layout.scene.camera.eye;
    const radius = Math.hypot(eye.x, eye.y, eye.z);
    const preset = {{
      azimuth_deg: Math.atan2(eye.y, eye.x) * 180 / Math.PI,
      elevation_deg: Math.asin(eye.z / radius) * 180 / Math.PI,
      distance: radius,
      layer_gap: Number(gap.value),
      visible_layers: Array.from(selectedLayers()).sort((a,b) => a-b),
      show_bonds: q('#tv-bonds').checked,
      show_ports: q('#tv-ports').checked,
      show_labels: q('#tv-labels').checked
    }};
    const blob = new Blob([JSON.stringify(preset, null, 2)],
                          {{type: 'application/json'}});
    const link = document.createElement('a');
    link.href = URL.createObjectURL(blob);
    link.download = 'tileviz-camera.json';
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  }};
  applyScene();
}})();
</script>
"""


_CSS = """
html, body { margin: 0; height: 100%; font-family: Inter, system-ui, sans-serif;
  background: #eef1f6; color: #172033; }
body { display: grid; grid-template-columns: 300px 1fr; overflow: hidden; }
#tileviz-controls { box-sizing: border-box; height: 100vh; overflow-y: auto;
  padding: 18px; background: #fff; border-right: 1px solid #ccd3df;
  box-shadow: 2px 0 12px rgba(35, 48, 76, .08); z-index: 3; }
#tileviz-controls h1 { font-size: 18px; margin: 0 0 14px; }
#tileviz-controls section { margin: 13px 0; padding-bottom: 10px;
  border-bottom: 1px solid #e5e8ef; }
.checks { display: flex; flex-wrap: wrap; gap: 5px 11px; margin-top: 6px; }
.checks label { font-size: 13px; white-space: nowrap; }
button { margin: 7px 4px 0 0; border: 1px solid #aeb8c8; background: #f6f8fb;
  color: #1d2b44; border-radius: 5px; padding: 6px 8px; cursor: pointer; }
button:hover { background: #e8eef8; }
#tv-save-camera { background: #355fa3; color: white; border-color: #355fa3; }
#tv-gap { width: 100%; }
#tv-inspector { min-height: 74px; white-space: pre-wrap; font-size: 11px;
  background: #f3f5f8; padding: 8px; border-radius: 5px; overflow-wrap: anywhere; }
.trust { font-size: 11px; color: #5c6678; line-height: 1.35; }
#tileviz-plot { min-width: 0; height: 100vh; }
#tileviz-3d { width: 100%; height: 100%; }
@media (max-width: 760px) {
  body { grid-template-columns: 1fr; grid-template-rows: 42vh 58vh; overflow: auto; }
  #tileviz-controls { height: 42vh; border-right: 0; border-bottom: 1px solid #ccd3df; }
  #tileviz-plot { height: 58vh; }
}
"""


def render(manifest, out_path, preset=None):
    """Write a self-contained manipulable HTML view and return ``out_path``."""
    errors = manifest.validate()
    if errors:
        raise ValueError(f"manifest invalid: {errors}")
    preset = preset or CameraPreset3D()
    errors = preset.validate()
    if errors:
        raise ValueError(f"camera preset invalid: {errors}")
    figure = _figure(manifest, preset)
    plot = figure.to_html(
        full_html=False,
        include_plotlyjs=True,
        div_id="tileviz-3d",
        config={
            "displaylogo": False,
            "responsive": True,
            "scrollZoom": True,
            "modeBarButtonsToRemove": ["toImage"],
        },
    )
    document = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(manifest.title or "tileviz 3D")}</title>
<style>{_CSS}</style></head><body>
{_controls(manifest, preset)}
<main id="tileviz-plot">{plot}</main>
{_script(preset)}
</body></html>
"""
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as stream:
        stream.write(document)
    return out_path
