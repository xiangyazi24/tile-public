"""Deterministic isometric renderer for three-dimensional manifests.

This is an untrusted explanatory backend. It projects the exact integer
coordinates stored in ``Manifest``; it never infers geometry from an image and
it is never consumed by Lean.

The camera looks from the positive x/y/z octant. Occupied neighbours hide
shared faces, and cubes are painted back-to-front by their camera depth. The
result is suitable for small and medium proof diagrams. For dense assemblies,
the z-layer renderer remains the less ambiguous audit view.
"""
from __future__ import annotations

import math
import textwrap

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import colors as mpl_colors
from matplotlib.patches import FancyArrowPatch, Patch, Polygon

from . import style


SQRT3_OVER_2 = math.sqrt(3.0) / 2.0


def project(point):
    """Project one ``(x,y,z)`` point along the ``(1,1,1)`` view direction."""
    x, y, z = point
    return (SQRT3_OVER_2 * (x - y), z - 0.5 * (x + y))


def _shade(color, factor):
    rgb = mpl_colors.to_rgb(color)
    if factor >= 1:
        return tuple(channel + (1 - channel) * (factor - 1) for channel in rgb)
    return tuple(channel * factor for channel in rgb)


def _face_vertices(x, y, z, direction):
    """Vertices of one owner-cell face in cyclic order."""
    if direction == "E":
        return [(x + 1, y, z), (x + 1, y + 1, z),
                (x + 1, y + 1, z + 1), (x + 1, y, z + 1)]
    if direction == "W":
        return [(x, y, z), (x, y, z + 1),
                (x, y + 1, z + 1), (x, y + 1, z)]
    if direction == "N":
        return [(x, y + 1, z), (x, y + 1, z + 1),
                (x + 1, y + 1, z + 1), (x + 1, y + 1, z)]
    if direction == "S":
        return [(x, y, z), (x + 1, y, z),
                (x + 1, y, z + 1), (x, y, z + 1)]
    if direction == "U":
        return [(x, y, z + 1), (x + 1, y, z + 1),
                (x + 1, y + 1, z + 1), (x, y + 1, z + 1)]
    if direction == "D":
        return [(x, y, z), (x, y + 1, z),
                (x + 1, y + 1, z), (x + 1, y, z)]
    raise ValueError(f"unknown face direction {direction!r}")


def _projected_polygon(vertices):
    return [project(vertex) for vertex in vertices]


def _visible_surface_faces(cell, occupied):
    x, y, z = cell.x, cell.y, cell.z
    result = []
    if (x + 1, y, z) not in occupied:
        result.append(("E", 0.84))
    if (x, y + 1, z) not in occupied:
        result.append(("N", 0.67))
    if (x, y, z + 1) not in occupied:
        result.append(("U", 1.13))
    return result


def _draw_axes(ax, bounds):
    min_u, max_u, min_v, max_v = bounds
    span = max(max_u - min_u, max_v - min_v, 1.0)
    length = min(1.35, 0.16 * span)
    origin = (min_u + 0.13 * span, min_v + 0.13 * span)
    vectors = {
        "x": (SQRT3_OVER_2 * length, -0.5 * length),
        "y": (-SQRT3_OVER_2 * length, -0.5 * length),
        "z": (0.0, length),
    }
    colors = {"x": "#cf4b4b", "y": "#4e9b62", "z": "#4f78c4"}
    for name, vector in vectors.items():
        end = (origin[0] + vector[0], origin[1] + vector[1])
        ax.add_patch(
            FancyArrowPatch(
                origin,
                end,
                arrowstyle="-|>",
                mutation_scale=11,
                linewidth=1.6,
                color=colors[name],
                zorder=10000,
            )
        )
        ax.text(
            end[0] + 0.05,
            end[1] + 0.05,
            name,
            color=colors[name],
            fontsize=9,
            weight="bold",
            zorder=10001,
        )


def render(manifest, out_path, figw=10.0, show_axes=True):
    """Render a manifest to an isometric PNG/SVG selected by ``out_path``."""
    occupied = manifest.occupied()
    cells = sorted(
        manifest.cells,
        key=lambda cell: (cell.x + cell.y + cell.z, cell.z, cell.y, cell.x),
    )

    projected_points = []
    for cell in cells:
        for dx in (0, 1):
            for dy in (0, 1):
                for dz in (0, 1):
                    projected_points.append(
                        project((cell.x + dx, cell.y + dy, cell.z + dz))
                    )
    if not projected_points:
        projected_points = [(0.0, 0.0), (1.0, 1.0)]
    us = [point[0] for point in projected_points]
    vs = [point[1] for point in projected_points]
    min_u, max_u = min(us), max(us)
    min_v, max_v = min(vs), max(vs)
    width = max(max_u - min_u, 1.0)
    height = max(max_v - min_v, 1.0)

    fig_height = min(13.0, max(5.5, figw * height / width + 1.5))
    fig, ax = plt.subplots(figsize=(figw, fig_height))
    ax.set_aspect("equal")
    ax.axis("off")

    for depth_index, cell in enumerate(cells):
        face_color, edge_color, alpha, _ = style.get(cell.role)
        base_zorder = 10 + depth_index * 4
        for face_index, (direction, shade) in enumerate(
            _visible_surface_faces(cell, occupied)
        ):
            ax.add_patch(
                Polygon(
                    _projected_polygon(
                        _face_vertices(cell.x, cell.y, cell.z, direction)
                    ),
                    closed=True,
                    facecolor=_shade(face_color, shade),
                    edgecolor=edge_color,
                    linewidth=0.75,
                    alpha=alpha,
                    joinstyle="round",
                    zorder=base_zorder + face_index,
                )
            )
        if cell.label:
            center = project((cell.x + 0.5, cell.y + 0.5, cell.z + 1.02))
            ax.text(
                center[0], center[1], cell.label,
                ha="center", va="center", fontsize=7, weight="bold",
                zorder=base_zorder + 3,
            )

    # Bonds are explanatory overlays. Manifest.validate checks adjacency and
    # endpoint occupancy before an example advertises them.
    for bond in manifest.bonds:
        first = tuple(bond.a)
        second = tuple(bond.b)
        a = project((first[0] + 0.5, first[1] + 0.5, first[2] + 0.5))
        b = project((second[0] + 0.5, second[1] + 0.5, second[2] + 0.5))
        ax.plot(
            [a[0], b[0]], [a[1], b[1]], color="#d62728",
            linewidth=2.7, solid_capstyle="round", zorder=9000,
        )

    visible_directions = {"E", "N", "U"}
    for port in manifest.ports:
        vertices = _projected_polygon(
            _face_vertices(port.x, port.y, port.z, port.dir)
        )
        ax.add_patch(
            Polygon(
                vertices,
                closed=True,
                fill=False,
                edgecolor=port.color,
                linewidth=2.8,
                linestyle="-" if port.dir in visible_directions else "--",
                zorder=9500,
            )
        )
        if port.label:
            center = (
                sum(point[0] for point in vertices) / 4,
                sum(point[1] for point in vertices) / 4,
            )
            ax.text(
                center[0], center[1], port.label,
                color=port.color, fontsize=8, weight="bold",
                ha="center", va="center", zorder=9501,
            )

    for outline in manifest.outlines:
        vertices = [
            (outline.x0, outline.y0, outline.z + 1.03),
            (outline.x1, outline.y0, outline.z + 1.03),
            (outline.x1, outline.y1, outline.z + 1.03),
            (outline.x0, outline.y1, outline.z + 1.03),
        ]
        points = _projected_polygon(vertices)
        ax.add_patch(
            Polygon(
                points,
                closed=True,
                fill=False,
                edgecolor=outline.color,
                linewidth=2.0,
                linestyle=outline.ls,
                zorder=9200,
            )
        )
        if outline.label:
            ax.text(
                points[0][0], points[0][1], outline.label,
                color=outline.color, fontsize=8, weight="bold", zorder=9201,
            )

    for polyline in manifest.polylines:
        points = [
            project((point[0], point[1], polyline.z + 1.04))
            for point in polyline.pts
        ]
        ax.plot(
            [point[0] for point in points],
            [point[1] for point in points],
            color=polyline.color,
            linewidth=polyline.lw,
            linestyle=polyline.ls,
            zorder=9300,
        )
        if polyline.label and points:
            ax.text(
                points[-1][0], points[-1][1], " " + polyline.label,
                color=polyline.color, fontsize=8, weight="bold", zorder=9301,
            )

    for annot in manifest.annots:
        point = project((annot.x, annot.y, annot.z + 1.08))
        ax.text(
            point[0], point[1], annot.text,
            color=annot.color, fontsize=annot.fs, ha=annot.ha,
            va="center", zorder=9400,
        )

    pad = 0.16 * max(width, height) + 0.3
    ax.set_xlim(min_u - pad, max_u + pad)
    ax.set_ylim(min_v - pad, max_v + pad)
    if show_axes:
        _draw_axes(ax, (min_u - pad, max_u + pad, min_v - pad, max_v + pad))

    ax.set_title("\n".join(textwrap.wrap(manifest.title, 94)), fontsize=11, pad=14)
    if manifest.legend:
        handles = [
            Patch(
                facecolor=style.get(role)[0],
                edgecolor=style.get(role)[1],
                label=label,
            )
            for role, label in manifest.legend
        ]
        ax.legend(handles=handles, loc="upper left", fontsize=8, framealpha=0.93)
    fig.tight_layout()
    fig.savefig(out_path, dpi=180, bbox_inches="tight")
    plt.close(fig)
    return out_path
