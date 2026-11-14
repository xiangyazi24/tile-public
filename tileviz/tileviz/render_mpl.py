"""Matplotlib backend: PNG/SVG. 3D manifests render as one panel per z-layer
(side-by-side small multiples — the paper's own convention for z=1 content,
cf. T1IU Figure 9)."""
import textwrap
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Patch
from . import style
from .manifest import DIRS


def _panel(ax, m, z):
    (x0, x1), (y0, y1) = m.extent()
    for c in m.cells:
        if c.z != z:
            continue
        fc, ec, al, _ = style.get(c.role)
        ax.add_patch(Rectangle((c.x, c.y), 1, 1, facecolor=fc, edgecolor=ec,
                               alpha=al, lw=.8))
        if c.label:
            ax.text(c.x + .5, c.y + .5, c.label, ha="center", va="center",
                    fontsize=7)
    for b in m.bonds:
        (ax1, ay1, az1), (bx1, by1, bz1) = tuple(b.a), tuple(b.b)
        if az1 == bz1 == z:
            ax.plot([ax1 + .5, bx1 + .5], [ay1 + .5, by1 + .5],
                    color="#d62728", lw=3.0, solid_capstyle="round", zorder=5)
        elif az1 == z or bz1 == z:  # cross-layer bond: marker
            x, y = (ax1, ay1) if az1 == z else (bx1, by1)
            ax.plot([x + .5], [y + .5], marker="o", ms=9, mfc="none",
                    mec="#d62728", mew=2, zorder=5)
    for p in m.ports:
        if p.z != z:
            continue
        dx, dy = DIRS[p.dir]
        if p.dir in ("U", "D"):
            ax.plot([p.x + .5], [p.y + .5], marker="^" if p.dir == "U" else "v",
                    ms=8, color=p.color, zorder=6)
            continue
        # face segment on the (dir)-side edge of the owner cell
        if dx:  # E/W: vertical segment
            fx = p.x + (1 if dx > 0 else 0)
            ax.plot([fx, fx], [p.y, p.y + 1], color=p.color, lw=4, zorder=6)
        else:   # N/S: horizontal segment
            fy = p.y + (1 if dy > 0 else 0)
            ax.plot([p.x, p.x + 1], [fy, fy], color=p.color, lw=4, zorder=6)
        if p.label:
            ax.text(p.x + .5 + dx * .7, p.y + .5 + dy * .7, p.label,
                    fontsize=8, color=p.color, ha="center", weight="bold")
    for o in m.outlines:
        if o.z != z:
            continue
        ax.add_patch(Rectangle((o.x0, o.y0), o.x1 - o.x0, o.y1 - o.y0,
                               fill=False, edgecolor=o.color, lw=2.2,
                               linestyle=o.ls, zorder=6))
        if o.label:
            ax.text(o.x0, o.y1 + .15, o.label, fontsize=9, color=o.color,
                    weight="bold")
    for L in m.polylines:
        if L.z != z:
            continue
        xs = [q[0] for q in L.pts]
        ys = [q[1] for q in L.pts]
        ax.plot(xs, ys, color=L.color, lw=L.lw, linestyle=L.ls, zorder=7,
                solid_capstyle="round")
        if L.label:
            ax.text(xs[-1], ys[-1], " " + L.label, fontsize=9, color=L.color,
                    weight="bold", va="center")
    for a in m.annots:
        if a.z != z:
            continue
        ax.text(a.x, a.y, a.text, fontsize=a.fs, color=a.color, ha=a.ha,
                va="center")
    bg = m.blockgrid
    for x in range(int(x0), int(x1) + 1):
        ax.axvline(x, color="#888888" if bg and x % bg == 0 else "#dddddd",
                   lw=1.0 if bg and x % bg == 0 else .3, zorder=.5)
    for y in range(int(y0), int(y1) + 1):
        ax.axhline(y, color="#888888" if bg and y % bg == 0 else "#dddddd",
                   lw=1.0 if bg and y % bg == 0 else .3, zorder=.5)
    ax.set_xlim(x0, x1)
    ax.set_ylim(y0, y1)
    ax.set_aspect("equal")
    ax.tick_params(labelsize=7)
    if z != 0 or len(m.layers()) > 1:
        ax.set_xlabel(f"z = {z}", fontsize=9)


def render(m, out_png, figw=None):
    zs = m.layers()
    (x0, x1), (y0, y1) = m.extent()
    W, H = (x1 - x0), (y1 - y0)
    figw = figw or min(16, max(7, W * .45 * len(zs)))
    fig, axes = plt.subplots(1, len(zs),
                             figsize=(figw, figw / len(zs) * H / W + 1.4))
    if len(zs) == 1:
        axes = [axes]
    for ax, z in zip(axes, zs):
        _panel(ax, m, z)
    fig.suptitle("\n".join(textwrap.wrap(m.title, 96)), fontsize=10)
    if m.legend:
        hs = [Patch(facecolor=style.get(r)[0], edgecolor=style.get(r)[1],
                    label=lab) for r, lab in m.legend]
        axes[0].legend(handles=hs, loc="upper left", fontsize=7,
                       framealpha=.92)
    fig.tight_layout(rect=(0, 0, 1, .93 if len(m.title) > 90 else .95))
    fig.savefig(out_png, dpi=160)
    plt.close(fig)
    return out_png
