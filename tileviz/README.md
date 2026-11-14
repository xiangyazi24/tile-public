# tileviz — visual-proof rendering & simulation library for tile self-assembly

Purpose: turn **coordinate manifests** (the same finite data the Lean
certificates consume) into diagrams for reasoning, errata documents, and
papers — plus a small aTAM simulator for discovering/sanity-checking
dynamics before formalizing them.

**Trust boundary:** everything here is an UNTRUSTED
discovery/rendering aid. An image or a simulation run never proves a claim;
only the Lean checker over the same manifest does. Renderers must never be
cited as evidence.

The simulator uses the shared `sim.core` physical rules. Install the simulator
from the public source-tree root with `python3 -m pip install ./sim`. For static
rendering, also install `matplotlib`; interactive 3D rendering uses `plotly`.
Video and narration examples additionally require Manim, a working video
encoder, and (for speech synthesis) `edge-tts` with network access. These
rendering dependencies are optional for the simulator core. Run the commands
below from the `tileviz/` directory so that the local package is importable.

Narration defaults to the `edge` engine. The optional `volc` engine requires
both `VOLC_TOKEN` and `VOLC_APPID` in the environment and may incur account
charges. No credential files are read. The `say` engine uses the local macOS
speech command and `ffmpeg`.

## Layout

```
tileviz/tileviz/
  manifest.py     # Manifest / Cell / Bond / PortFace / Outline / Polyline / Layer
                  # dataclasses, JSON round-trip, validation. THE interchange format —
                  # hand-written today, emitted by Lean (#eval → JSON) later.
  style.py        # role → (matplotlib, tikz) style registry; extend per project
  render_mpl.py   # PNG/SVG backend; 3D = z-layers as side-by-side panels
  render_iso.py   # deterministic isometric 3D cubes from the same manifest
  render_plotly3d.py # offline interactive WebGL view + camera-preset export
  render_tikz.py  # standalone TikZ backend for errata/paper inclusion
  atam.py         # seeded aTAM simulator (any τ, 2D/3D), frontier dynamics
  storyboard.py   # JSON proof-node timeline over an untrusted simulation run
  manim_scene.py  # optional video renderer driven by a storyboard
  scene3d.py      # shared camera/layer/shot JSON for browser and Manim
  manim3d.py      # ThreeDScene renderer driven by manifest + 3D storyboard
examples/
  errata_p1.py    # ERRATA P1 west-bypass counterconfiguration (cell level)
  double_window.py# DoubleWindowConfinement three-orbit geometry (block level)
  t18_dynamics.py # LIVE simulation of the 18-tile system (equal/unequal arms)
  t18_video.py    # storyboard for the T18 cooperation moment
  errata_p1_video.py # storyboard for the P1 counterconfiguration
  errata_theorem13_video.py # source-audited explanation of the Theorem 1.3 scope error
  errata_p19_count_video.py # 2D 6m versus 3D 10m^2 window-movie count
  errata_p11_clean_mapping.py # 3D full-L1 versus projected-distance audit
  errata_p11_clean_mapping_video.py # Manim explanation of the typed repair
  three_dimensional.py # isometric and layer-panel views of one 3D assembly
  three_dimensional_video.py # camera motion/layer explosion in Manim 3D
  counter_eow_repair.py # rejected/repaired counter-return coordinate manifests
  counter_eow_repair_video.py # wide/local/wide Manim audit of that repair
out/              # generated images (not committed)
```

## Manifest schema (v0)

```json
{ "title": "...", "blockgrid": 3,
  "layers": [ { "z": 0, "cells": [ {"x":0,"y":0,"role":"seed","label":"σ"} ] } ],
  "bonds":   [ {"a":[x,y,z], "b":[x,y,z]} ],
  "ports":   [ {"x":..,"y":..,"z":..,"dir":"N|S|E|W|U|D","color":"..."} ],
  "outlines":[ {"x0":..,"y0":..,"x1":..,"y1":..,"z":0,"color":..,"ls":..,"label":..} ],
  "polylines":[{"pts":[[x,y]],"z":0,"color":..,"lw":..,"ls":..,"label":..} ],
  "annots":  [ {"x":..,"y":..,"z":0,"text":..} ] }
```

Coordinates are unit cells anchored at the lower-left corner; `ports` are
oriented FACES (owner cell + direction) matching the formalization's D2/D17
face semantics. `blockgrid: m` draws macroblock boundaries every `m` cells.

## Usage

```bash
python3 examples/errata_p1.py          # writes out/errata-p1.png + .tikz + .json
python3 examples/errata_p1_video.py high_quality --tag researcher
python3 examples/t18_dynamics.py 7 9   # arms target lengths 7 vs 9 (unequal ⇒ no keystone)
python3 examples/errata_theorem13_video.py low_quality
python3 examples/errata_p19_count_video.py low_quality
python3 examples/errata_p11_clean_mapping.py # static + manipulable 3D audit
python3 examples/errata_p11_clean_mapping_video.py high_quality --narrate
python3 examples/three_dimensional.py    # static + manipulable offline HTML
python3 examples/three_dimensional_video.py low_quality # Manim 3D tour
python3 examples/three_dimensional_video.py high_quality --narrate # TTS + SRT
python3 examples/counter_eow_repair.py # static + interactive rejected/repaired views
python3 examples/counter_eow_repair_video.py low_quality # two Manim audit videos
# high-quality researcher-facing render, with a separate subtitle file:
python3 examples/errata_theorem13_video.py high_quality --voice en-US-AndrewNeural
```

Static examples write a `.json` manifest next to the image. Video examples
also write a storyboard JSON. These data files organize claims and proof
nodes, but remain untrusted until a Lean checker validates the corresponding
coordinates and semantics; images, simulations, and videos are derived aids.

Three-dimensional manifests have three complementary views. `render_png` uses
one panel per z-layer, which is the least ambiguous audit view.
`render_isometric` draws a deterministic publication snapshot.  The offline,
self-contained `render_interactive3d` HTML lets a reader rotate, zoom, pan,
isolate z-layers, change exploded-layer spacing, toggle bonds/ports/labels,
and click a tile to inspect its exact coordinate and role.

The interactive viewer can download a `CameraPreset3D` JSON recording its
viewing ray, distance, layer gap, and visibility. `render_manifest3d` feeds
that exact preset and the same coordinate manifest into a Manim
`ThreeDScene`; subsequent camera states form a JSON `Storyboard3D`. Thus a
useful interactive view becomes a reproducible video shot without manually
reconstructing geometry or camera angles. `narrate3d` uses the same TTS,
word-boundary timing, auto-hold, sidecar-SRT, and soft-subtitle conventions as
the 2D video pipeline. Plotly and Manim remain optional rendering dependencies;
generated views remain explanatory rather than proof.

Pipeline:

```
coordinate manifest ─┬─> z-layer audit panels
                     ├─> deterministic isometric PNG/SVG
                     ├─> interactive HTML ──> camera preset JSON ─┐
                     └─────────────────────────────────────────────┴─> Manim 3D video
```

## Ecosystem decisions (simulator survey, 2026-08-09)

Format design and implementation notes:

- **Interchange format: TDS/TDP** (`tileviz.tds`) — the Patitz-group
  de-facto standard (ISU TAS → PyTAS → WebTAS/3DWebTAS → 3D-IU generator),
  3D-native. Our loader is `strict` by default: it REJECTS glue-label
  strength conflicts (the format has no glue function; every existing tool
  accepts such conflicts silently — exactly the mismatch that would make a
  Lean theorem and a simulation disagree) and duplicate tile names. Our
  writer is z-faithful (3DWebTAS's own save path drops z and UP/DOWN glues
  — never round-trip through it).
- **Cross-checks:** eyeball vs WebTAS/3DWebTAS (same authors as the paper;
  has a report-nondeterminism toggle — mirrored here as
  `Run.nondeterministic_sites()`); scripted differential tests vs a
  headless-stubbed PyTAS engine if ever needed.
- **Own thin simulator confirmed** — {headless} ∩ {3D aTAM} ∩ {maintained}
  is empty in the field, and structural alignment with the Lean semantics
  is the deliverable. xgrow/rgrow are 2D kinetic (kTAM) — irrelevant here;
  wrap rgrow (MIT) only if kTAM ever matters.
- **Do not vendor** PyTAS/WebTAS code (no LICENSE files shipped); their
  parsers were read as format spec only and reimplemented.
- TODO: a native isometric TikZ emitter for 3D hero figures; the deterministic
  SVG backend already covers vector export, while z-layer small multiples
  remain the preferred proof-audit view.

## License

The code is distributed under the [MIT License](LICENSE). The TDS/TDP format
reader and writer are independent implementations; the format references in
`tileviz/tds.py` credit the Patitz group, PyTAS, and WebTAS/3DWebTAS.
