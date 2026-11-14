"""Storyboards — proof-node annotation timelines over a simulation history.

A Storyboard segments an attachment history (Run.history) into narrated
phases. Each segment carries the caption shown while its steps play, an
optional HIGHLIGHT (cells/regions to emphasize), a playback rate, and the
PAUSE at the segment boundary — the deliberate hold at a key proof node
(专门的恰当停顿) so the viewer digests the invariant before growth resumes.

The storyboard is data (JSON round-trip), not code: the same file drives
the manim video, the static keyframe strip (render_mpl), and — later —
narration scripts. One source, every joint connected:

    Lean/coordinate data → manifest ─┬→ static PNG/TikZ (paper, errata)
    Run.history + Storyboard ────────┴→ manim video / keyframe strip
"""
from __future__ import annotations
from dataclasses import dataclass, field, asdict
import json


@dataclass
class Highlight:
    cells: list = field(default_factory=list)     # [(x,y,z)]
    rect: tuple | None = None                     # (x0,y0,x1,y1) in cell coords
    path: list = field(default_factory=list)      # [(x,y)] cell centers: traced polyline
    color: str = "#ffd54f"
    label: str | None = None


@dataclass
class Segment:
    until: int                 # play history steps [prev_until, until)
    caption: str = ""
    pause: float = 0.0         # seconds to hold AFTER the segment (proof node)
    rate: float = 1.0          # relative attachment speed (higher = faster)
    highlight: Highlight | None = None
    narration: str | None = None   # spoken text (defaults to caption)
    audio: str | None = None       # TTS file; render auto-extends pause to fit


@dataclass
class Storyboard:
    title: str = ""
    segments: list = field(default_factory=list)
    outro: str = ""
    outro_audio: str | None = None

    def seg(self, until, caption="", pause=0.0, rate=1.0, highlight=None,
            narration=None):
        self.segments.append(Segment(until, caption, pause, rate, highlight,
                                     narration))
        return self

    def to_json(self, path=None):
        s = json.dumps(asdict(self), indent=1, ensure_ascii=False)
        if path:
            open(path, "w").write(s)
        return s

    @staticmethod
    def from_json(s):
        import dataclasses
        d = json.loads(s)
        sb = Storyboard(title=d.get("title", ""), outro=d.get("outro", ""),
                        outro_audio=d.get("outro_audio"))
        segf = {f.name for f in dataclasses.fields(Segment)}
        hlf = {f.name for f in dataclasses.fields(Highlight)}
        for e in d.get("segments", []):
            h = e.get("highlight")
            kw = {k: v for k, v in e.items() if k in segf and k != "highlight"}
            kw["highlight"] = Highlight(**{k: v for k, v in h.items()
                                           if k in hlf}) if h else None
            sb.segments.append(Segment(**kw))
        return sb

    def validate(self, history_len):
        errs = []
        prev = 0
        for i, s in enumerate(self.segments):
            if s.until < prev:
                errs.append(f"segment {i}: until {s.until} < previous {prev}")
            prev = s.until
        if prev < history_len:
            errs.append(f"storyboard ends at {prev} but history has "
                        f"{history_len} steps (tail unplayed)")
        return errs
