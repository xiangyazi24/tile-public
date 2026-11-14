"""Manim bridge — 3Blue1Brown-style animation of an aTAM run driven by a
Storyboard. Untrusted, like every renderer here.

Conventions (documented in the /tileviz skill; keep stable):
  * one Square per attachment, colored by the tile's role (style.py);
  * captions in a bottom band — WRAPPED and AUTO-FITTED to the frame; a
    caption that needs scaling below FIT_WARN is reported as an overflow
    warning and should be REWRITTEN shorter, not shrunk further;
  * segment order: caption (+narration) → attachments → highlight → pause;
    the pause is the proof-node hold, auto-extended so narration finishes
    at least PAD before growth resumes;
  * highlights: cells/rect get a SurroundingRectangle flash then dim;
    `path` is traced as a growing red polyline through cell centers;
  * seed/pre-placed cells appear instantly before narration starts.

Programmatic rendering:
    from tileviz.manim_scene import render_run
    warnings = render_run(run, board, "out/video", quality="low_quality")
    # warnings: list of overflow/timing notes — treat non-empty as review items
"""
from __future__ import annotations

FIT_WARN = 0.72     # captions scaled below this fraction are flagged
WRAP = 52           # chars per caption line
PAD = 0.4           # seconds of silence required after narration


def _color(role):
    from . import style
    return style.get(role)[0]


def _audio_len(path):
    import subprocess
    out = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration",
         "-of", "csv=p=0", path], capture_output=True, text=True)
    try:
        return float(out.stdout.strip())
    except ValueError:
        return 0.0


def build_scene_class(run, board, warnings, sub_events=None):
    from manim import (Scene, Square, VGroup, VMobject, Text, FadeIn, FadeOut,
                       Create, SurroundingRectangle, config, RIGHT, UP, DOWN,
                       ORIGIN)
    import textwrap

    hist = run.history
    seed_cells = list(run.system.seed.items())
    all_pos = [p for p, _ in seed_cells] + [p for p, _ in hist]
    xs = [p[0] for p in all_pos]
    ys = [p[1] for p in all_pos]
    x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
    span = max(x1 - x0 + 1, y1 - y0 + 1)
    s = min(6.0 / span, 0.55)
    cx, cy = (x0 + x1 + 1) / 2, (y0 + y1 + 1) / 2
    tiles_by_name = {t.name: t for t in run.system.tiles}
    for _, t in seed_cells:
        tiles_by_name.setdefault(t.name, t)
    max_w = config.frame_width - 1.0

    GRID_DY = 0.35   # lift the grid clear of the caption/subtitle bands

    def to_scene(x, y):
        return ORIGIN + RIGHT * (x - cx) * s + UP * ((y - cy) * s + GRID_DY)

    def sq(pos, role):
        q = Square(side_length=s, fill_opacity=0.92, stroke_width=1.2)
        q.set_fill(_color(role)).set_stroke("#222222")
        q.move_to(to_scene(pos[0] + .5, pos[1] + .5))
        return q

    def _wrap(raw):
        if any("\u4e00" <= c <= "\u9fff" for c in raw):
            n = WRAP // 2   # full-width chars are ~2x wide
            return "\n".join(raw[i:i + n] for i in range(0, len(raw), n))
        return "\n".join(textwrap.wrap(raw, WRAP))

    def fitted_text(raw, font_size, tag):
        txt = _wrap(raw)
        m = Text(txt, font_size=font_size, line_spacing=0.8)
        if m.width > max_w:
            f = max_w / m.width
            m.scale(f)
            if f < FIT_WARN:
                warnings.append(
                    f"OVERFLOW {tag}: scaled to {f:.2f} — rewrite shorter: "
                    f"{raw[:60]!r}…")
        return m

    class RunScene(Scene):
        def _now(self):
            return float(getattr(self.renderer, "time", 0.0))

        def _sub_show(self, txt):
            from manim import Text as _T, DOWN as _D
            if getattr(self, "_sub_mobj", None) is not None:
                self.remove(self._sub_mobj)
                self._sub_mobj = None
            if txt:
                m = _T(txt, font_size=17)
                if m.width > max_w:
                    m.scale(max_w / m.width)
                m.to_edge(_D, buff=0.12)
                self.add(m)
                self._sub_mobj = m

        def _sub_tick(self):
            now = self._now()
            fired = False
            while getattr(self, "_subq", None) and self._subq[0][0] <= now:
                a, b, txt = self._subq.pop(0)
                self._sub_show(txt)
                self._sub_until = b
                fired = True
            if not fired and self._sub_until is not None \
                    and now >= self._sub_until:
                self._sub_show(None)
                self._sub_until = None

        def _wait_subs(self, dur):
            end = self._now() + dur
            guard = 0
            while self._now() < end - 1e-3 and guard < 400:
                guard += 1
                self._sub_tick()
                now = self._now()
                nxt = end
                if self._sub_until is not None:
                    nxt = min(nxt, self._sub_until)
                if getattr(self, "_subq", None):
                    nxt = min(nxt, self._subq[0][0])
                self.wait(max(0.05, min(nxt, end) - now))
            self._sub_tick()

        def construct(self):
            self._subq = []
            self._sub_until = None
            if board.title:
                t = fitted_text(board.title, 30, "title")
                t.to_edge(UP)
                self.play(FadeIn(t)); self.wait(1.2)
                self.play(t.animate.scale(.6).to_corner(UP + RIGHT))
            self.add(VGroup(*[sq(p, tt.role) for p, tt in seed_cells]))
            caption = None
            i = 0
            for seg in board.segments:
                if seg.caption:
                    new = fitted_text(seg.caption, 24, f"caption@{seg.until}")
                    new.to_edge(DOWN, buff=0.95)
                    if sub_events is not None:
                        sub_events.append(
                            [self._now(), seg.narration or seg.caption,
                             _audio_len(seg.audio) if seg.audio else None,
                             seg.audio])
                    if seg.audio:
                        self.add_sound(seg.audio)
                        t0 = self._now()
                        self._subq += [(t0 + a, t0 + b, txt) for a, b, txt
                                       in _cues_for(seg.narration or
                                                    seg.caption, seg.audio)]
                        self._subq.sort(key=lambda e: e[0])
                    if caption is None:
                        self.play(FadeIn(new, run_time=.5))
                    else:
                        self.play(FadeOut(caption, run_time=.4),
                                  FadeIn(new, run_time=.5))
                        self.remove(caption)
                    caption = new
                    self._sub_tick()
                while i < min(seg.until, len(hist)):
                    self._sub_tick()
                    pos, name = hist[i]
                    self.play(FadeIn(sq(pos, tiles_by_name[name].role)),
                              run_time=max(.05, .35 / seg.rate))
                    self._sub_tick()
                    i += 1
                if seg.highlight:
                    h = seg.highlight
                    if h.cells or h.rect:
                        group = VGroup(*[sq(tuple(c), "highlight")
                                         for c in h.cells])
                        if h.rect:
                            rx0, ry0, rx1, ry1 = h.rect
                            r = Square(1).stretch_to_fit_width(
                                (rx1 - rx0) * s).stretch_to_fit_height(
                                (ry1 - ry0) * s)
                            r.move_to(to_scene((rx0 + rx1) / 2,
                                               (ry0 + ry1) / 2))
                            group.add(r)
                        box = SurroundingRectangle(group, buff=.05)
                        self.play(Create(box, run_time=.6))
                        self._sub_tick()
                        self.add_foreground_mobject(box)
                        box.set_stroke(opacity=.35)
                    if h.path:
                        line = VMobject(stroke_color="#d62728",
                                        stroke_width=7)
                        line.set_points_as_corners(
                            [to_scene(px + .5, py + .5) for px, py in h.path])
                        self.play(Create(line, run_time=1.6))
                        self._sub_tick()
                if seg.pause:
                    self._wait_subs(seg.pause)
            if board.outro:
                o = fitted_text(board.outro, 26, "outro")
                o.to_edge(DOWN, buff=0.95)
                if caption is not None:
                    self.play(FadeOut(caption, run_time=.4))
                    self.remove(caption)
                if sub_events is not None:
                    sub_events.append(
                        [self._now(), board.outro,
                         _audio_len(board.outro_audio)
                         if board.outro_audio else None,
                         board.outro_audio])
                if board.outro_audio:
                    self.add_sound(board.outro_audio)
                    t0 = self._now()
                    self._subq += [(t0 + a, t0 + b, txt) for a, b, txt
                                   in _cues_for(board.outro,
                                                board.outro_audio)]
                    self.play(FadeIn(o))
                    self._wait_subs(max(2.0, _audio_len(board.outro_audio)
                                        + PAD - .5))
                else:
                    self.play(FadeIn(o)); self.wait(2)

    return RunScene


def _autofit_pauses(board, hist_len, warnings):
    """Extend each narrated segment's pause so speech ends ≥ PAD before the
    next segment starts. Estimates play time from the same constants the
    scene uses."""
    prev = 0
    for k, seg in enumerate(board.segments):
        steps = max(0, min(seg.until, hist_len) - prev)
        prev = min(seg.until, hist_len)
        est = (.5 if seg.caption else 0) + steps * max(.05, .35 / seg.rate)
        if seg.highlight:
            est += (.6 if (seg.highlight.cells or seg.highlight.rect) else 0)
            est += (1.6 if seg.highlight.path else 0)
        if seg.audio:
            need = _audio_len(seg.audio) + PAD
            if need > est + seg.pause:
                add = need - est - seg.pause
                seg.pause += add
                warnings.append(
                    f"TIMING seg{k}: pause auto-extended by {add:.1f}s "
                    "to fit narration")


PHRASE_CHARS = 46
PHRASE_GAP = 0.55


def _cues_for(text, audio):
    """Relative cues [(start, end, text)] for one narration: word boundaries
    when available (edge), sentence-proportional split otherwise (volc)."""
    import json, os, re
    if audio and os.path.exists(audio + ".words.json"):
        words = json.load(open(audio + ".words.json"))
        if words:
            return _phrases(words)
    if not audio:
        return []
    total = _audio_len(audio)
    parts = [p for p in re.split(r"(?<=[。！？.!?])\s*", text.strip()) if p]
    if not parts:
        return [(0.0, total, text.strip())]
    n = sum(len(p) for p in parts)
    cues, t = [], 0.0
    for p in parts:
        d = total * len(p) / n
        cues.append((t, max(t + 0.6, t + d - 0.05), p))
        t += d
    return cues


def _phrases(words):
    """Group word-boundary events into subtitle-sized cues."""
    cues, cur, start = [], [], None
    for w in words:
        if cur and (sum(len(x["w"]) + 1 for x in cur) + len(w["w"])
                    > PHRASE_CHARS or w["t"] - (cur[-1]["t"] + cur[-1]["d"])
                    > PHRASE_GAP):
            cues.append((start, cur[-1]["t"] + cur[-1]["d"],
                         " ".join(x["w"] for x in cur)))
            cur, start = [], None
        if start is None:
            start = w["t"]
        cur.append(w)
    if cur:
        cues.append((start, cur[-1]["t"] + cur[-1]["d"],
                     " ".join(x["w"] for x in cur)))
    return cues


def _write_srt(events, path, video_end):
    """events: [scene_start, text, audio_len|None, audio_path|None] →
    sidecar .srt. Phrase-level cues from edge-tts word boundaries when the
    sidecar .words.json exists; sentence-level fallback otherwise."""
    def fmt(t):
        t = max(0.0, t)
        h, rem = divmod(t, 3600)
        m, sec = divmod(rem, 60)
        return f"{int(h):02d}:{int(m):02d}:{sec:06.3f}".replace(".", ",")

    cues = []
    for k, ev in enumerate(events):
        t0, text, alen = ev[0], ev[1], ev[2]
        audio = ev[3] if len(ev) > 3 else None
        rel = _cues_for(text, audio)
        if rel:
            for (ws, we, wtext) in rel:
                cues.append((t0 + ws, t0 + we + 0.12, wtext))
            continue
        nxt = events[k + 1][0] if k + 1 < len(events) else video_end
        t1 = min(video_end, (t0 + alen + 0.4) if alen else nxt - 0.2)
        cues.append((t0, max(t1, t0 + 1.0), text.strip()))
    cues.sort(key=lambda cue: cue[0])
    # Word-boundary providers occasionally overlap adjacent words by a few
    # milliseconds.  Subtitle intervals must not overlap: some players stack
    # overlapping mov_text cues and obscure the diagram.
    normalized = []
    for k, (a, b, txt) in enumerate(cues):
        next_start = cues[k + 1][0] if k + 1 < len(cues) else video_end
        normalized.append((a, max(a + 0.05, min(b, next_start - 0.02)), txt))
    lines = []
    for k, (a, b, txt) in enumerate(normalized):
        lines += [str(k + 1), f"{fmt(a)} --> {fmt(min(b, video_end))}",
                  txt, ""]
    with open(path, "w") as stream:
        stream.write("\n".join(lines))
    return path


def _mux_subs(mp4, srt, lang):
    import subprocess, os
    tmp = mp4 + ".tmp.mp4"
    r = subprocess.run(
        ["ffmpeg", "-y", "-v", "error", "-i", mp4, "-i", srt,
         "-map", "0", "-map", "1", "-c", "copy", "-c:s", "mov_text",
         "-metadata:s:s:0", f"language={lang}", tmp],
        capture_output=True, text=True)
    if r.returncode == 0:
        os.replace(tmp, mp4)
        return True
    if os.path.exists(tmp):
        os.remove(tmp)
    return False


def render_run(run, board, out_stem, quality="low_quality", srt=True,
               sub_lang="eng"):
    """Render to <out_stem>.mp4 with a soft mov_text subtitle track (from
    narration timing) plus sidecar <out_stem>.srt. Returns warnings list
    (empty = clean); non-empty OVERFLOW warnings are REVIEW ITEMS."""
    import os, shutil
    from manim import tempconfig
    errs = board.validate(len(run.history))
    if errs:
        raise ValueError(f"storyboard invalid: {errs}")
    warnings = []
    _autofit_pauses(board, len(run.history), warnings)
    out_dir = os.path.dirname(os.path.abspath(out_stem)) or "."
    os.makedirs(out_dir, exist_ok=True)
    sub_events = [] if srt else None
    Scene = build_scene_class(run, board, warnings, sub_events)
    with tempconfig({"quality": quality,
                     "output_file": os.path.basename(out_stem),
                     "media_dir": os.path.join(out_dir, ".manim-media"),
                     "disable_caching": True,
                     "progress_bar": "none",
                     "verbosity": "WARNING"}):
        scene = Scene()
        scene.render()
        src = scene.renderer.file_writer.movie_file_path
        video_end = float(getattr(scene.renderer, "time", 0.0))
    shutil.copy(src, out_stem + ".mp4")
    if srt and sub_events:
        srt_path = _write_srt(sub_events, out_stem + ".srt", video_end)
        if not _mux_subs(out_stem + ".mp4", srt_path, sub_lang):
            warnings.append("SUBS: soft-mux failed; sidecar .srt only")
    return warnings
