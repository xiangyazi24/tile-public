"""Narration — TTS for storyboards.

Engines:
  * "edge" (default): edge-tts, Microsoft neural voices; network required.
    Voices include en-US-AndrewNeural,
    en-US-BrianNeural (calm), en-US-AriaNeural (female), en-GB-RyanNeural.
  * "volc": Volcano Engine, with the catalog voice
    zh_female_jitangnv_uranus_bigtts by default. Requires VOLC_TOKEN and
    VOLC_APPID environment variables. Requests use the configured account
    and may incur charges.
  * "say": macOS built-in, offline fallback (voice e.g. "Daniel", "Samantha").

`narrate(board, out_dir)` fills seg.audio / board.outro_audio with mp3/wav
paths (spoken text = seg.narration or seg.caption). The manim bridge then
auto-extends pauses so speech never overlaps the next segment.
"""
from __future__ import annotations
import os
import subprocess

DEFAULT_VOICE = "en-US-AndrewNeural"
VOLC_DEFAULT_VOICE = "zh_female_jitangnv_uranus_bigtts"


def _volc_config():
    values = {name: os.environ.get(name, "").strip()
              for name in ("VOLC_TOKEN", "VOLC_APPID")}
    missing = [name for name, value in values.items() if not value]
    if missing:
        raise RuntimeError("volc TTS requires environment variables: "
                           + ", ".join(missing))
    return values["VOLC_TOKEN"], values["VOLC_APPID"]


def tts(text, path, engine="edge", voice=None, rate="-6%"):
    if engine == "edge":
        import asyncio, json
        import edge_tts
        v = voice or DEFAULT_VOICE

        async def _go():
            words = []
            com = edge_tts.Communicate(text, v, rate=rate,
                                       boundary="WordBoundary")
            with open(path, "wb") as f:
                async for ch in com.stream():
                    if ch["type"] == "audio":
                        f.write(ch["data"])
                    elif ch["type"] == "WordBoundary":
                        words.append({"t": ch["offset"] / 1e7,
                                      "d": ch["duration"] / 1e7,
                                      "w": ch["text"]})
            with open(path + ".words.json", "w") as stream:
                json.dump(words, stream)
        asyncio.run(_go())
    elif engine == "volc":
        token, appid = _volc_config()
        import json, uuid, base64, urllib.request
        body = {"app": {"appid": appid, "token": token,
                        "cluster": "volcano_tts"},
                "user": {"uid": "tileviz"},
                "audio": {"voice_type": voice or VOLC_DEFAULT_VOICE,
                          "encoding": "mp3", "speed_ratio": 1.0},
                "request": {"reqid": str(uuid.uuid4()), "text": text,
                            "operation": "query"}}
        req = urllib.request.Request(
            "https://openspeech.bytedance.com/api/v1/tts",
            data=json.dumps(body).encode(),
            headers={"Authorization": f"Bearer;{token}",
                     "Content-Type": "application/json"})
        r = json.loads(urllib.request.urlopen(req, timeout=60).read())
        if r.get("code") != 3000:
            raise RuntimeError(f"volc TTS failed: {r.get('code')} "
                               f"{r.get('message')}")
        open(path, "wb").write(base64.b64decode(r["data"]))
    elif engine == "say":
        aiff = path.rsplit(".", 1)[0] + ".aiff"
        subprocess.run(["say", "-v", voice or "Daniel", "-o", aiff, text],
                       check=True)
        subprocess.run(["ffmpeg", "-y", "-v", "error", "-i", aiff, path],
                       check=True)
        os.remove(aiff)
    else:
        raise ValueError(f"unknown TTS engine {engine!r}")
    return path


def narrate(board, out_dir, engine="edge", voice=None, rate="-6%",
            stem="narr"):
    os.makedirs(out_dir, exist_ok=True)
    for k, seg in enumerate(board.segments):
        text = seg.narration or seg.caption
        if not text:
            continue
        seg.audio = tts(text, os.path.join(out_dir, f"{stem}-{k}.mp3"),
                        engine, voice, rate)
    if board.outro:
        board.outro_audio = tts(board.outro,
                                os.path.join(out_dir, f"{stem}-outro.mp3"),
                                engine, voice, rate)
    return board


def narrate3d(board, out_dir, engine="edge", voice=None, rate="-6%",
              stem="narr3d"):
    """Fill a ``Storyboard3D`` with audio using the same TTS convention.

    Kept as a separate entry point so the original two-dimensional storyboard
    schema remains explicit.  The Manim 3D bridge consumes these paths and
    derives both timing and soft subtitles from them.
    """
    os.makedirs(out_dir, exist_ok=True)
    for index, shot in enumerate(board.shots):
        text = shot.narration or shot.caption
        if not text:
            continue
        shot.audio = tts(
            text,
            os.path.join(out_dir, f"{stem}-{index}.mp3"),
            engine,
            voice,
            rate,
        )
    if board.outro:
        board.outro_audio = tts(
            board.outro,
            os.path.join(out_dir, f"{stem}-outro.mp3"),
            engine,
            voice,
            rate,
        )
    return board


def voice_samples(text, voices, out_dir, engine="edge"):
    """Generate one sample per voice for comparison."""
    os.makedirs(out_dir, exist_ok=True)
    out = []
    for v in voices:
        p = os.path.join(out_dir, f"sample-{v.replace('-', '_')}.mp3")
        out.append(tts(text, p, engine=engine, voice=v))
    return out
