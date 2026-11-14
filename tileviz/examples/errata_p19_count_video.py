#!/usr/bin/env python3
"""Researcher-facing Manim note for the p. 19 window-movie count defect.

The coordinate manifest enumerates the finite carriers shown by the video.
Neither the manifest validator nor the rendering is a proof; the corresponding
trusted arithmetic lives in Tile/Negative/Counting.lean.

Usage:
    python3 errata_p19_count_video.py low_quality
    python3 errata_p19_count_video.py high_quality --voice en-US-AndrewNeural
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from tileviz.narrate import tts


ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
OUT = os.path.join(ROOT, "tileviz", "out")
STEM = "errata-p19-window-movie-count"
SOURCE_SHA256 = (
    "924f3fab6a207cd5473406a92164c030fc28af0a61bade2a7abc99fa7df6c8a0"
)


def coordinate_manifest(scale: int = 3) -> dict:
    """Enumerate both oriented carriers at one illustrative positive scale."""
    if scale <= 0:
        raise ValueError("scale must be positive")
    owners = ["west-looking-east", "east-looking-west"]
    planar = [
        {"owner": owner, "row": row, "offset": offset}
        for owner in owners
        for row in (-1, 0, 1)
        for offset in range(scale)
    ]
    cross = [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)]
    spatial = [
        {
            "owner": owner,
            "row": row,
            "height": height,
            "offset_y": offset_y,
            "offset_z": offset_z,
        }
        for owner in owners
        for row, height in cross
        for offset_y in range(scale)
        for offset_z in range(scale)
    ]
    return {
        "schema": "tileviz.errata.p19.count.v1",
        "title": "Dimension-correct flat-arm cut carriers",
        "paper_source": "Meunier et al., SODA 2014, Section 3.4, p. 19",
        "local_pdf_sha256": SOURCE_SHA256,
        "trust_boundary": (
            "Finite explanatory coordinates only; the render and validator prove "
            "nothing. Lean checks the carrier theorems independently."
        ),
        "scale": scale,
        "two_dimensional": {
            "transverse_blocks": [-1, 0, 1],
            "slots": planar,
            "expected_cardinality": 6 * scale,
        },
        "three_dimensional": {
            "transverse_cross": [list(pair) for pair in cross],
            "slots": spatial,
            "expected_cardinality": 10 * scale * scale,
        },
    }


def validate_manifest(manifest: dict) -> list[str]:
    """Cheap coordinate sanity checks, deliberately outside the trust base."""
    errors = []
    scale = manifest["scale"]
    planar = manifest["two_dimensional"]["slots"]
    spatial = manifest["three_dimensional"]["slots"]
    planar_keys = {
        (entry["owner"], entry["row"], entry["offset"]) for entry in planar
    }
    spatial_keys = {
        (
            entry["owner"],
            entry["row"],
            entry["height"],
            entry["offset_y"],
            entry["offset_z"],
        )
        for entry in spatial
    }
    if len(planar_keys) != len(planar):
        errors.append("duplicate two-dimensional slot")
    if len(spatial_keys) != len(spatial):
        errors.append("duplicate three-dimensional slot")
    if len(planar) != 6 * scale:
        errors.append("two-dimensional cardinality mismatch")
    if len(spatial) != 10 * scale * scale:
        errors.append("three-dimensional cardinality mismatch")
    cross = {tuple(pair) for pair in manifest["three_dimensional"]["transverse_cross"]}
    if cross != {(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)}:
        errors.append("three-dimensional transverse cross mismatch")
    return errors


def storyboard() -> dict:
    return {
        "schema": "tileviz.logical-storyboard.v1",
        "title": "Why the p. 19 count 6m is planar",
        "classification": "P: false numerical bound in the stated 3D proof",
        "paper": {
            "title": "Intrinsic universality in tile self-assembly requires cooperation",
            "source": "Section 3.4, p. 19; 3D scope stated on p. 12",
            "pdf": "https://dna.hamilton.ie/assets/dw/T1IU.pdf",
            "local_pdf_sha256": SOURCE_SHA256,
        },
        "trust_boundary": (
            "This video explains a coordinate count. It is not evidence and does "
            "not replace the Lean carrier and confinement theorems."
        ),
        "scenes": [
            {
                "id": "printed-count",
                "screen": "Page 19 uses 6m locations inside a proof stated for 3D",
                "narration": (
                    "Page nineteen bounds every flat arm movie by six m glue "
                    "locations. But Section three explicitly presents this as the "
                    "proof for three-dimensional simulators. The count is planar."
                ),
            },
            {
                "id": "planar-carrier",
                "screen": "2D: 2 owners x 3 rows x m cells = 6m",
                "narration": (
                    "In two dimensions, the represented arm and face-adjacent fuzz "
                    "occupy three macroblock rows. A vertical cut meets m cells in "
                    "each row, and either incident cell can own the oriented event. "
                    "Two times three times m is six m."
                ),
            },
            {
                "id": "missing-z-shadows",
                "screen": "3D adds two legal z-neighbour blocks",
                "narration": (
                    "In three dimensions, clean fuzz also permits the two macroblocks "
                    "immediately above and below the arm in z. They are invisible in "
                    "the paper's planar drawing, but they are legal locations for "
                    "positive bonds."
                ),
            },
            {
                "id": "spatial-carrier",
                "screen": "3D: 2 owners x 5 blocks x m squared cells = 10m squared",
                "narration": (
                    "The transverse neighbourhood is therefore a five-block cross. "
                    "A cut plane meets an m by m square inside each block. Including "
                    "both owner orientations gives ten m squared slots, not six m."
                ),
            },
            {
                "id": "repair",
                "screen": "Repair K(d,m) = 2(1 + 2(d - 1)) m^(d - 1)",
                "narration": (
                    "The dimension-correct carrier is K of d and m: two times one "
                    "plus two times d minus one, times m to the d minus one. It "
                    "specializes to six m in two dimensions and ten m squared in "
                    "three. A longer witness arm restores pigeonhole."
                ),
            },
            {
                "id": "batching",
                "screen": "A slot bound is not yet a movie theorem: handle batches",
                "narration": (
                    "One more logical obligation is separate from geometry. If movie "
                    "events can occur simultaneously, their batch boundaries must be "
                    "encoded, unless a confinement theorem proves that every surviving "
                    "batch is a singleton. The completed two-dimensional chain proves "
                    "that fact; the three-dimensional repair must prove it again."
                ),
            },
            {
                "id": "trust-boundary",
                "screen": "The diagram explains; finite coordinate lemmas prove",
                "narration": (
                    "The animation is not the proof. A trusted record must enumerate "
                    "the legal cut faces, exclude remote and diagonal fuzz, prove the "
                    "coordinate map injective, and then check the cardinality in Lean."
                ),
            },
        ],
    }


def audio_length(path: str) -> float:
    result = subprocess.run(
        [
            "ffprobe",
            "-v",
            "error",
            "-show_entries",
            "format=duration",
            "-of",
            "default=noprint_wrappers=1:nokey=1",
            path,
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    return float(result.stdout.strip())


def write_srt(events: list[tuple[float, float, str]], path: str) -> None:
    def timestamp(seconds: float) -> str:
        milliseconds = round(max(0.0, seconds) * 1000)
        hours, milliseconds = divmod(milliseconds, 3_600_000)
        minutes, milliseconds = divmod(milliseconds, 60_000)
        secs, milliseconds = divmod(milliseconds, 1000)
        return f"{hours:02d}:{minutes:02d}:{secs:02d},{milliseconds:03d}"

    lines = []
    for index, (start, end, text) in enumerate(events, start=1):
        lines.extend([str(index), f"{timestamp(start)} --> {timestamp(end)}", text, ""])
    with open(path, "w", encoding="utf-8") as handle:
        handle.write("\n".join(lines))


def build_scene_class(board: dict, audio_paths: list[str], subtitle_events: list):
    from manim import (
        Arrow,
        BLUE_C,
        Create,
        DOWN,
        FadeIn,
        FadeOut,
        GREEN_C,
        LEFT,
        ORIGIN,
        RED_C,
        RIGHT,
        RoundedRectangle,
        Scene,
        Square,
        Text,
        Transform,
        UP,
        VGroup,
        WHITE,
        YELLOW_C,
    )

    background = "#0b1020"
    muted = "#aab7cf"
    card_fill = "#18233d"
    max_width = 12.5

    def fitted(text: str, size: int, color=WHITE, width=max_width) -> Text:
        result = Text(text, font_size=size, color=color)
        if result.width > width:
            result.scale(width / result.width)
        return result

    def grid(rows: int, columns: int, side: float, color) -> VGroup:
        cells = VGroup()
        for row in range(rows):
            for column in range(columns):
                cell = Square(
                    side_length=side,
                    stroke_color="#d7deec",
                    stroke_width=1.0,
                    fill_color=color,
                    fill_opacity=0.82,
                )
                cell.move_to(
                    RIGHT * (column - (columns - 1) / 2) * side
                    + UP * ((rows - 1) / 2 - row) * side
                )
                cells.add(cell)
        return cells

    def planar_carrier(scale: int) -> VGroup:
        rows = VGroup(*[grid(1, scale, 0.34, BLUE_C) for _ in range(3)])
        rows.arrange(DOWN, buff=0.10)
        border = RoundedRectangle(
            width=rows.width + 0.30,
            height=rows.height + 0.30,
            corner_radius=0.08,
            stroke_color=BLUE_C,
            stroke_width=2.2,
        )
        return VGroup(border, rows)

    def cross_carrier(scale: int) -> VGroup:
        block_side = 1.14
        blocks = VGroup()
        for row, height, color in [
            (0, 0, BLUE_C),
            (-1, 0, BLUE_C),
            (1, 0, BLUE_C),
            (0, -1, YELLOW_C),
            (0, 1, YELLOW_C),
        ]:
            block = grid(scale, scale, block_side / scale, color)
            block.move_to(RIGHT * row * (block_side + 0.10) + UP * height * (block_side + 0.10))
            blocks.add(block)
        return blocks

    class P19CountScene(Scene):
        def construct(self):
            self.camera.background_color = background
            title = fitted("The p. 19 count 6m is planar", 38)
            source = fitted("Meunier et al., SODA 2014", 21, muted)
            title.to_edge(UP, buff=0.22)
            source.next_to(title, DOWN, buff=0.08)
            self.add(title, source)
            caption = None

            def narrated(index: int, animations=(), run_time=0.9):
                nonlocal caption
                scene = board["scenes"][index]
                new_caption = fitted(scene["screen"], 24, WHITE, 12.0)
                new_caption.to_edge(DOWN, buff=0.18)
                caption_animation = (
                    FadeIn(new_caption) if caption is None else Transform(caption, new_caption)
                )
                start = float(self.renderer.time)
                self.add_sound(audio_paths[index])
                self.play(caption_animation, *animations, run_time=run_time)
                duration = audio_length(audio_paths[index])
                self.wait(max(0.35, duration - run_time + 0.25))
                end = float(self.renderer.time)
                subtitle_events.append((start, end, scene["narration"]))
                if caption is None:
                    caption = new_caption

            printed_box = RoundedRectangle(
                width=8.1,
                height=2.0,
                corner_radius=0.15,
                stroke_color=RED_C,
                stroke_width=2.8,
                fill_color=card_fill,
                fill_opacity=0.96,
            )
            printed_text = VGroup(
                fitted("printed carrier: 6m locations", 37, RED_C, 7.4),
                fitted("used in the stated 3D proof of Theorem 1.2", 23, WHITE, 7.4),
            ).arrange(DOWN, buff=0.25)
            printed_text.move_to(printed_box)
            printed = VGroup(printed_box, printed_text).shift(UP * 0.15)
            narrated(0, (Create(printed_box), FadeIn(printed_text)), 1.1)

            self.play(FadeOut(printed), run_time=0.45)
            planar = planar_carrier(3).shift(LEFT * 1.3 + UP * 0.15)
            owners = VGroup(
                fitted("west owner  →", 25, GREEN_C),
                fitted("CUT", 27, WHITE),
                fitted("←  east owner", 25, GREEN_C),
            ).arrange(RIGHT, buff=0.22)
            owners.next_to(planar, RIGHT, buff=0.65)
            formula_2d = fitted("2 × 3 × m = 6m", 37, BLUE_C)
            formula_2d.next_to(planar, DOWN, buff=0.42)
            narrated(1, (FadeIn(planar), FadeIn(owners), FadeIn(formula_2d)), 1.1)

            self.play(FadeOut(planar), FadeOut(owners), FadeOut(formula_2d), run_time=0.5)
            cross = cross_carrier(3).shift(LEFT * 1.15 + UP * 0.05)
            z_note = VGroup(
                fitted("z = +1 shadow", 23, YELLOW_C),
                fitted("z = -1 shadow", 23, YELLOW_C),
            )
            z_note[0].move_to(RIGHT * 3.3 + UP * 1.2)
            z_note[1].move_to(RIGHT * 3.3 + DOWN * 1.2)
            arrow_up = Arrow(z_note[0].get_left(), cross.get_top(), color=YELLOW_C, buff=0.12)
            arrow_down = Arrow(z_note[1].get_left(), cross.get_bottom(), color=YELLOW_C, buff=0.12)
            narrated(
                2,
                (FadeIn(cross), FadeIn(z_note), Create(arrow_up), Create(arrow_down)),
                1.1,
            )

            formula_3d = fitted("2 × 5 × m² = 10m²", 39, GREEN_C)
            formula_3d.move_to(DOWN * 2.0)
            area_note = VGroup(
                fitted("each block contributes", 23, muted),
                fitted("an m × m cut square", 23, muted),
            ).arrange(DOWN, buff=0.12)
            area_note.move_to(RIGHT * 3.35 + UP * 0.05)
            narrated(3, (FadeIn(formula_3d), FadeIn(area_note)), 1.0)

            self.play(
                FadeOut(cross),
                FadeOut(z_note),
                FadeOut(arrow_up),
                FadeOut(arrow_down),
                FadeOut(formula_3d),
                FadeOut(area_note),
                run_time=0.55,
            )
            general = VGroup(
                fitted("K(d,m) = 2(1 + 2(d − 1)) m^(d − 1)", 38, GREEN_C),
                fitted("K(2,m) = 6m", 30, BLUE_C),
                fitted("K(3,m) = 10m²", 30, YELLOW_C),
                fitted("replace the arm length by the corrected finite bound", 23, muted),
            ).arrange(DOWN, buff=0.26).shift(UP * 0.1)
            narrated(4, (FadeIn(general),), 1.0)

            self.play(FadeOut(general), run_time=0.45)
            slots = RoundedRectangle(
                width=4.8,
                height=1.55,
                corner_radius=0.14,
                stroke_color=BLUE_C,
                fill_color=card_fill,
                fill_opacity=0.96,
            ).shift(LEFT * 3.0 + UP * 0.15)
            slots_text = VGroup(
                fitted("finite slots", 30, BLUE_C),
                fitted("geometry", 23, WHITE),
            ).arrange(DOWN, buff=0.15).move_to(slots)
            batches = RoundedRectangle(
                width=4.8,
                height=1.55,
                corner_radius=0.14,
                stroke_color=YELLOW_C,
                fill_color=card_fill,
                fill_opacity=0.96,
            ).shift(RIGHT * 3.0 + UP * 0.15)
            batches_text = VGroup(
                fitted("batch boundaries", 30, YELLOW_C),
                fitted("chronology", 23, WHITE),
            ).arrange(DOWN, buff=0.15).move_to(batches)
            independent = fitted("two independent obligations", 27, RED_C)
            independent.move_to(DOWN * 1.25)
            narrated(
                5,
                (
                    Create(slots),
                    FadeIn(slots_text),
                    Create(batches),
                    FadeIn(batches_text),
                    FadeIn(independent),
                ),
                1.1,
            )

            self.play(
                FadeOut(slots),
                FadeOut(slots_text),
                FadeOut(batches),
                FadeOut(batches_text),
                FadeOut(independent),
                run_time=0.5,
            )
            proof_steps = VGroup(
                fitted("Required Lean checks:", 31, GREEN_C),
                fitted("carrier membership and forbidden fuzz", 27, WHITE),
                fitted("injective coordinate indexing", 27, WHITE),
                fitted("exact cardinality and singleton batches", 27, WHITE),
            ).arrange(DOWN, buff=0.22).shift(UP * 0.15)
            narrated(6, (FadeIn(proof_steps),), 1.0)
            warning = fitted("Visualization explains the count; it proves nothing.", 19, muted)
            warning.to_edge(DOWN, buff=0.65)
            self.play(FadeIn(warning), run_time=0.4)
            self.wait(1.0)

    return P19CountScene


def mux_subtitles(raw_video: str, srt_path: str, output: str) -> None:
    temp_output = output + ".mux.mp4"
    subprocess.run(
        [
            "ffmpeg",
            "-y",
            "-v",
            "error",
            "-i",
            raw_video,
            "-i",
            srt_path,
            "-map",
            "0:v:0",
            "-map",
            "0:a?",
            "-map",
            "1:0",
            "-c:v",
            "copy",
            "-c:a",
            "copy",
            "-c:s",
            "mov_text",
            "-metadata:s:s:0",
            "language=eng",
            temp_output,
        ],
        check=True,
    )
    os.replace(temp_output, output)


def main(quality: str, engine: str, voice: str | None) -> None:
    from manim import tempconfig

    os.makedirs(OUT, exist_ok=True)
    manifest = coordinate_manifest()
    errors = validate_manifest(manifest)
    if errors:
        raise ValueError(f"coordinate manifest invalid: {errors}")
    manifest_path = os.path.join(OUT, STEM + ".manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as handle:
        json.dump(manifest, handle, indent=2, ensure_ascii=False)

    board = storyboard()
    board_path = os.path.join(OUT, STEM + ".storyboard.json")
    with open(board_path, "w", encoding="utf-8") as handle:
        json.dump(board, handle, indent=2, ensure_ascii=False)

    audio_dir = os.path.join(OUT, STEM + "-narration")
    os.makedirs(audio_dir, exist_ok=True)
    audio_paths = []
    for index, scene in enumerate(board["scenes"]):
        path = os.path.join(audio_dir, f"narr-{index}.mp3")
        tts(scene["narration"], path, engine=engine, voice=voice, rate="-5%")
        audio_paths.append(path)

    subtitle_events = []
    scene_class = build_scene_class(board, audio_paths, subtitle_events)
    with tempconfig(
        {
            "quality": quality,
            "output_file": STEM,
            "media_dir": os.path.join(OUT, ".manim-media-p19"),
            "disable_caching": True,
        }
    ):
        scene = scene_class()
        scene.render()
        rendered = scene.renderer.file_writer.movie_file_path

    raw_video = os.path.join(OUT, STEM + ".raw.mp4")
    output = os.path.join(OUT, STEM + ".mp4")
    srt_path = os.path.join(OUT, STEM + ".srt")
    shutil.copy(rendered, raw_video)
    write_srt(subtitle_events, srt_path)
    mux_subtitles(raw_video, srt_path, output)
    os.remove(raw_video)
    print("manifest validation: NONE")
    print(manifest_path)
    print(board_path)
    print(srt_path)
    print(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("quality", nargs="?", default="low_quality")
    parser.add_argument("--engine", default="edge")
    parser.add_argument("--voice", default="en-US-AndrewNeural")
    args = parser.parse_args()
    main(args.quality, args.engine, args.voice)
