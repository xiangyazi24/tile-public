#!/usr/bin/env python3
"""Researcher-facing Manim note for the printed Theorem 1.3 scope error.

The JSON storyboard is the reviewable artifact.  The rendered video explains
the textual contradiction; it is not evidence for any tile-assembly theorem.

Usage:
    python3 errata_theorem13_video.py low_quality
    python3 errata_theorem13_video.py high_quality --voice en-US-AndrewNeural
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
STEM = "errata-theorem13-temperature-scope"
AUTHORS_PDF_SHA256 = (
    "924f3fab6a207cd5473406a92164c030fc28af0a61bade2a7abc99fa7df6c8a0"
)
ARXIV_V2_SHA256 = (
    "965537551e841a5af95774148a744237b8aaf292b8a1d3ed104392b4e9b1d3cc"
)
PUBLISHED_SHA256 = (
    "348d136f06833d6f73bee833d451238c35ff96eceea3240fef85735805dcb771"
)


def storyboard() -> dict:
    """Claims and source anchors reviewed independently of the renderer."""
    return {
        "schema": "tileviz.logical-storyboard.v1",
        "title": "A scope error in Theorem 1.3 (SODA 2014)",
        "paper": {
            "title": "Intrinsic universality in tile self-assembly requires cooperation",
            "authors": [
                "Pierre-Etienne Meunier",
                "Matthew J. Patitz",
                "Scott M. Summers",
                "Guillaume Theyssier",
                "Andrew Winslow",
                "Damien Woods",
            ],
            "published": {
                "doi": "https://doi.org/10.1137/1.9781611973402.56",
                "pages": "SODA proceedings 752--771",
                "sha256": PUBLISHED_SHA256,
            },
            "arxiv": {
                "url": "https://arxiv.org/abs/1304.1679",
                "version": "v2",
                "sha256": ARXIV_V2_SHA256,
            },
            "authors_pdf": {
                "url": "https://dna.hamilton.ie/assets/dw/T1IU.pdf",
                "sha256": AUTHORS_PDF_SHA256,
            },
        },
        "trust_boundary": (
            "This storyboard and its render explain a direct source audit. "
            "They are not proof artifacts and do not replace Lean checking."
        ),
        "classification": (
            "P-intent temperature-scope omission; separate P finite-seed proof gap"
        ),
        "scenes": [
            {
                "id": "statement-error",
                "source": (
                    "SODA p. 754 / article-PDF p. 3, Theorem 1.3; "
                    "authors'/arXiv p. 4"
                ),
                "screen": "Theorem 1.3 says ALL 2D aTAM targets",
                "narration": (
                    "This is a statement-level erratum in the SODA 2014 paper. "
                    "The printed Theorem 1.3 says all two-dimensional a T A M "
                    "systems, without restricting the target temperature."
                ),
            },
            {
                "id": "two-claims",
                "source": (
                    "published Theorems 1.3 and 1.5, SODA p. 754; "
                    "long-edition Theorems 1.3 and 1.6, pp. 4-5"
                ),
                "screen": "The two printed claims cannot both hold",
                "narration": (
                    "Theorem 1.3 asserts a three-dimensional universal tile set "
                    "operating at temperature one. Published Theorem 1.5 exhibits "
                    "T eighteen, "
                    "a two-dimensional temperature-two system that no two- or "
                    "three-dimensional temperature-one system can simulate."
                ),
            },
            {
                "id": "membership",
                "source": "the paper's intrinsic-universality definition",
                "screen": "T18 is 2D, so it lies in the printed target class",
                "narration": (
                    "Now instantiate the class in Theorem 1.3 with T eighteen. "
                    "T eighteen is a two-dimensional a T A M system, so it belongs "
                    "to the printed class. Its temperature is irrelevant to that "
                    "membership, because the restriction is missing."
                ),
            },
            {
                "id": "contradiction",
                "source": (
                    "intrinsic universality plus published Theorem 1.5; "
                    "long-edition Theorem 1.6"
                ),
                "screen": "Theorem 1.3 gives exactly what the witness theorem forbids",
                "narration": (
                    "By the paper's intrinsic-universality definition, Theorem 1.3 "
                    "then supplies a three-dimensional temperature-one simulator "
                    "for T eighteen. The witness theorem forbids exactly that simulator. "
                    "This is a direct contradiction between the printed statements."
                ),
            },
            {
                "id": "repair",
                "source": (
                    "preceding prose; published Conjecture 1 / long Conjecture 1.4; "
                    "Section 4 heading and opening"
                ),
                "screen": "Repair: ALL 2D TEMPERATURE-1 aTAM targets",
                "narration": (
                    "The intended repair is unambiguous: add temperature one to the "
                    "target class. The preceding prose, the following conjecture, the "
                    "Section 4 heading, and its formal opening all state this scope."
                ),
            },
            {
                "id": "seed-scope",
                "source": (
                    "SODA p. 756 defines finite seeds; Section 4 begins on p. 763 "
                    "with |sigma|=1; long-edition pp. 8 and 23"
                ),
                "screen": "Strongest repair must also cover every finite target seed",
                "narration": (
                    "Keep one further issue separate. Section 4 also assumes a "
                    "singleton target seed. The paper's model permits arbitrary finite "
                    "stable seeds. A complete repair therefore needs a separate, "
                    "proved finite-seed lift; the temperature correction alone does "
                    "not supply it."
                ),
            },
            {
                "id": "disposition",
                "source": "ERRATA.md P2 and docs/errata/theorem-1.3-temperature-scope.md",
                "screen": "Repair target: temperature one, with every finite stable seed",
                "narration": (
                    "The source erratum and the mathematical repair are separate. "
                    "We retain the printed claim in the source ledger, certify the "
                    "singleton-seed construction, and then prove the strongest viable "
                    "finite-seed temperature-one theorem."
                ),
            },
        ],
        "repair": "restrict the target class to 2D temperature-one aTAM systems",
        "strongest_repair": (
            "the fixed 3D temperature-one platform covers every finite-seed "
            "2D temperature-one target TAS"
        ),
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

    lines: list[str] = []
    for index, (start, end, text) in enumerate(events, start=1):
        lines.extend(
            [str(index), f"{timestamp(start)} --> {timestamp(end)}", text, ""]
        )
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
        Text,
        Transform,
        UP,
        VGroup,
        WHITE,
        YELLOW_C,
    )

    background = "#0b1020"
    card_fill = "#18233d"
    muted = "#aab7cf"
    max_width = 12.6

    def fitted(text: str, size: int, color=WHITE, width=max_width) -> Text:
        result = Text(text, font_size=size, color=color)
        if result.width > width:
            result.scale(width / result.width)
        return result

    def lines(items: list[str], size=27, color=WHITE, aligned_edge=LEFT) -> VGroup:
        group = VGroup(*[fitted(item, size, color, 5.4) for item in items])
        group.arrange(DOWN, aligned_edge=aligned_edge, buff=0.18)
        return group

    def card(title: str, body: list[str], color, width=5.9, height=3.0) -> VGroup:
        box = RoundedRectangle(
            width=width,
            height=height,
            corner_radius=0.16,
            stroke_color=color,
            stroke_width=2.4,
            fill_color=card_fill,
            fill_opacity=0.96,
        )
        heading = fitted(title, 29, color, width - 0.45)
        content = lines(body, 23, WHITE)
        if content.width > width - 0.55:
            content.scale((width - 0.55) / content.width)
        group = VGroup(box, heading, content)
        heading.move_to(box.get_top() + DOWN * 0.42)
        content.next_to(heading, DOWN, buff=0.28)
        return group

    class ErratumTheorem13Scene(Scene):
        def construct(self):
            self.camera.background_color = background
            title = fitted("A scope error in Theorem 1.3", 38)
            subtitle = fitted("Meunier et al., SODA 2014", 22, muted)
            title.to_edge(UP, buff=0.25)
            subtitle.next_to(title, DOWN, buff=0.08)
            self.add(title, subtitle)

            caption = None

            def narrated(index: int, animations=(), run_time=0.9):
                nonlocal caption
                scene = board["scenes"][index]
                new_caption = fitted(scene["screen"], 25, WHITE, 12.0)
                new_caption.to_edge(DOWN, buff=0.18)
                caption_animation = (
                    FadeIn(new_caption)
                    if caption is None
                    else Transform(caption, new_caption)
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

            printed = fitted("Printed target class", 28, BLUE_C)
            all_2d = fitted("ALL 2D aTAM systems", 42, WHITE)
            scope_box = RoundedRectangle(
                width=7.4,
                height=1.5,
                corner_radius=0.18,
                stroke_color=BLUE_C,
                stroke_width=3,
                fill_color=card_fill,
                fill_opacity=0.96,
            )
            scope = VGroup(scope_box, all_2d)
            all_2d.move_to(scope_box)
            scope.move_to(ORIGIN + UP * 0.3)
            printed.next_to(scope, UP, buff=0.3)
            narrated(0, (FadeIn(printed), Create(scope_box), FadeIn(all_2d)), 1.2)

            self.play(FadeOut(printed), FadeOut(scope), run_time=0.6)
            t13 = card(
                "Printed Theorem 1.3",
                [
                    "3D universal tile set U",
                    "simulator temperature = 1",
                    "targets = ALL 2D aTAM",
                ],
                BLUE_C,
            )
            t16 = card(
                "Published Theorem 1.5",
                [
                    "T18: dimension 2, temperature 2",
                    "NO 2D or 3D temperature-1",
                    "system simulates T18",
                ],
                RED_C,
            )
            t13.shift(LEFT * 3.2 + UP * 0.25)
            t16.shift(RIGHT * 3.2 + UP * 0.25)
            narrated(1, (FadeIn(t13), FadeIn(t16)), 1.1)

            target_class = RoundedRectangle(
                width=5.1,
                height=1.08,
                corner_radius=0.16,
                stroke_color=BLUE_C,
                stroke_width=2.5,
                fill_color="#142c4a",
                fill_opacity=1,
            )
            target_text = fitted("all 2D aTAM systems", 28, WHITE, 4.6)
            target = VGroup(target_class, target_text).move_to(UP * 0.7)
            t18_box = RoundedRectangle(
                width=2.5,
                height=1.18,
                corner_radius=0.16,
                stroke_color=YELLOW_C,
                stroke_width=2.5,
                fill_color="#40351b",
                fill_opacity=1,
            )
            t18_text = lines(["T18", "2D, temperature 2"], 23, YELLOW_C)
            t18_text.move_to(t18_box)
            t18 = VGroup(t18_box, t18_text).move_to(DOWN * 1.0)
            membership = Arrow(
                t18.get_top(), target.get_bottom(), color=YELLOW_C, buff=0.12
            )
            self.play(FadeOut(t13), FadeOut(t16), run_time=0.5)
            narrated(
                2,
                (FadeIn(target), FadeIn(t18), Create(membership)),
                1.1,
            )

            exists = card(
                "Theorem 1.3 + definition",
                ["EXISTS a 3D temperature-1", "simulator for T18"],
                GREEN_C,
                width=5.5,
                height=2.35,
            ).shift(LEFT * 3.05 + UP * 0.25)
            forbids = card(
                "Published Theorem 1.5",
                ["NO 3D temperature-1", "simulator for T18 exists"],
                RED_C,
                width=5.5,
                height=2.35,
            ).shift(RIGHT * 3.05 + UP * 0.25)
            cross_a = Arrow(
                exists.get_right(), forbids.get_left(), color=RED_C, buff=0.12
            )
            cross_b = Arrow(
                forbids.get_left(), exists.get_right(), color=RED_C, buff=0.12
            )
            contradiction = fitted("CONTRADICTION", 38, RED_C)
            contradiction.move_to(DOWN * 1.25)
            self.play(
                FadeOut(target), FadeOut(t18), FadeOut(membership), run_time=0.5
            )
            narrated(
                3,
                (
                    FadeIn(exists),
                    FadeIn(forbids),
                    Create(cross_a),
                    Create(cross_b),
                    FadeIn(contradiction),
                ),
                1.2,
            )

            self.play(
                FadeOut(exists),
                FadeOut(forbids),
                FadeOut(cross_a),
                FadeOut(cross_b),
                FadeOut(contradiction),
                run_time=0.55,
            )
            before = fitted("targets = ALL 2D aTAM systems", 35, RED_C)
            after = fitted(
                "targets = ALL 2D TEMPERATURE-1 aTAM systems", 35, GREEN_C
            )
            before.move_to(UP * 0.65)
            after.move_to(UP * 0.65)
            repair_note = lines(
                [
                    "preceding prose",
                    "following conjecture",
                    "Section 4 heading and formal scope",
                ],
                24,
                muted,
            )
            repair_note.move_to(DOWN * 0.75)
            self.add(before)
            narrated(
                4,
                (
                    FadeOut(before),
                    FadeIn(after),
                    FadeIn(repair_note),
                ),
                1.2,
            )

            self.play(FadeOut(after), FadeOut(repair_note), run_time=0.5)
            repaired = card(
                "Repaired temperature scope",
                ["2D temperature-1 targets", "supported by Section 4"],
                GREEN_C,
                width=5.4,
                height=2.25,
            ).shift(LEFT * 3.0 + UP * 0.25)
            seed_issue = card(
                "Required seed repair",
                ["Section 4 assumes |σ| = 1", "prove the finite-seed lift"],
                YELLOW_C,
                width=5.4,
                height=2.25,
            ).shift(RIGHT * 3.0 + UP * 0.25)
            narrated(5, (FadeIn(repaired), FadeIn(seed_issue)), 1.0)

            self.play(FadeOut(repaired), FadeOut(seed_issue), run_time=0.5)
            verdict = lines(
                [
                    "SOURCE DEFECT RECORDED",
                    "CERTIFY THE SINGLETON-SEED CONSTRUCTION FIRST",
                    "THEN PROVE THE STRONGEST FINITE-SEED REPAIR",
                ],
                29,
                WHITE,
            )
            verdict[0].set_color(RED_C)
            verdict[1].set_color(GREEN_C)
            verdict[2].set_color(YELLOW_C)
            verdict.move_to(UP * 0.15)
            source = fitted(
                "DOI:10.1137/1.9781611973402.56  |  arXiv:1304.1679",
                20,
                muted,
            )
            source.next_to(verdict, DOWN, buff=0.45)
            narrated(6, (FadeIn(verdict), FadeIn(source)), 1.0)

            warning = fitted(
                "Visualization explains the audit; it proves nothing.", 18, muted
            )
            warning.to_edge(DOWN, buff=0.64)
            self.play(FadeIn(warning), run_time=0.4)
            self.wait(1.0)

    return ErratumTheorem13Scene


def main(quality: str, engine: str, voice: str | None) -> None:
    from manim import tempconfig

    os.makedirs(OUT, exist_ok=True)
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

    subtitle_events: list[tuple[float, float, str]] = []
    scene_class = build_scene_class(board, audio_paths, subtitle_events)
    with tempconfig(
        {
            "quality": quality,
            "output_file": STEM,
            "media_dir": os.path.join(OUT, ".manim-media"),
            "disable_caching": True,
        }
    ):
        scene = scene_class()
        scene.render()
        rendered = scene.renderer.file_writer.movie_file_path

    output = os.path.join(OUT, STEM + ".mp4")
    shutil.copy(rendered, output)
    write_srt(subtitle_events, os.path.join(OUT, STEM + ".srt"))
    print(board_path)
    print(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("quality", nargs="?", default="low_quality")
    parser.add_argument("--engine", default="edge")
    parser.add_argument("--voice", default="en-US-AndrewNeural")
    args = parser.parse_args()
    main(args.quality, args.engine, args.voice)
