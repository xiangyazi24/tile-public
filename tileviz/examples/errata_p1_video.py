#!/usr/bin/env python3
"""Narrated explanation of the ERRATA P1 west-bypass coordinates. Usage:
    python3 errata_p1_video.py [quality] [voice]
(default low_quality en-US-AndrewNeural; use high_quality for delivery)

The coordinate manifest and storyboard are the reproducible records.  This
renderer does not prove attachment legality or the separator obstruction;
those claims belong in Lean.
"""
import sys, os
from types import SimpleNamespace
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from tileviz import atam
from tileviz.storyboard import Storyboard, Highlight
from tileviz.manim_scene import render_run
from tileviz.narrate import narrate
from errata_p1 import M, build as build_manifest, west_bypass_chain


def rendering_run():
    """Animation schedule derived from the shared manifest coordinates.

    `render_run` only needs an ordered history and colored seed cells.  This is
    intentionally not presented as an execution of the aTAM simulator.
    """
    seed = {}
    for bx, by, role in ((1, 1, "finger"), (1, -1, "finger"), (1, 0, "keystone")):
        for i in range(M):
            for j in range(M):
                seed[(bx * M + i, by * M + j, 0)] = atam.tile(
                    f"{role}{i}{j}", role=role)
    chain = [(x, y, 0) for x, y in west_bypass_chain(M)]
    names = ["a", "u", "w", "v", "d"]
    tiles = [atam.tile(n, role="fuzztile") for n in names]
    history = [(pos, n) for pos, n in zip(chain, names)]
    return SimpleNamespace(history=history,
                           system=SimpleNamespace(seed=seed, tiles=tiles))


def build_board_zh():
    b = Storyboard(title="勘误 P1 —— 西侧绕行（SODA 2014，第 20 页）")
    b.seg(0, "背景：keystone 超瓦已表示，两根手指就位。",
          narration="勘误P一。在论文图五的论证里，拱顶石超瓦已经被表示，两根手指也已经就位。",
          pause=.5)
    b.seg(0, "印刷版条件（1）只盯穿过 keystone 超瓦的路径。",
          narration="论文印刷版的条件一，只监视穿过拱顶石超瓦本身的路径。它的关键面，是拱顶石块的北面和南面，就是这里。",
          pause=1.0, highlight=Highlight(rect=(M, 0, 2 * M, M)))
    b.seg(5, "温度 1：fuzz 瓦片在西列逐键贴附，全部合法。",
          narration="但在温度一下，瓦片只需要一个键就能贴附。西列的 fuzz 瓦片一块一块长上去，每一步都是合法的干净 fuzz，与已表示的块面相邻。",
          rate=.8, pause=.5)
    b.seg(5, "两根手指已经键连通——只经过西列。",
          narration="现在，上手指和下手指，已经由一条正键链连通。这条链，只经过西列。",
          pause=2.0,
          highlight=Highlight(path=[(M, M), (M - 1, M), (M - 1, M - 1),
                                    (M - 1, 1), (M - 1, 0), (M - 1, -1),
                                    (M, -1)]))
    b.seg(5, "键链避开了 keystone 的所有面：条件（1）从未触发。",
          narration="注意没有发生什么。这条链从未跨过任何拱顶石面。论文字面的条件一，从头到尾没有触发。",
          pause=2.0, highlight=Highlight(rect=(M, 0, 2 * M, M)))
    b.seg(5, "无键分隔曲线已不存在——第 20 页的推理失效，2D 即断。",
          narration="然而第二十页的推理声称，仍然存在一条不跨键的分隔曲线。不可能了。这条链挡住了每一条这样的曲线。而这个反例，只需要二维。",
          pause=2.5)
    b.outro = "修复：关键端口必须覆盖两列——BoxPortCritical（勘误 P1）。"
    return b


def build_board():
    b = Storyboard(title="ERRATA P1 — the west bypass (SODA 2014, p. 20)")
    b.seg(0, "Setting: the keystone supertile is represented; both fingers are in place.",
          narration="Errata P one. In the paper's Figure five argument, the keystone "
                    "supertile is represented, and both fingers are already in place.",
          pause=.5)
    b.seg(0, "Printed condition (1) only watches paths through the keystone supertile.",
          narration="The printed condition one only watches for paths through the "
                    "keystone supertile itself — its critical faces are the keystone "
                    "block's north and south faces, shown here.",
          pause=1.0, highlight=Highlight(rect=(M, 0, 2 * M, M)))
    b.seg(5, "Temperature 1: fuzz tiles attach one bond at a time in the WEST column.",
          narration="But at temperature one, tiles attach by a single bond. One by one, "
                    "fuzz tiles fill the west column. Every placement is legal clean "
                    "fuzz, face adjacent to a represented block.",
          rate=.8, pause=.5)
    b.seg(5, "The two fingers are now bond-connected — through the west column only.",
          narration="And now the top finger and the bottom finger are connected by a "
                    "chain of positive bonds — running through the west column only.",
          pause=2.0,
          highlight=Highlight(path=[(M, M), (M - 1, M), (M - 1, M - 1),
                                    (M - 1, 1), (M - 1, 0), (M - 1, -1),
                                    (M, -1)]))
    b.seg(5, "The chain avoids every keystone face: literal condition (1) never fires.",
          narration="Notice what did not happen: the chain never crossed a keystone "
                    "face. The paper's literal condition one never fires.",
          pause=2.0, highlight=Highlight(rect=(M, 0, 2 * M, M)))
    b.seg(5, "Yet no bond-free separator can cross the strip — the p. 20 inference fails, already in 2D.",
          narration="Yet the page twenty inference claims a bond-free separator curve "
                    "still exists. It cannot: the chain now blocks every such curve. "
                    "This failure needs only two dimensions.",
          pause=2.5)
    b.outro = ("Repair: critical ports must span BOTH columns — BoxPortCritical (ERRATA P1).")
    return b


def main(quality="low_quality", engine="edge", voice=None, lang="en",
         tag=""):
    out = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(out, exist_ok=True)
    run = rendering_run()
    board = build_board_zh() if lang == "zh" else build_board()
    stem = "errata-p1-westbypass" + (f"-{tag}" if tag else "")
    manifest = build_manifest(M)
    manifest_errors = manifest.validate()
    if manifest_errors:
        raise ValueError(f"counterconfiguration manifest invalid: {manifest_errors}")
    manifest.to_json(os.path.join(out, stem + ".manifest.json"))
    narrate(board, os.path.join(out, f"p1-narr{('-' + tag) if tag else ''}"),
            engine=engine, voice=voice)
    board.to_json(os.path.join(out, stem + ".storyboard.json"))
    warns = render_run(run, board, os.path.join(out, stem), quality=quality,
                       sub_lang="chi" if lang == "zh" else "eng")
    print("warnings:", warns or "NONE")
    print(os.path.join(out, stem + ".mp4"))


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("quality", nargs="?", default="low_quality")
    ap.add_argument("--engine", default="edge")
    ap.add_argument("--voice", default=None)
    ap.add_argument("--lang", default="en")
    ap.add_argument("--tag", default="")
    a = ap.parse_args()
    main(a.quality, a.engine, a.voice, a.lang, a.tag)
