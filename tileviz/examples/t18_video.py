#!/usr/bin/env python3
"""T18 proof video (manim): the cooperation moment, 3b1b-style.
Renders the 7v7 run with proof-node pauses. Usage:
    python3 t18_video.py [quality]     (default low_quality)
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.dirname(__file__))
from t18_dynamics import TILES, SEED, scripted
from tileviz import atam
from tileviz.storyboard import Storyboard, Highlight
from tileviz.manim_scene import render_run

N = 7


def main(quality="low_quality"):
    run = atam.Run(atam.System(TILES, SEED, 2, 2), chooser=scripted(N, N))
    run.run()
    H = run.history
    # locate proof nodes in the history
    idx = {name: i for i, (_, name) in enumerate(H)}
    junction_done = max(idx[n] for n in ("j1", "j2", "j3", "j4")) + 1
    turns_done = max(idx["tT"], idx["tB"]) + 1
    tips_done = max(idx["fTt"], idx["fBt"]) + 1
    keystone_done = idx["K"] + 1

    board = Storyboard(title="Why tile assembly needs cooperation (T18)")
    board.seg(junction_done, "Seed and junction: a deterministic strength-2 chain.",
              pause=0.8, rate=1.5)
    board.seg(turns_done,
              "Arms grow east NONDETERMINISTICALLY: at every step, extend or turn.",
              pause=1.5, rate=2.5)
    board.seg(tips_done,
              "Both arms happened to turn at the same column; fingers grow toward each other.",
              pause=1.0, rate=1.5)
    board.seg(tips_done,
              "The tips expose two STRENGTH-1 glues. At temperature 2, neither suffices alone.",
              pause=3.0, rate=1.0,
              highlight=Highlight(cells=[(N, 1, 0), (N, -1, 0)],
                                  label="two strength-1 glues"))
    board.seg(keystone_done,
              "The keystone binds only because BOTH tips are already there — cooperation.",
              pause=2.5, rate=0.7,
              highlight=Highlight(cells=[(N, 0, 0)]))
    board.seg(len(H), "Flagpole and flag: the observable event that certifies equal arms.",
              pause=1.5, rate=1.5)
    board.outro = ("Temperature 1 cannot enforce the double requirement — "
                   "the paper's negative result starts exactly here.")

    out = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(out, exist_ok=True)
    board.to_json(os.path.join(out, "t18-video.storyboard.json"))
    path = render_run(run, board, os.path.join(out, "t18-cooperation"),
                      quality=quality)
    print(path)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "low_quality")
