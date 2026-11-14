#!/usr/bin/env python3
"""LIVE T18 dynamics demo: grow the witness with scripted arm lengths.
Equal turn columns ⇒ keystone+flagpole+flag attach (cooperative τ=2 event);
unequal ⇒ growth terminates at the finger tips. Usage:
    python3 t18_dynamics.py [topN botN]   (default 7 7; try 7 9)
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from tileviz import atam, render_png

T = atam.tile

TILES = [
    # junction column (deterministic, strength-2 unique glues)
    T("j1", role="represented", N=("ju2", 2), S=("j0u", 2)),
    T("j2", role="represented", N=("armT0", 2), S=("ju2", 2)),
    T("j3", role="represented", S=("jd2", 2), N=("j0d", 2)),
    T("j4", role="represented", S=("armB0", 2), N=("jd2", 2)),
    # arm corners (attach on top/bottom of the junction) + repeating arm tiles
    T("aT", role="arm", S=("armT0", 2), E=("g4", 2)),
    T("aT+", role="arm", W=("g4", 2), E=("g4", 2)),
    T("aB", role="arm", N=("armB0", 2), E=("g8", 2)),
    T("aB+", role="arm", W=("g8", 2), E=("g8", 2)),
    # turn tiles compete with arm continuation at the same site
    T("tT", role="finger", W=("g4", 2), S=("f1", 2)),
    T("tB", role="finger", W=("g8", 2), N=("f5", 2)),
    # finger middles and tips (tips expose the strength-1 cooperative glues)
    T("fT", role="finger", N=("f1", 2), S=("f2", 2)),
    T("fTt", role="finger", N=("f2", 2), S=("g11", 1)),
    T("fB", role="finger", S=("f5", 2), N=("f6", 2)),
    T("fBt", role="finger", S=("f6", 2), N=("g14", 1)),
    # keystone (cooperative: needs BOTH strength-1 glues at τ=2), flagpole, flag
    T("K", role="keystone", N=("g11", 1), S=("g14", 1), E=("g15", 2)),
    T("fp", role="flag", W=("g15", 2), E=("g16", 2)),
    T("fl", role="flag", W=("g16", 2)),
]

SEED = {(0, 0, 0): T("σ", role="seed", N=("j0u", 2), S=("j0d", 2))}


def scripted(topN, botN):
    """Force the nondeterministic turn choice at given columns."""
    def choose(cands):
        best = []
        for pos, t in cands:
            x, y, z = pos
            if t.name == "tT" and x != topN:
                continue
            if t.name in ("aT", "aT+") and x >= topN:
                continue
            if t.name == "tB" and x != botN:
                continue
            if t.name in ("aB", "aB+") and x >= botN:
                continue
            best.append((pos, t))
        return best[0] if best else None
    return choose


def main(topN=7, botN=7):
    sys_ = atam.System(TILES, SEED, temperature=2, dim=2)
    run = atam.Run(sys_, chooser=scripted(topN, botN))
    n = run.run()
    got_k = any(t.name == "K" for t in run.assembly.values())
    m = run.to_manifest(
        title=f"T18 dynamics (simulated, τ=2): top arm→{topN}, bottom arm→{botN}; "
              f"{n} attachments; keystone {'PLACED — flag grows' if got_k else 'IMPOSSIBLE (tips misaligned)'}")
    m.legend = [("seed", "seed/junction"), ("arm", "arms"),
                ("finger", "turn/finger"), ("keystone", "keystone"),
                ("flag", "flagpole/flag")]
    out = os.path.join(os.path.dirname(__file__), "..", "out")
    os.makedirs(out, exist_ok=True)
    tag = f"{topN}v{botN}"
    m.to_json(f"{out}/t18-dyn-{tag}.json")
    print(render_png(m, f"{out}/t18-dyn-{tag}.png"), "| keystone:", got_k,
          "| errors:", m.validate())


if __name__ == "__main__":
    a = int(sys.argv[1]) if len(sys.argv) > 2 else 7
    b = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    main(a, b)
