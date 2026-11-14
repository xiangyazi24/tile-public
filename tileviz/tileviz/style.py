"""Role → style registry, shared by every backend.

One row per role: matplotlib facecolor/edgecolor/alpha AND the TikZ fill.
Extend with `register(role, ...)` per project; renderers fail loudly on an
unknown role (silent default colors have caused misread figures).
"""

STYLES = {
    #  role          mpl fc     mpl ec     alpha  tikz fill
    "represented": ("#4878b0", "#2a4a72", .95, "blue!55"),
    "seed":        ("#c04878", "#7a2a4a", .95, "purple!60"),
    "keystone":    ("#7b52ab", "#4a2a72", .95, "violet!70"),
    "finger":      ("#5a9bd5", "#2a4a72", .95, "blue!40"),
    "flag":        ("#e8a33d", "#8a5a10", .95, "orange!70"),
    "arm":         ("#4878b0", "#2a4a72", .95, "blue!55"),
    "fuzz":        ("#f2e2a0", "#b0a060", .90, "yellow!35"),   # legal, occupiable
    "fuzztile":    ("#d8c060", "#907820", .95, "yellow!70!brown"),  # placed fuzz
    "moat":        ("#c8e6c9", "#7dbb80", .75, "green!22"),    # clean-forbidden
    "empty2":      ("#eeeeee", "#cccccc", .60, "gray!12"),     # dead, L1>=2
    "notcond":     ("#f8d0d0", "#c08080", .85, "red!18"),      # empty by ¬(2)/causality
    "simtile":     ("#b0b0d8", "#5a5a90", .95, "blue!25"),     # generic simulator tile
    "highlight":   ("#ffd54f", "#c8a000", .95, "yellow!60"),
}


def get(role):
    if role not in STYLES:
        raise KeyError(f"tileviz: unknown role '{role}' — register() it in style.py")
    return STYLES[role]


def register(role, mpl_fc, mpl_ec, alpha, tikz):
    STYLES[role] = (mpl_fc, mpl_ec, alpha, tikz)
