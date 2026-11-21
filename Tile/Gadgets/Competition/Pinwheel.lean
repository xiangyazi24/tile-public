/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Position
import Tile.Geometry.Grid
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Tile.Assembly.Configuration

/-!
# The pinwheel offset

The negative half of `PreClaimCandidatesReverse` needs the four probes' pre-claim
supports to be pairwise disjoint away from the shared centre.  Section 4 does not
supply that: the counters have logarithmic width, Figure 14 is explicitly not to
scale, and no transverse-separation inequality is stated anywhere.  What the
source does supply is the *shape* -- Figure 14 arranges the four wide bodies
pinwheel-fashion, and Figure 15(a) narrows the approach to a single row of tiles
once the countdown reaches zero.

This file is that shape, as arithmetic.  Fix a centre and let

* `w ≥ 1` bound the transverse width of a wide body, and
* `k ≥ 1` be the radius at which the body ends and the narrow approach begins.

Each side's footprint is a `Band`, offset to *one* side of its own axis by the
same handedness for all four, together with a `Stem` on the axis itself:

```
Band s = { centre + a·s + b·ccw(s) : k ≤ a, lo ≤ b < w }
Stem s = { centre + a·s          : 1 ≤ a < k }
```

For the Section 4 counter the parameters come out as follows, and both are
ours rather than the paper's.  With `B = ⌈log₂(h+1)⌉` logical bit columns at a
pitch of four lattice units, the transverse span is `4(B-1)`, so `w = 4(B-1)+1`
suffices; the counter depth is a constant fraction of the macrotile side, so
`w = Θ(log c)`.  The radius `k` is not a paper parameter at all --- the source
only says that a one-tile-wide path continues to the centre once the counter
finishes --- so `k` may simply be taken equal to `w`.  Lengthening the stem
costs nothing transversally, since the stem is one cell wide.  Hence `w ≤ k`,
the only hypothesis of the disjointness below, is free.

`preClaim_disjoint` is the payoff: the four footprints are pairwise disjoint.
The common handedness is what does the work -- each band leans counterclockwise off its
own axis (our convention; the paper's Figure 15 leans the other way, see
`counterclockwise`), so the band of one side and the band of the next never share a
quadrant, and the stems are four punctured rays.

Everything is in the base plane's two coordinates; the third is untouched, so a
disjointness proved here lifts to any assignment of heights.
-/

set_option autoImplicit false

namespace Tile
namespace Gadgets
namespace Competition
namespace Pinwheel

open Tile.Geometry

/-- The four outward steps, as integer pairs, indexed the way the competition
kernel indexes sides. -/
def outward : Fin 4 → ℤ × ℤ
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (-1, 0)

/-- The counterclockwise quarter turn on those steps.

The handedness here is *ours*, chosen to fit the implemented counter, not a
consequence of the paper.  Audit 2026-09-12 (an earlier draft-6 task 010, against the
rendered Figure 15): in the paper the least-significant-bit column *is* the stem
column (the `Done`/`Win` cells continue the `L` column), the body lies on the
clockwise side of that column, and the winner's return runs one column further
counterclockwise, outside the body.  In our counter (`Frame.localFrameBase =
(4W+3,0,0)`) the stem/marker axis is the clockwise edge (`b = 0`), the LSB is
column 0 at the far counterclockwise end (`b = 4W+3`), and the readback lane of
the RR atlas sits between them at `b = 1`; so our body leans counterclockwise
off the stem.  Both layouts are pinwheels; the disjointness below is symmetric
under swapping the handedness.  An earlier version of this comment claimed the
paper forces the counterclockwise lean; that claim was wrong. -/
def counterclockwise : Fin 4 → ℤ × ℤ
  | 0 => (-1, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | 3 => (0, -1)

/-- The wide body of one side: it starts at radius `k` and leans counterclockwise
off its own axis, from transverse offset `lo` up to (but not including) `w`. -/
def Band (centre : Position 3) (s : Fin 4) (lo k w h : ℤ) : Set (Position 3) :=
  {p | ∃ a b : ℤ, k ≤ a ∧ a < h ∧ lo ≤ b ∧ b < w ∧
        p 0 = centre 0 + a * (outward s).1 + b * (counterclockwise s).1 ∧
        p 1 = centre 1 + a * (outward s).2 + b * (counterclockwise s).2}

/-- The narrow approach of one side: the punctured axis segment inside radius
`k`. -/
def Stem (centre : Position 3) (s : Fin 4) (k : ℤ) : Set (Position 3) :=
  {p | ∃ a : ℤ, 1 ≤ a ∧ a < k ∧
        p 0 = centre 0 + a * (outward s).1 ∧
        p 1 = centre 1 + a * (outward s).2}

/-- One side's whole pre-claim footprint. -/
def PreClaim (centre : Position 3) (s : Fin 4) (lo k w h : ℤ) : Set (Position 3) :=
  Band centre s lo k w h ∪ Stem centre s k

/-- The centre itself is in nobody's footprint. -/
theorem centre_not_mem_preClaim (centre : Position 3) (s : Fin 4) {lo k w h : ℤ}
    (hk : 1 ≤ k) :
    centre ∉ PreClaim centre s lo k w h := by
  rintro (⟨a, b, ha, hah, hb, hbw, hx, hy⟩ | ⟨a, ha, hak, hx, hy⟩) <;>
    fin_cases s <;>
    simp only [outward, counterclockwise] at hx hy <;>
    omega

/-- **The pinwheel is disjoint.**  Distinct sides have disjoint pre-claim
footprints, bands and stems alike.  The only hypothesis the proof uses is that a
body leans no further off its axis than the radius at which it starts, `w ≤ k`;
the common handedness does the rest. -/
theorem preClaim_disjoint (centre : Position 3) {s t : Fin 4} (hst : s ≠ t)
    {lo k w h : ℤ} (hwk : w ≤ k)
    {p : Position 3} (hs : p ∈ PreClaim centre s lo k w h) :
    p ∉ PreClaim centre t lo k w h := by
  rintro ht
  fin_cases s <;> fin_cases t <;> simp_all only [ne_eq, not_true_eq_false] <;>
    (rcases hs with ⟨a, b, ha, hah, hb, hbw, hx, hy⟩ | ⟨a, ha, hak, hx, hy⟩) <;>
    (rcases ht with ⟨c, e, hc, hch, he, hew, hx', hy'⟩ | ⟨c, hc, hck, hx', hy'⟩) <;>
    simp only [outward, counterclockwise] at hx hy hx' hy' <;>
    omega

/-! ## A footprint only has to fit inside a band -/

/-- **Containment transports disjointness.**  A physical footprint need not fill
its band.  It is enough that each side's actual cells lie inside that side's
pinwheel footprint; disjointness of the envelopes then separates the footprints.

This is what makes the abstract statement usable.  A counter's occupied cells are
sparse in both directions -- its columns step by four and its sweeps by two --
and its read and write bumps are constant height offsets of the same horizontal
location, so they project onto the same `(a, b)` point and cost nothing here,
since `Band` and `Stem` constrain only the first two coordinates. -/
theorem disjoint_of_subset_preClaim (centre : Position 3) {s t : Fin 4} (hst : s ≠ t)
    {lo k w h : ℤ} (hwk : w ≤ k) {F G : Set (Position 3)}
    (hF : F ⊆ PreClaim centre s lo k w h) (hG : G ⊆ PreClaim centre t lo k w h)
    {p : Position 3} (hp : p ∈ F) : p ∉ G := fun hq =>
  preClaim_disjoint centre hst hwk (hF hp) (hG hq)

/-- The columns of a counter, stepping by four out to index `m`, lie inside a
band of width `4 * m + 1`.  Nothing has to be rescaled: the band's transverse
parameter ranges over integers, so a sparse set of columns is already a subset
of a wide enough contiguous one. -/
theorem sparse_column_lt (m i : ℤ) (hi : 0 ≤ i) (him : i ≤ m) :
    0 ≤ 4 * i ∧ 4 * i < 4 * m + 1 := by
  omega

/-! ## Negative locality -/

/-- The region the race happens in: the union of the four pre-claim envelopes.
Nothing outside it is constrained by the pinwheel, and nothing outside it needs
to be. -/
def contestedRegion (centre : Position 3) (lo k w h : ℤ) : Set (Position 3) :=
  ⋃ s : Fin 4, PreClaim centre s lo k w h

theorem subset_contestedRegion (centre : Position 3) (s : Fin 4) (lo k w h : ℤ) :
    PreClaim centre s lo k w h ⊆ contestedRegion centre lo k w h := by
  intro p hp
  exact Set.mem_iUnion.mpr ⟨s, hp⟩

/-- **The pinwheel supplies the negative locality half.**

Three sets have to be kept apart and an earlier draft of this statement ran two
of them together: what the configuration currently holds, what *this* side has
already placed, and where this side is still going to grow.

* `placed s` is the second --- the cells side `s` has actually put down so far.
  It is a subset of that side's envelope, which is all the pinwheel needs.
* `R` is the third, the side's remaining route.  It is inside the same envelope
  and it is *disjoint from `placed s`*, because a plan does not revisit a cell.
  That is `hown`, and it is a statement about one side's own plan rather than
  about the competition --- which is exactly why the route handed to an
  enabledness argument has to be the remaining one.
* The cover is local.  A real pre-claim assembly also holds the input
  supersides, the seed, the perimeter information bands and whatever the
  neighbouring macroblocks have built, so it cannot be covered by four probe
  footprints.  Only the contested region is, and only that is needed.

Nothing here mentions probes, counters or plans; it is the pinwheel and a local
cover.  That division is deliberate.  A real pre-claim assembly holds several
inherited families --- the seed or the parent's handoff, the input supersides,
the perimeter information bands, read and write traces, and whatever the
neighbouring macroblocks have built --- and a lemma that knew about them would
have to be rewritten every time another family turned up.  The intended pipeline
is instead

```
global pre-claim assembly
  -> a phase cover naming every family present
  -> restrict to the competition region
  -> a probe-only cover there
  -> this lemma
```

so the families live in the bridge and this statement consumes only the last
step.  The bridge is the obligation that remains. -/
theorem foreign_free_of_pinwheel {payload : Type*} (centre : Position 3)
    {lo k w h : ℤ} (hwk : w ≤ k)
    (placed : Fin 4 → Set (Position 3))
    (hplaced : ∀ s, placed s ⊆ PreClaim centre s lo k w h)
    (cfg : Configuration (Position 3) payload)
    (hcover : ∀ p ∈ contestedRegion centre lo k w h, cfg p ≠ none → ∃ s, p ∈ placed s)
    (s : Fin 4) {R : Set (Position 3)}
    (hR : R ⊆ PreClaim centre s lo k w h)
    (hown : ∀ p ∈ R, p ∉ placed s)
    {p : Position 3} (hp : p ∈ R) :
    cfg p = none := by
  by_contra hne
  obtain ⟨t, hmem⟩ :=
    hcover p (subset_contestedRegion centre s lo k w h (hR hp)) hne
  by_cases hts : t = s
  · subst hts
    exact hown p hp hmem
  · exact disjoint_of_subset_preClaim centre (fun h => hts h.symm) hwk hR
      (fun q hq => hplaced t hq) hp hmem

/-- Distinct pre-claim footprints are not even face-adjacent when the stem
radius also clears the lower transverse overhang by two cells.  The
band-band branches that can meet through that overhang use `hlo`; the
remaining band/stem and stem/stem branches use the radial separation and
`hwk`.  A step in the third coordinate leaves the first two coordinates
unchanged and is covered by the same inequalities as disjointness.

Thus, before any claim, no tile of one probe has a neighbouring cell occupied
by another probe, so there is no cross-probe face candidate at this stage. -/
theorem preClaim_not_adjacent (centre : Position 3) {s t : Fin 4} (hst : s ≠ t)
    {lo k w h : ℤ} (hwk : w ≤ k) (hlo : -lo + 2 ≤ k)
    {p q : Position 3} (hp : p ∈ PreClaim centre s lo k w h)
    (hq : q ∈ PreClaim centre t lo k w h) :
    ¬ Geometry.Adjacent p q := by
  rintro ⟨e, heq⟩
  rcases e with ⟨i, sign⟩
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  fin_cases i <;> cases sign <;>
    simp [Position.translate, Direction.step, AxisSign.coefficient] at hx hy <;>
    fin_cases s <;> fin_cases t <;>
    simp_all only [ne_eq, not_true_eq_false] <;>
    (rcases hp with ⟨a, b, ha, hah, hb, hbw, hxp, hyp⟩ |
        ⟨a, ha, hak, hxp, hyp⟩) <;>
    (rcases hq with ⟨c, d, hc, hch, hd, hdw, hxq, hyq⟩ |
        ⟨c, hc, hck, hxq, hyq⟩) <;>
    simp only [outward, counterclockwise] at hxp hyp hxq hyq <;>
    omega

/-- A cell of one pre-claim footprint that is face-adjacent to its centre is
on that side's stem, and its radial parameter is exactly `1`.  The strict
radius hypothesis excludes every band cell and makes this the only possible
claim locus; the third coordinate remains unconstrained by the footprint
definitions. -/
theorem centre_adjacent_only_stems (centre : Position 3) (s : Fin 4)
    {lo k w h : ℤ} (hk : 1 < k) {p : Position 3}
    (hp : p ∈ PreClaim centre s lo k w h)
    (hadj : Geometry.Adjacent centre p) :
    p ∈ Stem centre s k ∧
      p 0 = centre 0 + (outward s).1 ∧
      p 1 = centre 1 + (outward s).2 := by
  rcases hp with hband | hstem
  · exfalso
    rcases hadj with ⟨e, heq⟩
    rcases e with ⟨i, sign⟩
    have hx := congrFun heq 0
    have hy := congrFun heq 1
    fin_cases i <;> cases sign <;>
      simp [Position.translate, Direction.step, AxisSign.coefficient] at hx hy <;>
      fin_cases s <;>
      rcases hband with ⟨a, b, ha, hah, hb, hbw, hxp, hyp⟩ <;>
      simp only [outward, counterclockwise] at hxp hyp <;>
      omega
  · rcases hstem with ⟨a, ha, hak, hxp, hyp⟩
    have haone : a = 1 := by
      rcases hadj with ⟨e, heq⟩
      rcases e with ⟨i, sign⟩
      have hx := congrFun heq 0
      have hy := congrFun heq 1
      fin_cases i <;> cases sign <;>
        simp [Position.translate, Direction.step, AxisSign.coefficient] at hx hy <;>
        fin_cases s <;>
        simp only [outward] at hxp hyp <;>
        omega
    subst a
    exact ⟨⟨1, by omega, by omega, hxp, hyp⟩, by simpa using hxp, by simpa using hyp⟩

end Pinwheel
end Competition
end Gadgets
end Tile

namespace Tile.Gadgets.Competition.Pinwheel
#check Band
#check Stem
#check preClaim_disjoint

#print axioms centre_not_mem_preClaim
#print axioms preClaim_disjoint
#print axioms disjoint_of_subset_preClaim
#print axioms sparse_column_lt
#print axioms subset_contestedRegion
#print axioms foreign_free_of_pinwheel
#print axioms preClaim_not_adjacent
#print axioms centre_adjacent_only_stems
end Tile.Gadgets.Competition.Pinwheel
