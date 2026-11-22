/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Grid
import Tile.Gadgets.Primitives.CounterProbe.Layout
import Tile.Construction.Orientation
import Tile.Construction.Seed.Competition
import Mathlib.Tactic

/-!
# The shared coordinate ledger for the four oriented counter probes

Meunier et al. §4.2.3 (p.29 / PDF 29) says that the common center of the four
competing probes is **one physical cell**, and that each probe's final approach
is **one tile wide**.  The source gives no coordinates, so this is recorded in
`docs/errata/section4-source-atoms.md` as source atom `S4-29`, with status
`SOURCE-UNDERSPECIFIED` and the obligation

> prove every oriented tip's inward mate is the same center, and that no other
> cell implements the race,

whose recorded residual was: `Layout.translate_inward_tip`,
`FourProbe.Spec.center` and the four-side rotation foundations exist, but there
is **no concrete shared coordinate ledger**.  This file is that ledger.

**Scope correction.**  The recorded phrase "no other cell implements the race"
is *not* a geometric statement about common neighbours; in aTAM a race is about
possible attachments.  The obligation therefore splits into five clauses:

  (i)   each completed probe's final ordinary-tile approach is a one-cell-wide
        axial path;
  (ii)  its last pre-center cell is the corresponding `Competition.tipPosition`;
  (iii) one inward step from that cell is the single shared
        `Competition.center`;
  (iv)  no probe-body position is the center;
  (v)   in the *common global system*, the exact claim frontier contributed by
        completed probes consists only of placements at that center.

Where this sits on the live route: it supports `PAPER-PROBE-COMPETITION` and
`PAPER-PROBE-COUNTER`, which chain up through `PAPER-hand-off` to `D2`/`D3`,
then `D5`, `D6-COMPILE`, `GOAL-section4-singleton`, `LIFT-finiteSeed` and
`GOAL-UNIVERSALITY-FINITE-SEED` in `research-map/claims.jsonl`.

This file discharges (ii) and (iii) outright, supplies the structure and the
canonical instances for (i), and leaves (iv) and (v) open: (iv) needs a concrete
probe plan, and (v) is dynamics, already proved for the nine-cell fixture in
`Competition.lean` but not yet for a generic probe.  `tipPosition_injective` and
`eq_center_of_adjacent_tips` below are *supporting* lemmas; neither is clause
(v), and neither is implied by the source.

Two independent pieces of geometry already exist and had never been joined.

* `Tile/Gadgets/Primitives/CounterProbe/Layout.lean` is **single-orientation**:
  its `inward` direction is the literal `⟨1, .negative⟩`, and `Data.center`,
  `Data.tip`, `Data.translate_inward_tip` are stated only in that one frame.
* `Tile/Construction/Seed/Competition.lean` is **four-oriented**: it fixes one
  `center`, derives `tipPosition side` by `Side4.towardBase`, and proves the
  race semantics (`at_most_one_winner`, `losing_approach_blocked`,
  `afterEscape_terminal`) over a nine-cell certified fixture.  Its own docstring
  names the first missing physical implication: *no common-carrier theorem maps
  a completed probe tip to any `tipPosition`*.

The ledger below supplies the coordinate half of that missing map.  It defines
inward and outward displacement in the oriented frame of an arbitrary `Side4`,
proves the two are inverse, identifies the north instance with the existing
`Layout` arithmetic on the nose, and then discharges the `S4-29` obligation
against the `Competition` fixture's own `center` and `tipPosition`.

What is **not** claimed here: nothing in this file says a counter run reaches
its tip, that the probe body is producible, or that the `CounterProbe` carrier
is Paper `L0`.  Those are dynamics, not coordinates, and they remain open under
`S4-28`.  This file is pure lattice arithmetic; every theorem
is about displacement only.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.OrientedProbeLedger

open Tile.Geometry

abbrev Side := Tile.Construction.Orientation.Side4
abbrev Position3 := Geometry.Position 3

/-! ## 1. Oriented inward displacement -/

/-- The point `n` lattice steps from `anchor` toward the shared center, in the
oriented frame of `side`.  For `side = .north` this is exactly the canonical
`CounterProbe.Layout.inwardPoint`; see `inwardPoint_north`. -/
def inwardPoint (side : Side) (anchor : Position3) (n : ℕ) : Position3 :=
  Position.translate ((n : ℤ) • side.towardCenter.step) anchor

/-- The point `n` lattice steps from `center` back out toward `side`'s probe
base. -/
def outwardPoint (side : Side) (center : Position3) (n : ℕ) : Position3 :=
  Position.translate ((n : ℤ) • side.towardBase.step) center

@[simp] theorem inwardPoint_zero (side : Side) (anchor : Position3) :
    inwardPoint side anchor 0 = anchor := by
  funext i
  simp [inwardPoint, Position.translate]

@[simp] theorem outwardPoint_zero (side : Side) (center : Position3) :
    outwardPoint side center 0 = center := by
  funext i
  simp [outwardPoint, Position.translate]

/-- Taking one more inward step is one application of `towardCenter`.  This is
the only place the abstract count is connected to the oriented direction. -/
theorem inwardPoint_succ (side : Side) (anchor : Position3) (n : ℕ) :
    inwardPoint side anchor (n + 1) =
      Position.translate side.towardCenter.step (inwardPoint side anchor n) := by
  funext i
  simp only [inwardPoint, Position.translate_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Taking one more outward step is one application of `towardBase`. -/
theorem outwardPoint_succ (side : Side) (center : Position3) (n : ℕ) :
    outwardPoint side center (n + 1) =
      Position.translate side.towardBase.step (outwardPoint side center n) := by
  funext i
  simp only [outwardPoint, Position.translate_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- **Inward and outward displacement are inverse.**  Walking `n` steps out
from a center and then `n` steps back in returns to that center, on every one
of the four sides. -/
@[simp] theorem inwardPoint_outwardPoint (side : Side) (center : Position3)
    (n : ℕ) : inwardPoint side (outwardPoint side center n) n = center := by
  funext i
  simp only [inwardPoint, outwardPoint, Position.translate_apply, Pi.smul_apply,
    smul_eq_mul, Tile.Construction.Orientation.Side4.towardBase_eq_opposite,
    Geometry.Direction.step_opposite, Pi.neg_apply]
  ring

/-- Distinct inward counts give distinct points: the oriented displacement is
injective in the step count. -/
theorem inwardPoint_injective (side : Side) (anchor : Position3) {m n : ℕ}
    (h : inwardPoint side anchor m = inwardPoint side anchor n) : m = n := by
  have haxis := congrFun h side.towardCenter.axis
  simp only [inwardPoint, Position.translate_apply, Pi.smul_apply, smul_eq_mul,
    Geometry.Direction.step_axis] at haxis
  have hcoeff : side.towardCenter.sign.coefficient ≠ 0 :=
    side.towardCenter.sign.coefficient_ne_zero
  have : (m : ℤ) = (n : ℤ) := by
    have := mul_right_cancel₀ hcoeff (by linarith : (m : ℤ) * _ = (n : ℤ) * _)
    exact this
  exact_mod_cast this

/-! ## 2. The north instance is the existing single-orientation arithmetic -/

/-- The canonical north inward face is literally the `CounterProbe` inward
face.  Both are `⟨1, .negative⟩`. -/
theorem towardCenter_north_eq_inward :
    (Tile.Construction.Orientation.Side4.north).towardCenter =
        Tile.Gadgets.CounterProbe.Layout.inward :=
  rfl

/-- **Bridge.**  On the north side the oriented ledger is definitionally the
arithmetic the counter modules already use, so every `Layout` endpoint theorem
transports to the ledger without restating it. -/
theorem inwardPoint_north (anchor : Position3) (n : ℕ) :
    inwardPoint .north anchor n
      = Tile.Gadgets.CounterProbe.Layout.inwardPoint anchor n := by
  have hstep : ∀ j : Fin 3, (Tile.Construction.Orientation.Side4.north).towardCenter.step j
      = Tile.Gadgets.CounterProbe.Layout.pt 0 (-1) 0 j :=
    fun j => congrFun Tile.Gadgets.CounterProbe.Layout.inward_step j
  funext i
  simp only [inwardPoint, Tile.Gadgets.CounterProbe.Layout.inwardPoint,
    Position.translate_apply, Pi.smul_apply, smul_eq_mul, hstep]
  fin_cases i <;> simp [Tile.Gadgets.CounterProbe.Layout.pt]

/-! ## 3. Anchors and tips placed against one shared center -/

/-- The probe anchor for `side`, placed so that the probe's own frame is
`span` inward steps from the given shared center. -/
def anchorOf (side : Side) (center : Position3) (span : ℕ) : Position3 :=
  outwardPoint side center span

/-- The pre-center tip of `side`'s probe, one inward step short of the shared
center. -/
def tipOf (side : Side) (center : Position3) (span : ℕ) : Position3 :=
  inwardPoint side (anchorOf side center span) (span - 1)

/-- **All four probes end at the same cell.**  Whatever the four spans are,
each side's probe frame reaches the one shared center. -/
theorem inwardPoint_anchorOf (side : Side) (center : Position3) (span : ℕ) :
    inwardPoint side (anchorOf side center span) span = center :=
  inwardPoint_outwardPoint side center span

/-- **The tip is exactly one cell from the center**, measured in the side's own
oriented frame, for every span that admits a pre-center cell at all. -/
theorem tipOf_eq (side : Side) (center : Position3) {span : ℕ} (hspan : 1 ≤ span) :
    tipOf side center span = Position.translate side.towardBase.step center := by
  have hcast : ((span - 1 : ℕ) : ℤ) = (span : ℤ) - 1 := by omega
  funext i
  simp only [tipOf, anchorOf, inwardPoint, outwardPoint, Position.translate_apply,
    Pi.smul_apply, smul_eq_mul, hcast,
    Tile.Construction.Orientation.Side4.towardBase_eq_opposite,
    Geometry.Direction.step_opposite, Pi.neg_apply]
  ring

/-- One inward step from the tip is the shared center: the oriented form of the
endpoint equality, now available on all four sides rather than only north. -/
theorem translate_towardCenter_tipOf (side : Side) (center : Position3)
    {span : ℕ} (hspan : 1 ≤ span) :
    Position.translate side.towardCenter.step (tipOf side center span) = center := by
  rw [tipOf_eq side center hspan]
  funext i
  simp only [Position.translate_apply, Tile.Construction.Orientation.Side4.towardBase_eq_opposite,
    Geometry.Direction.step_opposite, Pi.neg_apply]
  ring

/-! ## 4. Join with the certified competition fixture -/

/-- The ledger's tip at the fixture's center is exactly the fixture's arrived
tip.  This is the coordinate half of the common-carrier map that
`Tile.Construction.Seed.Competition` records as its first missing implication. -/
theorem tipOf_competition (side : Side) {span : ℕ} (hspan : 1 ≤ span) :
    tipOf side Tile.Construction.Seed.Competition.center span =
        Tile.Construction.Seed.Competition.tipPosition side :=
  tipOf_eq side Tile.Construction.Seed.Competition.center hspan

/-- **S4-29 clause (iii): every oriented tip's inward mate is the one shared
center.** -/
theorem translate_towardCenter_tipPosition (side : Side) :
    Position.translate side.towardCenter.step (Tile.Construction.Seed.Competition.tipPosition side)
      = Tile.Construction.Seed.Competition.center := by
  funext i
  simp only [Tile.Construction.Seed.Competition.tipPosition, Position.translate_apply,
    Tile.Construction.Orientation.Side4.towardBase_eq_opposite,
    Geometry.Direction.step_opposite, Pi.neg_apply]
  ring

/-- The shared center is a face neighbour of every arrived tip. -/
theorem adjacent_tipPosition_center (side : Side) :
    Geometry.Adjacent (Tile.Construction.Seed.Competition.tipPosition side)
        Tile.Construction.Seed.Competition.center :=
  ⟨side.towardCenter, (translate_towardCenter_tipPosition side).symm⟩

/-- The four arrived tips are four distinct cells, so the four approaches are
genuinely four different lanes. -/
theorem tipPosition_injective : Function.Injective
    Tile.Construction.Seed.Competition.tipPosition := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | (exact absurd h (by decide))

/-- The shared center is the *only* lattice cell face-adjacent to all four
arrived tips; two opposite tips already pin it.

This is a **supporting** geometric fact, not clause (v).  Clause (v) is an exact
claim-frontier statement about attachments, and a stray cell adjacent to only
one tip could still admit an unintended attachment without contradicting this
theorem.  Recorded here because it is cheap and true, not because §4.2.3 asks
for it. -/
theorem eq_center_of_adjacent_tips {p : Position3}
    (h : ∀ side : Side, Geometry.Adjacent (Tile.Construction.Seed.Competition.tipPosition side) p) :
    p = Tile.Construction.Seed.Competition.center := by
  obtain ⟨⟨an, sn⟩, hdn⟩ := h .north
  obtain ⟨⟨as, ss⟩, hds⟩ := h .south
  subst hdn
  revert hds
  fin_cases an <;> cases sn <;> fin_cases as <;> cases ss <;> decide

/-! ## 4b. Rotation conjugacy

The ledger is not four unrelated coordinate systems: it is the one canonical
north construction conjugated by the side's quarter turn.  That is what lets the
existing single-orientation `Layout` arithmetic transport to the other three
sides instead of being re-proved by case analysis. -/

/-- Quarter turns are `ℤ`-linear on displacement vectors. -/
theorem rotatePosition_smul (q : Geometry.QuarterTurn) (c : ℤ) (v : Position3) :
    q.rotatePosition (c • v) = c • q.rotatePosition v := by
  cases q <;> ext i <;> fin_cases i <;> simp [Geometry.QuarterTurn.rotatePosition]

/-- **Conjugacy law.**  Oriented inward displacement on `side` is the canonical
north displacement conjugated by `side.turn`. -/
theorem inwardPoint_rotate (side : Side) (anchor : Position3) (n : ℕ) :
    inwardPoint side (side.turn.rotatePosition anchor) n
      = side.turn.rotatePosition
          (Tile.Gadgets.CounterProbe.Layout.inwardPoint anchor n) := by
  rw [← inwardPoint_north anchor n]
  show Position.translate ((n : ℤ) • side.towardCenter.step)
      (side.turn.rotatePosition anchor)
    = side.turn.rotatePosition
        (Position.translate
            ((n : ℤ) • (Tile.Construction.Orientation.Side4.north).towardCenter.step) anchor)
  rw [Geometry.QuarterTurn.rotatePosition_translate, rotatePosition_smul]
  congr 2
  rw [Tile.Construction.Orientation.Side4.towardCenter_eq_rotate,
    Geometry.QuarterTurn.rotateDirection_step]
  rfl

/-! ## 4c. Thin final approach (S4-29 clause (i))

§4.2.3 distinguishes the log-width, two-plane, read-write-gadget counter body
from the *ordinary-tile* filament that leaves the zeroed counter and attempts
the center.  Only the filament is claimed to be one tile wide.  The structure
below records exactly that: a finite axial segment, one cell at every depth, no
lateral offset and no branch, ending at the shared center.

Adjacency of the last cell to the center does **not** by itself express this;
if the physical filament is several cells long, those cells are what the source
calls the single-tile-wide path and they belong in the support. -/

/-- A one-cell-wide axial approach along `side`'s inward axis, ending at
`center`. -/
structure ThinApproach (side : Side) (center : Position3) where
  /-- The outermost cell of the filament. -/
  start : Position3
  /-- The number of inward steps from `start` to `center`. -/
  len : ℕ
  /-- The occupied cells of the filament. -/
  support : Finset Position3
  /-- The filament is exactly the axial segment: one cell per inward depth. -/
  support_eq : support = (Finset.range (len + 1)).image (inwardPoint side start)
  /-- The filament ends at the shared center. -/
  ends_at_center : inwardPoint side start len = center

namespace ThinApproach

variable {side : Side} {center : Position3} (T : ThinApproach side center)

theorem mem_support_iff (p : Position3) :
    p ∈ T.support ↔ ∃ k ≤ T.len, inwardPoint side T.start k = p := by
  rw [T.support_eq]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hp⟩; exact ⟨k, by omega, hp⟩
  · rintro ⟨k, hk, hp⟩; exact ⟨k, by omega, hp⟩

/-- **One cell at every depth.**  The filament has exactly `len + 1` cells, so
no two inward depths share a cell and no depth carries two cells. -/
theorem card_support : T.support.card = T.len + 1 := by
  rw [T.support_eq, Finset.card_image_of_injOn, Finset.card_range]
  intro m _ n _ h
  exact inwardPoint_injective side T.start h

/-- The shared center is the innermost cell of the filament. -/
theorem center_mem_support : center ∈ T.support := by
  rw [T.mem_support_iff]
  exact ⟨T.len, le_refl _, T.ends_at_center⟩

end ThinApproach

/-- §4.2.7 places the target-dependent alignment padding on the **superside**,
between the encodings of `S` and `h` -- not in the filament.  The counter body
consumes the target-dependent distance, and the ordinary-tile approach crosses
only the fixed residual gap left after that alignment.  So the filament's length
is a construction constant of the universal tile set: the same on all four sides
and for every simulated target.

This matters for temperature one.  If the filament length were target-dependent,
a fixed tile set would have to realize an unbounded thin path, and a uniform
self-bonding path tile is unboundedly extendable -- the same defect recorded as
`F5` for the seed.  Because the length is constant, that problem does not arise
here; the losing probes are stopped instead by the occupied centre. -/
def ConstantLength {center : Position3}
    (A : ∀ side : Side, ThinApproach side center) : Prop :=
  ∀ s t : Side, (A s).len = (A t).len

/-- A constant-length family occupies the same number of cells on every side. -/
theorem card_support_eq_of_constantLength {center : Position3}
    {A : ∀ side : Side, ThinApproach side center} (hconst : ConstantLength A)
    (s t : Side) : (A s).support.card = (A t).support.card := by
  rw [(A s).card_support, (A t).card_support, hconst s t]

/-- The **minimal** filament: the single last edge from the tip into the
center.  Recorded separately because using it silently would assume the
physical realization has no ordinary tiles between the last read-write gadget
and the center, which §4.2.3 does not grant. -/
def lastEdgeApproach (side : Side) (center : Position3) {span : ℕ}
    (hspan : 1 ≤ span) : ThinApproach side center where
  start := tipOf side center span
  len := 1
  support := (Finset.range 2).image (inwardPoint side (tipOf side center span))
  support_eq := rfl
  ends_at_center := by
    rw [inwardPoint_succ, inwardPoint_zero]
    exact translate_towardCenter_tipOf side center hspan

/-- The **full** inward ray from a ledger-placed anchor to the shared center is
itself a one-cell-wide axial segment.  This is the upper bound on how long a
thin filament may be under this ledger. -/
def fullApproach (side : Side) (center : Position3) (span : ℕ) :
    ThinApproach side center where
  start := anchorOf side center span
  len := span
  support := (Finset.range (span + 1)).image
    (inwardPoint side (anchorOf side center span))
  support_eq := rfl
  ends_at_center := inwardPoint_anchorOf side center span

/-- The minimal filament family is constant-length, so `ConstantLength` is not
a vacuous requirement. -/
theorem constantLength_lastEdgeApproach (center : Position3) {span : ℕ}
    (hspan : 1 ≤ span) :
    ConstantLength (fun side => lastEdgeApproach side center hspan) :=
  fun _ _ => rfl

/-! ## 5. Transport of the existing `Layout.Data` endpoint theorem -/

open Tile.Gadgets.CounterProbe in
/-- A single-orientation counter layout whose anchor is placed by the ledger
has the shared center as its own `Data.center`.  This is what lets a north
`Layout.Data` be used inside the four-side fixture without redefining it. -/
theorem layoutData_center_eq (c : Position3) (L : Layout.Data)
    (hanchor : L.anchor = anchorOf .north c L.span) : L.center = c := by
  have : L.center = inwardPoint .north L.anchor L.span :=
    (inwardPoint_north L.anchor L.span).symm
  rw [this, hanchor, inwardPoint_anchorOf]

open Tile.Gadgets.CounterProbe in
/-- With the ledger-placed anchor, the layout's own pre-center tip is the
fixture's arrived north tip. -/
theorem layoutData_tip_eq (L : Layout.Data)
    (hanchor : L.anchor = anchorOf .north Tile.Construction.Seed.Competition.center L.span) :
    L.tip = Tile.Construction.Seed.Competition.tipPosition .north := by
  have htip : L.tip = inwardPoint .north L.anchor (L.span - 1) := by
    rw [Layout.Data.tip_eq_inwardPoint, inwardPoint_north]
  rw [htip, hanchor]
  exact tipOf_competition .north L.one_le_span

/-! ## 6. Non-vacuity witness

The two transport theorems above carry the hypothesis that the layout's anchor
was placed by the ledger.  A carried hypothesis is worthless if nothing
satisfies it, so the witness below exhibits an actual `Layout.Data` that does,
and the two corollaries evaluate the transport on it. -/

open Tile.Gadgets.CounterProbe in
/-- The smallest ledger-placed north layout: one bit wide, counting down from
zero, with the span forced to exactly the room condition. -/
def witnessData : Layout.Data where
  width := 1
  one_le_width := le_refl 1
  initial := 0
  initial_lt := by norm_num
  anchor := anchorOf .north Tile.Construction.Seed.Competition.center (Layout.bodyDepth 0 + 1)
  span := Layout.bodyDepth 0 + 1
  room := le_refl _

open Tile.Gadgets.CounterProbe in
theorem witnessData_anchor :
    witnessData.anchor = anchorOf .north Tile.Construction.Seed.Competition.center
        witnessData.span :=
  rfl

open Tile.Gadgets.CounterProbe in
/-- The witness layout's own center is the fixture's contested cell. -/
theorem witnessData_center : witnessData.center = Tile.Construction.Seed.Competition.center :=
  layoutData_center_eq _ _ witnessData_anchor

open Tile.Gadgets.CounterProbe in
/-- The witness layout's own pre-center tip is the fixture's arrived north
tip, so the common-carrier coordinate map is inhabited and not vacuous. -/
theorem witnessData_tip : witnessData.tip = Tile.Construction.Seed.Competition.tipPosition .north :=
  layoutData_tip_eq _ witnessData_anchor

end Tile.Construction.Seed.OrientedProbeLedger
