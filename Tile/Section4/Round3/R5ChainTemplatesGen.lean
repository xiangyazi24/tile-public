/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainTdnBox
public import Tile.Section4.Round3.R5ChainDelayBox
public import Tile.Section4.Round3.R5ChainTravelBox
public import Tile.Section4.Round3.R5ServiceModel

@[expose] public section


/-!
# The chain templates from the generator schedules

`R5ChainFootprint.ChainTemplates n` carries the local cells of each chain-leg pass and
their template box as a field.  This module builds the templates from the generator
schedules, so the box is proved from the tables instead of assumed, and joins the
generator frames to the leg placement `RetentionR5Home.Leg.place`.

## The frame join

Pass `i` of chain leg `l`, in block `b` turned by `s` quarter turns, puts a leg-local
cell `v` at `legFrame n b s l i v = place n b s (l.leg.place i v)`.  This map is a rigid
motion (`legFrame_eq`): the image `legBase` of the local origin plus the local vector
turned by `j + s` quarter turns, `j = l.leg.j`.  A generator runs in its own frame from a
driver origin `u` (TDN.k: the base `u` of `fullSched`, where the station with no symbol
left sits; TRAVEL and DELAY: the lattice origin).  Its placements are carried into the
block by `orient base r u q = base + rot_r (q - u)`, the rigid motion taking `u` to
`base`.  The frame equations say that this carriage is `legFrame` of the leg-local cell:

* `tdn_frame`: `legFrame (legLocal w u q) = orient (tdnBase w) (j + s) u q`, with
  `tdnBase w = legFrame (32|w|, 0, 0)`, the image of the driver origin;
* `travel_frame`: the same with `trvBase L = legFrame (32(L-1), 0, 0)` and `u = 0`;
* `dly_frame`: for a DELAY leg (`dz = 0`), pass `g` of the one stage run satisfies
  `legFrame g (dlyLocal L g c) = orient (dlyBase L) (j + s) 0 c`, with `dlyBase L`
  **independent of `g`**: the whole stage is one rigid motion
  (`dly_base_const`: pass `g`'s `+17g` row offset cancels the table's `-17g`).

When `j + s ≡ 0 (mod 4)` the carriage is a translation (`orient_of_mod`).  The frames
are mutually inverse to the placements (`legLocal_tdnPos`, `tdnPos_legLocal`, and the
TRAVEL and DELAY analogues), and translating base and cell together does not change the
TDN leg-local cell (`legLocal_translate`).  The first LU of each generator lands on
`legFrame (-1, 1, 1)` (`tdn_firstLU_frame`, `travel_firstLU_frame`,
`dly_firstLU_frame`), the leg-frame convention of `R5ChainFootprint`.

## The templates

The 24 legs of `chainLegs n` are tagged with their generator kind (`chainRoles`):
OUT, LIFT, TRAVEL, DELAY, TDM, TDN.  `kindCells` gives the leg-local cells of a pass of
each kind:

* TDN: every cell of every `TDN.(j+1)` pass `fullSched j S p b w u` with `|w| + 1 = L`,
  in `R5ChainTdnBox.legLocal` (a union over `j`, parity, bit and word);
* TRAVEL: every cell of `travelDriver p` over a row of `L` symbols, in
  `R5ChainTravelBox.legLocal`, together with the keyed return route (a parameter);
* DELAY: the round-`g` cells `RoundCell p0 w g` of an admissible word of length `L`,
  in `dlyLocal`; `delay_sched_cover` shows every placement of `stageSched` is one;
* OUT, LIFT, TDM and the TRAVEL keyed return route: not yet Lean tables; each is a
  field of `GenBoxes n` (cells and their box), so the sibling box lemmas plug in.

`genTemplates n G : ChainTemplates n` has `box` proved from `tdnk_fullSched_stdBox`,
`travel_pass_stdBox`, `roundCell_exact` and the `GenBoxes` fields.  The join theorems
`tdn_join`, `travel_join`, `delay_join` put every carried generator placement into
`chainCells n (genTemplates n G) b`.

## The `core` of `R5Writers`

`R5ServiceModel.R5Writers.core : Macro → Set Cell` must lie in its block (`core_home`),
so it is the in-block part of the chain footprint, `chainCore n tpl c` (not `chainCells`
itself: `chainCells` also holds the crossing cells beyond the block face).
`chainCore_home` and `chainCore_not_strip` have exactly the field shapes.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTemplatesGen

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3 Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.RetentionR5Home (Lz Leg vec)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.U4

/-! ## 1. Rotations are linear -/

theorem rot1_add (a b : Pt) : rot1 (a + b) = rot1 a + rot1 b := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [rot1] <;> ring

theorem rot1_iterate_add (k : ℕ) (a b : Pt) : rot1^[k] (a + b) = rot1^[k] a + rot1^[k] b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, rot1_add, ih]

theorem rot_add (a b : Pt) (j : ℕ) : rot (a + b) j = rot a j + rot b j :=
  rot1_iterate_add _ a b

theorem rot1_four : rot1^[4] = id := by
  funext p
  obtain ⟨x, y, z⟩ := p
  show rot1 (rot1 (rot1 (rot1 (x, y, z)))) = (x, y, z)
  simp [rot1]

theorem rot1_iterate_mod (m : ℕ) (p : Pt) : rot1^[m] p = rot1^[m % 4] p := by
  conv_lhs => rw [← Nat.div_add_mod m 4]
  rw [Function.iterate_add_apply, Function.iterate_mul, rot1_four, Function.iterate_id]
  rfl

/-- Turning by `j` then by `s` quarter turns is turning by `j + s`. -/
theorem rot_rot (v : Pt) (j s : ℕ) : rot (rot v j) s = rot v (j + s) := by
  unfold rot
  rw [← Function.iterate_add_apply, rot1_iterate_mod (s % 4 + j % 4)]
  have h : (s % 4 + j % 4) % 4 = (j + s) % 4 := by omega
  rw [h]

theorem rot_of_mod (v : Pt) {r : ℕ} (hr : r % 4 = 0) : rot v r = v := by
  unfold rot; rw [hr]; rfl

theorem vec_add (a b : Pt) : vec (a + b) = vec a + vec b := by
  funext k; fin_cases k <;> simp [RetentionR5Home.vec]

/-- A position as a lattice point. -/
def toPt (q : Position 3) : Pt := (q 0, q 1, q 2)

theorem vec_toPt (q : Position 3) : vec (toPt q) = q := by
  funext k; fin_cases k <;> rfl

theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (w x : Pt) :
    RetentionR5Home.place n b s (w + x) = RetentionR5Home.place n b s w + vec (rot x s) := by
  funext k
  simp only [RetentionR5Home.place, rot_add, vec_add, Pi.add_apply]
  ring

/-- A leg placement is its image of the local origin plus the turned local vector. -/
theorem leg_place_eq (l : Leg) (i : ℤ) (v : Pt) : l.place i v = l.place i 0 + rot v l.j := by
  have h : ((l.ox + v.1, l.y + 17 * i + v.2.1, l.z + l.dz * i + v.2.2) : Pt) =
      ((l.ox + (0 : Pt).1, l.y + 17 * i + (0 : Pt).2.1, l.z + l.dz * i + (0 : Pt).2.2) : Pt) +
        v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  unfold RetentionR5Home.Leg.place
  dsimp only
  rw [h, rot_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [add_assoc]

/-- Pass `i` of a leg is pass `0` shifted by `(0, 17i, dz·i)`. -/
theorem leg_place_shift (l : Leg) (i x y z : ℤ) :
    l.place i (x, y, z) = l.place 0 (x, y + 17 * i, z + l.dz * i) := by
  have h : ((l.ox + x, l.y + 17 * i + y, l.z + l.dz * i + z) : Pt) =
      (l.ox + x, l.y + 17 * 0 + (y + 17 * i), l.z + l.dz * 0 + (z + l.dz * i)) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  unfold RetentionR5Home.Leg.place
  dsimp only
  rw [h]

/-! ## 2. The leg frame of a block -/

/-- **The leg frame**: pass `i` of chain leg `l` of block `b`, turned by `s` quarter turns,
puts its leg-local cell `v` at `place n b s (l.leg.place i v)`. -/
def legFrame (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ) (v : Pt) : Position 3 :=
  RetentionR5Home.place n b s (l.leg.place i v)

/-- **The schedule base of pass `i`**: the image of the leg-local origin, from the
`ScaleR5` closed forms of the leg data (`chain0/1/3`). -/
def legBase (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ) : Position 3 :=
  legFrame n b s l i 0

/-- **The leg frame is a rigid motion**: base plus the local vector turned by `j + s`. -/
theorem legFrame_eq (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ) (v : Pt) :
    legFrame n b s l i v = legBase n b s l i + vec (rot v (l.leg.j + s)) := by
  unfold legBase legFrame
  rw [leg_place_eq l.leg i v, place_add, rot_rot]

theorem legFrame_add (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg) (i : ℤ) (A B : Pt) :
    legFrame n b s l i (A + B) = legFrame n b s l i A + vec (rot B (l.leg.j + s)) := by
  rw [legFrame_eq, legFrame_eq n b s l i A, rot_add, vec_add, add_assoc]

/-- **The carriage of a generator placement**: the rigid motion turning by `r` quarter
turns and taking the driver origin `u` to `base`. -/
def orient (base : Position 3) (r : ℕ) (u q : Position 3) : Position 3 :=
  base + vec (rot (toPt (q - u)) r)

/-- Unturned (`r ≡ 0 mod 4`), the carriage is the translation by `base - u`. -/
theorem orient_of_mod (base : Position 3) {r : ℕ} (hr : r % 4 = 0) (u q : Position 3) :
    orient base r u q = Position.translate (base - u) q := by
  unfold orient
  rw [rot_of_mod _ hr, vec_toPt]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Position.translate_apply]
  ring

/-! ## 3. The frame equations, per generator kind -/

section Frames

variable (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg)

/-! ### TDN.k -/

/-- The driver origin of a `TDN.k` pass over `b :: w`: leg-local `(32|w|, 0, 0)`. -/
def tdnBase (i : ℤ) (w : List Bool) : Position 3 := legFrame n b s l i ((32 : ℤ) * w.length, 0, 0)

theorem tdn_legLocal_eq (w : List Bool) (u q : Position 3) :
    R5ChainTdnBox.legLocal w u q = ((32 : ℤ) * w.length, 0, 0) + toPt (q - u) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [R5ChainTdnBox.legLocal, toPt] <;> ring

/-- **The TDN frame equation**: the carried placement at `q` of the pass at base `u` is
the leg-frame image of its leg-local cell. -/
theorem tdn_frame (i : ℤ) (w : List Bool) (u q : Position 3) :
    legFrame n b s l i (R5ChainTdnBox.legLocal w u q) =
      orient (tdnBase n b s l i w) (l.leg.j + s) u q := by
  rw [tdn_legLocal_eq, legFrame_add]; rfl

/-- The generator position of the leg-local cell `v` of a TDN pass at base `u`. -/
def tdnPos (w : List Bool) (u : Position 3) (v : Pt) : Position 3 :=
  u + vec (v - ((32 : ℤ) * w.length, 0, 0))

omit n b s l in
theorem legLocal_tdnPos (w : List Bool) (u : Position 3) (v : Pt) :
    R5ChainTdnBox.legLocal w u (tdnPos w u v) = v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [R5ChainTdnBox.legLocal, tdnPos, RetentionR5Home.vec]

omit n b s l in
theorem tdnPos_legLocal (w : List Bool) (u q : Position 3) :
    tdnPos w u (R5ChainTdnBox.legLocal w u q) = q := by
  funext k; fin_cases k <;> simp [R5ChainTdnBox.legLocal, tdnPos, RetentionR5Home.vec]

omit n b s l in
/-- Translating the base and the cell together leaves the leg-local cell unchanged. -/
theorem legLocal_translate (w : List Bool) (t u q : Position 3) :
    R5ChainTdnBox.legLocal w (Position.translate t u) (Position.translate t q) =
      R5ChainTdnBox.legLocal w u q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [R5ChainTdnBox.legLocal]

/-- The first LU of a TDN pass is carried to `legFrame (-1, 1, 1)`. -/
theorem tdn_firstLU_frame (i : ℤ) (w : List Bool) (u : Position 3) :
    orient (tdnBase n b s l i w) (l.leg.j + s) u
        (PassDriverTdnKPass.cAt u (PassDriverTdnKPass.slot ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) w.length)) =
      legFrame n b s l i (-1, 1, 1) := by
  rw [← tdn_frame, R5ChainTdnBox.legLocal_firstLU]

/-! ### TRAVEL -/

/-- The driver origin (lattice origin) of a TRAVEL pass of `L` symbols:
leg-local `(32(L-1), 0, 0)`. -/
def trvBase (i : ℤ) (L : ℕ) : Position 3 := legFrame n b s l i (32 * ((L : ℤ) - 1), 0, 0)

theorem trv_legLocal_eq (L : ℕ) (q : Position 3) :
    R5ChainTravelBox.legLocal L q = (32 * ((L : ℤ) - 1), 0, 0) + toPt (q - 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [R5ChainTravelBox.legLocal, toPt] <;> ring

/-- **The TRAVEL frame equation.** -/
theorem travel_frame (i : ℤ) (L : ℕ) (q : Position 3) :
    legFrame n b s l i (R5ChainTravelBox.legLocal L q) =
      orient (trvBase n b s l i L) (l.leg.j + s) 0 q := by
  rw [trv_legLocal_eq, legFrame_add]; rfl

/-- The generator position of the leg-local cell `v` of a TRAVEL pass of `L` symbols. -/
def trvPos (L : ℕ) (v : Pt) : Position 3 := vec (v - (32 * ((L : ℤ) - 1), 0, 0))

omit n b s l in
theorem legLocal_trvPos (L : ℕ) (v : Pt) : R5ChainTravelBox.legLocal L (trvPos L v) = v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [R5ChainTravelBox.legLocal, trvPos, RetentionR5Home.vec]

omit n b s l in
theorem trvPos_legLocal (L : ℕ) (q : Position 3) : trvPos L (R5ChainTravelBox.legLocal L q) = q := by
  funext k; fin_cases k <;> simp [R5ChainTravelBox.legLocal, trvPos, RetentionR5Home.vec]

/-- The first LU of a TRAVEL pass is carried to `legFrame (-1, 1, 1)`. -/
theorem travel_firstLU_frame (i : ℤ) (p : PassDriverTravel.Parity) (st : Fin TravelV2Gen.NS)
    (bb : Bool) (w : List Bool) :
    orient (trvBase n b s l i (bb :: w).length) (l.leg.j + s) 0
        (Position.translate ((PassDriverTravel.travelDriver p).origin w.length)
          ((PassDriverTravel.travelDriver p).first st bb).1) =
      legFrame n b s l i (-1, 1, 1) := by
  rw [← travel_frame, R5ChainTravelBox.firstLU_legLocal]

/-! ### DELAY -/

/-- The driver origin of a DELAY stage over a word of length `L`, independent of the
pass: leg-local `(32(L-1), 0, 0)` of pass `0`. -/
def dlyBase (L : ℕ) : Position 3 := legFrame n b s l 0 (32 * ((L : ℤ) - 1), 0, 0)

omit n b s l in
theorem dly_legLocal_eq (L g : ℕ) (c : Position 3) :
    R5ChainDelayBox.dlyLocal L g c = (32 * ((L : ℤ) - 1), -17 * (g : ℤ), 0) + toPt (c - 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [R5ChainDelayBox.dlyLocal, toPt] <;> ring

/-- On a leg with `dz = 0`, pass `g`'s image of `(a, -17g, 0)` is pass `0`'s of `(a, 0, 0)`. -/
theorem dly_base_const (hdz : l.leg.dz = 0) (a g : ℤ) :
    legFrame n b s l g (a, -17 * g, 0) = legFrame n b s l 0 (a, 0, 0) := by
  unfold legFrame
  rw [leg_place_shift l.leg g a (-17 * g) 0, hdz]
  have h : ((a, -17 * g + 17 * g, 0 + 0 * g) : Pt) = (a, 0, 0) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  rw [h]

/-- **The DELAY frame equation**: every pass `g` of the stage is carried by the same
rigid motion, with base `dlyBase L`. -/
theorem dly_frame (hdz : l.leg.dz = 0) (L g : ℕ) (c : Position 3) :
    legFrame n b s l g (R5ChainDelayBox.dlyLocal L g c) =
      orient (dlyBase n b s l L) (l.leg.j + s) 0 c := by
  rw [dly_legLocal_eq, legFrame_add, dly_base_const n b s l hdz]; rfl

/-- The generator position of the leg-local cell `v` of pass `g` of a DELAY stage. -/
def dlyPos (L g : ℕ) (v : Pt) : Position 3 := vec (v - (32 * ((L : ℤ) - 1), -17 * (g : ℤ), 0))

omit n b s l in
theorem dlyLocal_dlyPos (L g : ℕ) (v : Pt) : R5ChainDelayBox.dlyLocal L g (dlyPos L g v) = v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [R5ChainDelayBox.dlyLocal, dlyPos, RetentionR5Home.vec]

omit n b s l in
theorem dlyPos_dlyLocal (L g : ℕ) (c : Position 3) :
    dlyPos L g (R5ChainDelayBox.dlyLocal L g c) = c := by
  funext k; fin_cases k <;> simp [R5ChainDelayBox.dlyLocal, dlyPos, RetentionR5Home.vec]

/-- The first LU of the first pass of a DELAY stage is carried to `legFrame 0 (-1, 1, 1)`. -/
theorem dly_firstLU_frame (hdz : l.leg.dz = 0) (L : ℕ) (hL : 1 ≤ L) :
    orient (dlyBase n b s l L) (l.leg.j + s) 0
        (Position.translate
          (PassDriverDelayStage.ofs (-32 * ((L - 1 : ℕ) : ℤ)) (17 * ((0 : ℕ) : ℤ)))
          (Tile.Checker.TreeStock.pos (-1) 1 1)) =
      legFrame n b s l 0 (-1, 1, 1) := by
  have h := dly_frame n b s l hdz L 0
    (Position.translate (PassDriverDelayStage.ofs (-32 * ((L - 1 : ℕ) : ℤ)) (17 * ((0 : ℕ) : ℤ)))
      (Tile.Checker.TreeStock.pos (-1) 1 1))
  rw [R5ChainDelayBox.dlyLocal_firstLU L hL] at h
  exact h.symm

end Frames

/-! ## 4. The generator cells of each kind -/

/-- **TDN cells**: every leg-local cell of every `TDN.(j+1)` pass over a word of
`L - 1` symbols after the first (any `j`, parity, bit, base). -/
def tdnCells (n : ℕ) : Set Pt :=
  {v | ∃ (j : Fin 12) (S : System 3 PassDriverTDNPieceGenerated.Label) (p bb : Bool)
    (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
      ∃ pl ∈ PassDriverTdnKPass.fullSched j S p bb w u, v = R5ChainTdnBox.legLocal w u pl.position}

/-- **TRAVEL station cells**: every leg-local cell of a TRAVEL pass over a row of `L`
symbols (any parity, start state). -/
def travelCells (n : ℕ) : Set Pt :=
  {v | ∃ (S : System 3 PassDriverTravel.Label) (p : PassDriverTravel.Parity)
    (st : Fin TravelV2Gen.NS) (w : List Bool), (w.length : ℤ) = Lz n ∧
      ∃ pl ∈ (PassDriverTravel.travelDriver p).passSchedule S st w,
        v = R5ChainTravelBox.legLocal w.length pl.position}

/-- **DELAY cells of pass `i`**: the round-`i` cells of an admissible word of length `L`
(first symbol `1`, at least two symbols), in the leg frame. -/
def delayCells (n : ℕ) (i : ℤ) : Set Pt :=
  {v | ∃ (p0 : DelayStructuralControl.Parity) (w : List Bool) (g : ℕ), w.head? = some true ∧
    2 ≤ w.length ∧ (w.length : ℤ) = Lz n ∧ (g : ℤ) = i ∧ g ≤ PassDriverDelayStage.lastPass w ∧
      ∃ c, PassDriverDelayStage.RoundCell p0 w g c ∧ v = R5ChainDelayBox.dlyLocal w.length g c}

theorem tdnCells_box (n : ℕ) : ∀ v ∈ tdnCells n, stdBox n v := by
  rintro v ⟨j, S, p, bb, w, u, hw, pl, hpl, rfl⟩
  exact R5ChainTdnBox.tdnk_fullSched_stdBox n j S p bb w u hw pl hpl

theorem travelCells_box (n : ℕ) : ∀ v ∈ travelCells n, stdBox n v := by
  rintro v ⟨S, p, st, w, hw, pl, hpl, rfl⟩
  exact R5ChainTravelBox.travel_pass_stdBox n S p st w hw pl hpl

theorem delayCells_box (n : ℕ) (i : ℤ) : ∀ v ∈ delayCells n i, dlyBox n v := by
  rintro v ⟨p0, w, g, hw, hL, hn, -, hg, c, hc, rfl⟩
  have h := R5ChainDelayBox.roundCell_exact hw hL hg hc
  rw [hn] at h
  exact R5ChainDelayBox.exactBox_dlyBox n _ h

/-- The first LU `(-1, 1, 1)` is a TDN cell (non-vacuity), for any system and word of
the R5 length. -/
theorem tdnCells_firstLU (n : ℕ) (j : Fin 12) (S : System 3 PassDriverTDNPieceGenerated.Label)
    (p bb : Bool) (w : List Bool) (u : Position 3) (hw : (w.length : ℤ) + 1 = Lz n) :
    ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) ∈ tdnCells n := by
  obtain ⟨pl, hpl, hpos⟩ := R5ChainTdnBox.firstLU_mem j S p bb w u
  exact ⟨j, S, p, bb, w, u, hw, pl, hpl, by rw [hpos, R5ChainTdnBox.legLocal_firstLU]⟩

/-- **Every placement of a DELAY stage is a DELAY cell** of some pass `g ≤ p_{L-1}`. -/
theorem delay_sched_cover (n : ℕ) {S : System 3 DelayStructuralCore.Label}
    {μ : DelayStructuralControl.Mode} {p0 : DelayStructuralControl.Parity} {w : List Bool}
    (hw : w.head? = some true) (hL : 2 ≤ w.length) (hn : (w.length : ℤ) = Lz n) :
    ∀ pl ∈ PassDriverDelayStage.stageSched S μ p0 w, ∃ g ≤ PassDriverDelayStage.lastPass w,
      R5ChainDelayBox.dlyLocal w.length g pl.position ∈ delayCells n g := by
  intro pl hpl
  obtain ⟨g, hg, hc, -⟩ := R5ChainDelayBox.stageSched_exact hw hL pl hpl
  exact ⟨g, hg, p0, w, g, hw, hL, hn, rfl, hg, pl.position, hc, rfl⟩

/-! ## 5. The generator kinds of the chain legs -/

/-- The generator kind of a chain leg. -/
inductive GenKind
  | out
  | lift
  | travel
  | delay
  | tdm
  | tdn
  deriving DecidableEq

/-- The template box kind of a generator kind. -/
def GenKind.template : GenKind → Kind
  | .delay => .dly
  | _ => .std

/-- The kinds of chain 0: OUT, LIFT, stages 1-2, TDN. -/
def kinds0 : List GenKind := [.out, .lift, .travel, .travel, .tdn]

/-- The kinds of chain 1: OUT, LIFT, stage 1, DELAY, stages 2-3, TDN. -/
def kinds1 : List GenKind := [.out, .lift, .travel, .delay, .travel, .travel, .tdn]

/-- The kinds of chain 3: OUT, LIFT, stage 1, DELAY, stage 2, TDM, DELAY, stage 3, DELAY,
stages 4-5, TDN. -/
def kinds3 : List GenKind :=
  [.out, .lift, .travel, .delay, .travel, .tdm, .delay, .travel, .delay, .travel, .travel, .tdn]

/-- The 24 chain legs tagged with their generator kinds. -/
def chainRoles (n : ℕ) : List (ChainLeg × GenKind) :=
  (chain0 n).zip kinds0 ++ (chain1 n).zip kinds1 ++ (chain3 n).zip kinds3

/-- The tags cover exactly the chain legs. -/
theorem chainRoles_fst (n : ℕ) : (chainRoles n).map Prod.fst = chainLegs n := by
  simp [chainRoles, chainLegs, chain0, chain1, chain3, kinds0, kinds1, kinds3]

theorem roles_mem (n : ℕ) {l : ChainLeg} {k : GenKind} (h : (l, k) ∈ chainRoles n) :
    l ∈ chainLegs n := by
  rw [← chainRoles_fst]
  exact List.mem_map.mpr ⟨(l, k), h, rfl⟩

theorem roles_cover (n : ℕ) {l : ChainLeg} (h : l ∈ chainLegs n) :
    ∃ k, (l, k) ∈ chainRoles n := by
  rw [← chainRoles_fst] at h
  obtain ⟨⟨l', k⟩, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, hk⟩

/-- The template kind of every tagged leg is its generator kind's. -/
theorem roles_template (n : ℕ) : ∀ p ∈ chainRoles n, p.1.kind = p.2.template := by
  simp [chainRoles, chain0, chain1, chain3, kinds0, kinds1, kinds3, GenKind.template]

/-- A DELAY leg runs passes `0 … dlyLast` with no height step. -/
theorem roles_delay (n : ℕ) : ∀ p ∈ chainRoles n, p.2 = .delay →
    p.1.leg.lo = 0 ∧ p.1.leg.hi = dlyLast n ∧ p.1.leg.dz = 0 := by
  simp [chainRoles, chain0, chain1, chain3, kinds0, kinds1, kinds3]

/-! ## 6. The templates -/

/-- **The kinds whose tables are not yet in Lean**: the leg-local cells of the OUT, LIFT
and TDM passes and of the TRAVEL keyed return routes, each with its box. -/
structure GenBoxes (n : ℕ) where
  /-- OUT pass cells (pass index `i`). -/
  out : ℤ → Set Pt
  out_box : ∀ i u, u ∈ out i → stdBox n u
  /-- LIFT pass cells. -/
  lift : ℤ → Set Pt
  lift_box : ∀ i u, u ∈ lift i → stdBox n u
  /-- TDM pass cells. -/
  tdm : ℤ → Set Pt
  tdm_box : ∀ i u, u ∈ tdm i → stdBox n u
  /-- TRAVEL keyed return route cells (past the route head). -/
  trvRoute : ℤ → Set Pt
  trvRoute_box : ∀ i u, u ∈ trvRoute i → stdBox n u

variable {n : ℕ}

/-- The leg-local cells of pass `i` of a generator kind. -/
def kindCells (n : ℕ) (G : GenBoxes n) : GenKind → ℤ → Set Pt
  | .out => G.out
  | .lift => G.lift
  | .tdm => G.tdm
  | .travel => fun i => travelCells n ∪ G.trvRoute i
  | .tdn => fun _ => tdnCells n
  | .delay => delayCells n

theorem kindCells_box (G : GenBoxes n) :
    ∀ k i u, u ∈ kindCells n G k i → kindBox n k.template u := by
  intro k i u h
  cases k with
  | out => exact G.out_box i u h
  | lift => exact G.lift_box i u h
  | tdm => exact G.tdm_box i u h
  | tdn => exact tdnCells_box n u h
  | delay => exact delayCells_box n i u h
  | travel =>
    rcases h with h | h
    · exact travelCells_box n u h
    · exact G.trvRoute_box i u h

/-- **The chain templates from the generator schedules**; `box` is proved. -/
def genTemplates (n : ℕ) (G : GenBoxes n) : ChainTemplates n where
  cells l i := {u | ∃ k, (l, k) ∈ chainRoles n ∧ u ∈ kindCells n G k i}
  box l i u hu := by
    obtain ⟨k, hk, hu⟩ := hu
    rw [roles_template n (l, k) hk]
    exact kindCells_box G k i u hu

theorem mem_chainCells_of (G : GenBoxes n) (b : Position 3) {l : ChainLeg} {k : GenKind}
    (hl : (l, k) ∈ chainRoles n) {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi)
    (side : Fin 4) {v : Pt} (hv : v ∈ kindCells n G k i) :
    legFrame n b side l i v ∈ chainCells n (genTemplates n G) b :=
  ⟨side, l, roles_mem n hl, i, hlo, hhi, v, ⟨k, hl, hv⟩, rfl⟩

/-! ## 7. The join: carried generator placements are own-chain cells -/

/-- **TDN join**: pass `i` of a TDN leg, carried from base `u` to `tdnBase`, writes
own-chain cells. -/
theorem tdn_join (G : GenBoxes n) (b : Position 3) {l : ChainLeg}
    (hl : (l, .tdn) ∈ chainRoles n) {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi)
    (side : Fin 4) (j : Fin 12) (S : System 3 PassDriverTDNPieceGenerated.Label) (p bb : Bool)
    (w : List Bool) (u : Position 3) (hw : (w.length : ℤ) + 1 = Lz n)
    (pl : S.Placement) (hpl : pl ∈ PassDriverTdnKPass.fullSched j S p bb w u) :
    orient (tdnBase n b side l i w) (l.leg.j + side) u pl.position ∈
      chainCells n (genTemplates n G) b := by
  rw [← tdn_frame]
  exact mem_chainCells_of G b hl hlo hhi side ⟨j, S, p, bb, w, u, hw, pl, hpl, rfl⟩

/-- **TRAVEL join**: pass `i` of a TRAVEL leg, carried from the lattice origin to
`trvBase`, writes own-chain cells. -/
theorem travel_join (G : GenBoxes n) (b : Position 3) {l : ChainLeg}
    (hl : (l, .travel) ∈ chainRoles n) {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi)
    (side : Fin 4) (S : System 3 PassDriverTravel.Label) (p : PassDriverTravel.Parity)
    (st : Fin TravelV2Gen.NS) (w : List Bool) (hw : (w.length : ℤ) = Lz n)
    (pl : S.Placement) (hpl : pl ∈ (PassDriverTravel.travelDriver p).passSchedule S st w) :
    orient (trvBase n b side l i w.length) (l.leg.j + side) 0 pl.position ∈
      chainCells n (genTemplates n G) b := by
  rw [← travel_frame]
  exact mem_chainCells_of G b hl hlo hhi side
    (Set.mem_union_left _ ⟨S, p, st, w, hw, pl, hpl, rfl⟩)

/-- **DELAY join**: the whole DELAY stage, carried from the lattice origin to `dlyBase` by
one rigid motion, writes own-chain cells. -/
theorem delay_join (G : GenBoxes n) (b : Position 3) {l : ChainLeg}
    (hl : (l, .delay) ∈ chainRoles n) (side : Fin 4) {S : System 3 DelayStructuralCore.Label}
    {μ : DelayStructuralControl.Mode} {p0 : DelayStructuralControl.Parity} {w : List Bool}
    (hw : w.head? = some true) (hL : 2 ≤ w.length) (hn : (w.length : ℤ) = Lz n)
    (pl : S.Placement) (hpl : pl ∈ PassDriverDelayStage.stageSched S μ p0 w) :
    orient (dlyBase n b side l w.length) (l.leg.j + side) 0 pl.position ∈
      chainCells n (genTemplates n G) b := by
  obtain ⟨hlo, hhi, hdz⟩ : l.leg.lo = 0 ∧ l.leg.hi = dlyLast n ∧ l.leg.dz = 0 :=
    roles_delay n (l, .delay) hl rfl
  obtain ⟨g, hg, hv⟩ := delay_sched_cover n hw hL hn pl hpl
  have hlast : (PassDriverDelayStage.lastPass w : ℤ) = dlyLast n :=
    R5ChainDelayBox.lastPass_eq_dlyLast n (by unfold RetentionR5Home.Lz at hn; exact_mod_cast hn)
  rw [← dly_frame n b side l hdz w.length g]
  exact mem_chainCells_of G b hl (i := (g : ℤ)) (by omega) (by omega)
    side hv

/-! ## 8. The `core` of `R5Writers` -/

open Tile.Section4.Round3.R5ServiceInstallLayout (slice) in
/-- **The in-block own-chain cells of macro `c`**: the `R5Writers.core` candidate. -/
def chainCore (n : ℕ) (tpl : ChainTemplates n) (c : Position 2) : Set (Position 3) :=
  {p | p ∈ chainCells n tpl (slice.embed c) ∧
    blockIndex (ReprR5.blockScale n) p = slice.embed c}

open Tile.Section4.Round3.R5ServiceInstallLayout (slice) in
/-- **`core_home` for `chainCore`** (the field shape of `R5Writers.core_home`). -/
theorem chainCore_home (tpl : ChainTemplates n) :
    ∀ c p, p ∈ chainCore n tpl c → blockIndex (ReprR5.blockScale n) p = slice.embed c :=
  fun _ _ h => h.2

end Tile.Section4.Round3.R5ChainTemplatesGen

open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms legFrame_eq
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms orient_of_mod
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms tdn_frame
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms tdn_firstLU_frame
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms legLocal_tdnPos
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms tdnPos_legLocal
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms legLocal_translate
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms travel_frame
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms travel_firstLU_frame
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms legLocal_trvPos
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms trvPos_legLocal
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms dly_base_const
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms dly_frame
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms dly_firstLU_frame
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms dlyLocal_dlyPos
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms dlyPos_dlyLocal
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms tdnCells_box
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms travelCells_box
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms delayCells_box
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms tdnCells_firstLU
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms delay_sched_cover
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms chainRoles_fst
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms roles_template
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms roles_delay
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms genTemplates
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms tdn_join
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms travel_join
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms delay_join
open Tile.Section4.Round3.R5ChainTemplatesGen in
#print axioms chainCore_home
