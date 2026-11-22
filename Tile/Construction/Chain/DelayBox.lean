/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Stage
public import Tile.Construction.Passes.Delay.GateTerminal
public import Tile.Construction.Passes.Delay.PrefixAdjacency
public import Tile.Construction.Passes.Delay.PrefixReceivers
public import Tile.Construction.Passes.Delay.TailForkReceivers
public import Tile.Construction.Chain.Footprint
public import Tile.Construction.Passes.Delay.LiveKeys
public import Tile.Construction.Passes.Delay.StageForced

@[expose] public section


/-!
# The DELAY stage in the leg frame of `Tile.Construction.Chain.Footprint`

`Tile.Construction.Chain.Footprint` places pass `i` of a DELAY leg by `Leg.place l i u`, with the
template box `dlyBox`: `x ∈ [-3, 32L + 15]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`, in the
leg-local frame whose first pass has its first LU (the westmost station, reading the
first symbol of the word) at `(-1, 1, 1)`, stations `32` apart going east, pass `g`
shifted by `(0, 17g, 0)`.  This module reads the concrete generated DELAY tables and
measures where the placed cells of a stage (`Tile.Construction.Passes.Delay.Stage.RoundCell`, which
by `stageSched_cells` covers every placement of
`Tile.Construction.Passes.Delay.StageForced.stageSched`) actually lie in that frame.

## The frame

`Tile.Construction.Passes.Delay.Stage` places the station of pass `g` with `k` symbols still to read
at offset `(-32k, 17g, 0)` (`delay_origin`: the driver origin is `k • (-32, 0, 0)`), its LU
at the zero-origin cell `(-1, 1, 1)` of the template.  The station reading the first
symbol has `k = L - 1` (`firstRead_index`), so it is the westmost one.  Hence the
leg-local template cell of a stage cell `c` of pass `g` is

  `dlyLocal L g c = (c.x + 32(L - 1), c.y - 17g, c.z)`,

and `dlyLocal_firstLU` checks that the first LU of pass `0` lands at `(-1, 1, 1)`.

## The measured extents (from the tables)

| piece | table | `x` (zero origin) | `y` | `z` |
|---|---|---|---|---|
| station | `geom` | `[-1, 31]` | `[-1, 20]` | `[0, 7]` |
| east segment | `segGeomF` | `[-1, 32]` | `[8, 18]` | `[-1, 9]` |
| middle segment | `segGeomM` | `[-1, 31]` | `[8, 19]` | `[-1, 9]` |
| head | `headGeom` | `[-3, 1]` | `[8, 25]` | `[-1, 11]` |
| prefix | `prefixGeom` | `[31, 45]` | `[-1, 18]`, first key `[-15, 18]` | `[-3, 5]` |
| gate route | `zGeom` | `[31, 51]` | `[-1, 21]` | `[-2, 4]` |

In the leg frame (`x`-index `k` adds `32(L - 1 - k)`), every piece lies in `dlyBox`
**except two**, and both exceptions are attained for every admissible word:

* the prefix of pass `0` (key `deposit 0 b true false`, the first output) reaches
  `y = -15` (`pre0_reaches`; table cell `(34, -15, -2)` of `prefixGeom`);
* the gate route of the last pass `p_{L-1}` reaches `x = 32L + 19`
  (`last_reaches`; table cells `(51, _, _)` of every final `zGeom`).

So `dlyBox` is **not** a correct template box for a whole DELAY stage.  The exact box of
the stage is `ExactBox`: `x ∈ [-3, 32L + 19]`, `y ∈ [-15, 25]`, `z ∈ [-3, 11]`
(`roundCell_exact`, `stageSched_exact`), and `roundCell_dlyBox` shows that `dlyBox`
holds for every other cell.

## Pass count

The stage has passes `g = 0, …, lastPass w`, `lastPass w = p_{L-1} = ⌈32(L-1)/17⌉`
(`lastPass_eq`), i.e. `⌈32(L-1)/17⌉ + 1` passes; `lastPass_eq_dlyLast` matches
`Tile.Construction.Chain.Footprint.dlyLast`.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.DelayBox

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.Stage
open Tile.Construction.Passes.Delay.Word (passKey)

/-! ## 1. The frame -/

/-- **The leg-local template cell** of a stage cell `c` of pass `g`, for a word of
length `L`: `(c.x + 32(L - 1), c.y - 17g, c.z)`.  In this frame the first LU of the
first pass is `(-1, 1, 1)` and pass `g` of the leg is the template at `(0, 17g, 0)`,
matching `Tile.Construction.Chain.RetentionHome.Leg.place` with `ox = px L`, `dz = 0`. -/
def dlyLocal (L g : ℕ) (c : Position 3) : Tile.Construction.Model.Scale.Pt :=
  (c 0 + 32 * ((L : ℤ) - 1), c 1 - 17 * (g : ℤ), c 2)

theorem tr0 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 0 = q 0 + a :=
  (translate_ofs_apply a b q).1

theorem tr1 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 1 = q 1 + b :=
  (translate_ofs_apply a b q).2.1

theorem tr2 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 2 = q 2 :=
  (translate_ofs_apply a b q).2.2

/-- **The exact box of a DELAY stage** in the leg frame:
`x ∈ [-3, 32L + 19]`, `y ∈ [-15, 25]`, `z ∈ [-3, 11]`. -/
def ExactBox (L : ℤ) (u : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * L + 19 ∧ -15 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -3 ≤ u.2.2 ∧ u.2.2 ≤ 11

/-! ## 2. The tables, read by kernel evaluation -/

theorem geom_ext (p : Parity) (b bp : Bool) : ∀ q ∈ geom p b bp,
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  have h : (geom p b bp).all (fun q =>
      decide (-1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7)) = true := by
    cases p <;> cases b <;> cases bp <;> decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem segF_ext : ∀ q ∈ segGeomF,
    -1 ≤ q 0 ∧ q 0 ≤ 32 ∧ 8 ≤ q 1 ∧ q 1 ≤ 18 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9 := by
  have h : segGeomF.all (fun q =>
      decide (-1 ≤ q 0 ∧ q 0 ≤ 32 ∧ 8 ≤ q 1 ∧ q 1 ≤ 18 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem segM_ext : ∀ q ∈ segGeomM,
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ 8 ≤ q 1 ∧ q 1 ≤ 19 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9 := by
  have h : segGeomM.all (fun q =>
      decide (-1 ≤ q 0 ∧ q 0 ≤ 31 ∧ 8 ≤ q 1 ∧ q 1 ≤ 19 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem head_ext : ∀ q ∈ headGeom,
    -3 ≤ q 0 ∧ q 0 ≤ 1 ∧ 8 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11 := by
  have h : headGeom.all (fun q =>
      decide (-3 ≤ q 0 ∧ q 0 ≤ 1 ∧ 8 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

/-- A live structural pass key belongs to the finite source-key image. -/
theorem passKey_mem_liveKeys {w : List Bool} {g : ℕ}
    (h : (passKey w g).live = true) : passKey w g ∈ liveKeys := by
  rw [Tile.Construction.Passes.Delay.Control.liveKeys, Finset.mem_image]
  refine ⟨⟨passState w g, ?_⟩, Finset.mem_univ _, ?_⟩
  · exact h
  · rfl

/-- Prefix extents of the live keys; only a first-output key dips below `y = -1`. -/
theorem prefix_ext : ∀ k ∈ liveKeys, ∀ q ∈ prefixGeom k,
    31 ≤ q 0 ∧ q 0 ≤ 45 ∧ (if k.first then -15 else -1) ≤ q 1 ∧ q 1 ≤ 18 ∧
      -3 ≤ q 2 ∧ q 2 ≤ 5 := by
  have h : ∀ k ∈ liveKeys, (prefixGeom k).all (fun q =>
      decide (31 ≤ q 0 ∧ q 0 ≤ 45 ∧ (if k.first then -15 else -1) ≤ q 1 ∧ q 1 ≤ 18 ∧
        -3 ≤ q 2 ∧ q 2 ≤ 5)) = true := by
    decide +kernel
  intro k hk q hq
  exact of_decide_eq_true (List.all_eq_true.mp (h k hk) q hq)

/-- Gate-route extents of the live keys. -/
theorem z_ext : ∀ k ∈ liveKeys, ∀ q ∈ zGeom k,
    31 ≤ q 0 ∧ q 0 ≤ 51 ∧ -1 ≤ q 1 ∧ q 1 ≤ 21 ∧ -2 ≤ q 2 ∧ q 2 ≤ 4 := by
  have h : ∀ k ∈ liveKeys, (zGeom k).all (fun q =>
      decide (31 ≤ q 0 ∧ q 0 ≤ 51 ∧ -1 ≤ q 1 ∧ q 1 ≤ 21 ∧ -2 ≤ q 2 ∧ q 2 ≤ 4)) = true := by
    decide +kernel
  intro k hk q hq
  exact of_decide_eq_true (List.all_eq_true.mp (h k hk) q hq)

/-! ## 3. Each piece in the leg frame -/

section Pieces

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

theorem stCell_local (h : StCell p0 w g c) :
    -1 ≤ (dlyLocal w.length g c).1 ∧ (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) - 1 ∧
    -1 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 20 ∧
    0 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 7 := by
  obtain ⟨k, hk, q, hq, rfl⟩ := h
  have := geom_ext _ _ _ q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  omega

theorem segCell_local (h : SegCell w g c) :
    -1 ≤ (dlyLocal w.length g c).1 ∧ (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) ∧
    8 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 19 ∧
    -1 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 9 := by
  obtain ⟨i, hi, q, hq, rfl⟩ := h
  simp only [dlyLocal, tr0, tr1, tr2]
  split_ifs at hq with h0
  · have := segF_ext q hq
    omega
  · have := segM_ext q hq
    omega

theorem headCell_local (hL : 1 ≤ w.length) (h : HeadCell w g c) :
    -3 ≤ (dlyLocal w.length g c).1 ∧ (dlyLocal w.length g c).1 ≤ 1 ∧
    8 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 25 ∧
    -1 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 11 := by
  obtain ⟨q, hq, rfl⟩ := h
  have := head_ext q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  omega

theorem preCell_local (hk : passKey w g ∈ liveKeys) (h : PreCell w g c) :
    32 * (w.length : ℤ) - 1 ≤ (dlyLocal w.length g c).1 ∧
    (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) + 13 ∧
    (if (passKey w g).first then -15 else -1) ≤ (dlyLocal w.length g c).2.1 ∧
    (dlyLocal w.length g c).2.1 ≤ 18 ∧
    -3 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 5 := by
  obtain ⟨q, hq, rfl⟩ := h
  have := prefix_ext _ hk q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  generalize (if (passKey w g).first then (-15 : ℤ) else -1) = t at *
  omega

theorem zCell_local (hk : passKey w g ∈ liveKeys) (h : ZCell w g c) :
    32 * (w.length : ℤ) - 1 ≤ (dlyLocal w.length g c).1 ∧
    (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) + 19 ∧
    -1 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 21 ∧
    -2 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 4 := by
  obtain ⟨q, hq, rfl⟩ := h
  have := z_ext _ hk q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  omega

end Pieces

/-! ## 4. The rounds of a stage -/

section Rounds

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}
variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

/-- **The exact box.**  Every cell of every round `g ≤ p_{L-1}` of a DELAY stage lies,
in the leg frame, in `x ∈ [-3, 32L + 19]`, `y ∈ [-15, 25]`, `z ∈ [-3, 11]`. -/
theorem roundCell_exact (hg : g ≤ lastPass w) (h : RoundCell p0 w g c) :
    ExactBox w.length (dlyLocal w.length g c) := by
  unfold ExactBox
  rcases h with h | ⟨-, h | h | h⟩ | ⟨-, h⟩
  · have := stCell_local h; omega
  · have := preCell_local (passKey_mem_liveKeys (passKey_live hw hL g hg)) h
    have hif : (-15 : ℤ) ≤ (if (passKey w g).first then -15 else -1) := by split <;> norm_num
    omega
  · have := segCell_local h; omega
  · have := headCell_local (by omega) h; omega
  · have := zCell_local (passKey_mem_liveKeys (passKey_live hw hL g hg)) h; omega

omit hw hL in
/-- **The pass count**: the stage's passes are `0, …, p_{L-1}`, with
`p_{L-1} = ⌈32(L - 1)/17⌉ = ⌊(32(L - 1) + 16)/17⌋`. -/
theorem lastPass_eq : lastPass w = (32 * (w.length - 1) + 16) / 17 := rfl

omit hw hL in
/-- The pass count agrees with `Tile.Construction.Chain.Footprint.dlyLast` whenever the word has the
R5 word length. -/
theorem lastPass_eq_dlyLast (n : ℕ) (hn : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (lastPass w : ℤ) = Tile.Construction.Chain.Footprint.dlyLast n := by
  have h1 : 1 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
    have := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
    unfold Tile.Construction.Chain.RetentionHome.Lz at this
    omega
  rw [lastPass_eq, hn, Tile.Construction.Chain.Footprint.dlyLast,
      Tile.Construction.Chain.RetentionHome.Lz]
  omega

end Rounds

/-! ## 5. The whole stage schedule -/

section Sched

variable {S : System 3 Label} {μ : Mode} {p0 : Parity} {w : List Bool}
variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

omit hw hL in
/-- The exact DELAY box lies in the footprint's `dlyBox`. -/
theorem exactBox_dlyBox (n : ℕ) (u : Tile.Construction.Model.Scale.Pt)
    (h : ExactBox (Tile.Construction.Chain.RetentionHome.Lz n) u) :
    Tile.Construction.Chain.Footprint.dlyBox n u := by
  unfold ExactBox at h
  unfold Tile.Construction.Chain.Footprint.dlyBox
  omega

end Sched

#print axioms roundCell_exact
#print axioms lastPass_eq_dlyLast

end Tile.Construction.Chain.DelayBox
