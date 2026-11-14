/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverDelayStage
public import Tile.Section4.U4.DelayStructuralGateTerminal
public import Tile.Section4.U4.DelayStructuralPrefixAdjacency
public import Tile.Section4.U4.DelayStructuralPrefixReceivers
public import Tile.Section4.U4.DelayStructuralTailForkReceivers
public import Tile.Section4.Round3.R5ChainFootprint
public import Tile.Section4.U4.DelayStructuralLiveKeys
public import Tile.Section4.Round3.DelayStageForced

@[expose] public section


/-!
# The DELAY stage in the leg frame of `R5ChainFootprint`

`R5ChainFootprint` places pass `i` of a DELAY leg by `Leg.place l i u`, with the
template box `dlyBox`: `x ∈ [-3, 32L + 15]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`, in the
leg-local frame whose first pass has its first LU (the westmost station, reading the
first symbol of the word) at `(-1, 1, 1)`, stations `32` apart going east, pass `g`
shifted by `(0, 17g, 0)`.  This module reads the concrete generated DELAY tables and
measures where the placed cells of a stage (`PassDriverDelayStage.RoundCell`, which by
`stageSched_cells` covers every placement of `DelayStageForced.stageSched`) actually lie
in that frame.

## The frame

`PassDriverDelayStage` places the station of pass `g` with `k` symbols still to read at
offset `(-32k, 17g, 0)` (`delay_origin`: the driver origin is `k • (-32, 0, 0)`), its LU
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
`R5ChainFootprint.dlyLast`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainDelayBox

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.U4
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralInventory Tile.Section4.U4.DelayStructuralStageGeometry
open Tile.Section4.U4.DelayStructuralRouteGeometry
open Tile.Section4.U4.DelayStructuralSegmentGeometry
open Tile.Section4.Round3.PassDriverDelay Tile.Section4.Round3.PassDriverDelayStage
open Tile.Section4.U4.DelayStructuralWord (passKey)

/-! ## 1. The frame -/

/-- **The leg-local template cell** of a stage cell `c` of pass `g`, for a word of
length `L`: `(c.x + 32(L - 1), c.y - 17g, c.z)`.  In this frame the first LU of the
first pass is `(-1, 1, 1)` and pass `g` of the leg is the template at `(0, 17g, 0)`,
matching `RetentionR5Home.Leg.place` with `ox = px L`, `dz = 0`. -/
def dlyLocal (L g : ℕ) (c : Position 3) : ScaleR5.Pt :=
  (c 0 + 32 * ((L : ℤ) - 1), c 1 - 17 * (g : ℤ), c 2)

theorem tr0 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 0 = q 0 + a :=
  (translate_ofs_apply a b q).1

theorem tr1 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 1 = q 1 + b :=
  (translate_ofs_apply a b q).2.1

theorem tr2 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 2 = q 2 :=
  (translate_ofs_apply a b q).2.2

/-- The station reading the first symbol of the row has `L - 1` symbols after it, so
it sits at `x`-index `L - 1`, the westmost station (offset `-32(L - 1)`). -/
theorem firstRead_index (μ : Mode) (p : Parity) (s : DState) (u : List Bool)
    (t : DState × Bool × List Bool) (ht : t ∈ (delayDriver μ p).stations s u)
    (hk : t.2.2.length = u.length - 1) : u[0]? = some t.2.1 := by
  have h := (stations_run μ p s u t ht).1
  rwa [hk, show u.length - 1 - (u.length - 1) = 0 by omega] at h

/-- **The frame is the one of `R5ChainFootprint`**: the first LU `(-1, 1, 1)` of the
station at `x`-index `L - 1` of pass `0` is the leg-local cell `(-1, 1, 1)`. -/
theorem dlyLocal_firstLU (L : ℕ) (hL : 1 ≤ L) :
    dlyLocal L 0 (Position.translate (ofs (-32 * ((L - 1 : ℕ) : ℤ)) (17 * ((0 : ℕ) : ℤ)))
      (pos (-1) 1 1)) = (-1, 1, 1) := by
  simp only [dlyLocal, tr0, tr1, tr2, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp [pos] <;> omega

/-- The template box of `R5ChainFootprint.dlyBox`, with the word length as a parameter. -/
def DlyBoxL (L : ℤ) (u : ScaleR5.Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * L + 15 ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18


/-- **The exact box of a DELAY stage** in the leg frame:
`x ∈ [-3, 32L + 19]`, `y ∈ [-15, 25]`, `z ∈ [-3, 11]`. -/
def ExactBox (L : ℤ) (u : ScaleR5.Pt) : Prop :=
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
  rw [DelayStructuralControl.liveKeys, Finset.mem_image]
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

/-- Every first-output prefix reaches `y = -15`. -/
theorem prefix_first_reaches : ∀ k ∈ liveKeys, k.first = true →
    (prefixGeom k).any (fun q => decide (q 1 = -15)) = true := by
  decide +kernel

/-- Every final gate route reaches `x = 51`. -/
theorem z_final_reaches : ∀ k ∈ liveKeys, k.final = true →
    (zGeom k).any (fun q => decide (q 0 = 51)) = true := by
  decide +kernel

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

/-- **`dlyBox` holds off the two exceptions.**  A cell of round `g ≤ p_{L-1}` lies in
the `R5ChainFootprint` DELAY box unless it is a prefix cell of pass `0` or a gate-route
cell of the last pass. -/
theorem roundCell_dlyBox (hg : g ≤ lastPass w) (h : RoundCell p0 w g c) :
    DlyBoxL w.length (dlyLocal w.length g c) ∨ (g = 0 ∧ PreCell w 0 c) ∨
      (g = lastPass w ∧ ZCell w g c) := by
  unfold DlyBoxL
  rcases h with h | ⟨-, h | h | h⟩ | ⟨hgl, h⟩
  · left; have := stCell_local h; omega
  · rcases Nat.eq_zero_or_pos g with rfl | hpos
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · left
      have := preCell_local (passKey_mem_liveKeys (passKey_live hw hL g hg)) h
      have hf : (passKey w g).first = false := by
        cases hf : (passKey w g).first
        · rfl
        · exact absurd (passKey_first hw hL g hg hf) (by omega)
      rw [hf] at this
      simp only [Bool.false_eq_true, if_false] at this
      omega
  · left; have := segCell_local h; omega
  · left; have := headCell_local (by omega) h; omega
  · exact Or.inr (Or.inr ⟨hgl, h⟩)

/-- The key of pass `0` is a first output. -/
theorem passKey_zero_first : (passKey w 0).first = true := by
  rcases passKey_cases hw hL 0 (Nat.zero_le _) with ⟨hph, -⟩ | ⟨m, -, hgm, -, hk⟩
  · exact absurd hph (by decide)
  · have hm : m = 0 := by
      simp only [DelayTransducer.phasePass] at hgm
      omega
    rw [hk, hm]
    rfl

/-- **The prefix of pass `0` leaves `dlyBox`**: it has a cell at leg-local `y = -15`. -/
theorem pre0_reaches : ∃ c, PreCell w 0 c ∧ (dlyLocal w.length 0 c).2.1 = -15 := by
  have hk := passKey_mem_liveKeys (passKey_live hw hL 0 (Nat.zero_le _))
  obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp
    (prefix_first_reaches _ hk (passKey_zero_first hw hL))
  refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
  have := of_decide_eq_true hq1
  simp only [dlyLocal, tr1]
  omega

/-- **The gate route of the last pass leaves `dlyBox`**: it has a cell at leg-local
`x = 32L + 19`. -/
theorem last_reaches :
    ∃ c, ZCell w (lastPass w) c ∧ (dlyLocal w.length (lastPass w) c).1 = 32 * w.length + 19 := by
  have hk := passKey_mem_liveKeys (passKey_live hw hL (lastPass w) le_rfl)
  have hf := (passKey_final_iff hw hL (lastPass w) le_rfl).mpr rfl
  obtain ⟨q, hq, hq0⟩ := List.any_eq_true.mp (z_final_reaches _ hk hf)
  refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
  have := of_decide_eq_true hq0
  simp only [dlyLocal, tr0]
  omega

/-- **`dlyBox` is not a template box of the DELAY stage**, for every admissible word:
both the pass-`0` prefix and the last gate route leave it. -/
theorem dlyBox_fails :
    (∃ c, RoundCell p0 w 0 c ∧ ¬ DlyBoxL w.length (dlyLocal w.length 0 c)) ∧
    (∃ c, RoundCell p0 w (lastPass w) c ∧
      ¬ DlyBoxL w.length (dlyLocal w.length (lastPass w) c)) := by
  have hpos : 0 < lastPass w := by
    unfold lastPass DelayTransducer.phasePass; omega
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hy⟩ := pre0_reaches hw hL
    exact ⟨c, Or.inr (Or.inl ⟨hpos, Or.inl hc⟩), fun hb => by unfold DlyBoxL at hb; omega⟩
  · obtain ⟨c, hc, hx⟩ := last_reaches hw hL
    exact ⟨c, Or.inr (Or.inr ⟨rfl, hc⟩), fun hb => by unfold DlyBoxL at hb; omega⟩

omit hw hL in
/-- **The pass count**: the stage's passes are `0, …, p_{L-1}`, with
`p_{L-1} = ⌈32(L - 1)/17⌉ = ⌊(32(L - 1) + 16)/17⌋`. -/
theorem lastPass_eq : lastPass w = (32 * (w.length - 1) + 16) / 17 := rfl

omit hw hL in
/-- The pass count agrees with `R5ChainFootprint.dlyLast` whenever the word has the
R5 word length. -/
theorem lastPass_eq_dlyLast (n : ℕ) (hn : w.length = ScaleR5.wordLengthR5 n) :
    (lastPass w : ℤ) = R5ChainFootprint.dlyLast n := by
  have h1 : 1 ≤ ScaleR5.wordLengthR5 n := by
    have := (R5ChainFootprint.params n).2.2.2.2.2
    unfold RetentionR5Home.Lz at this
    omega
  rw [lastPass_eq, hn, R5ChainFootprint.dlyLast, RetentionR5Home.Lz]
  omega

end Rounds

/-! ## 5. The whole stage schedule -/

section Sched

variable {S : System 3 Label} {μ : Mode} {p0 : Parity} {w : List Bool}
variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

/-- Every placement of rounds `g, …, g + d = p_{L-1}` is a cell of one of those rounds. -/
theorem schedFrom_cells : ∀ d g, g + d = lastPass w → ∀ pl ∈ schedFrom S μ p0 w d g,
    ∃ g', g ≤ g' ∧ g' ≤ lastPass w ∧ RoundCell p0 w g' pl.position := by
  intro d
  induction d with
  | zero =>
    intro g hg pl hpl
    rcases List.mem_append.mp hpl with h | h
    · exact ⟨g, le_rfl, by omega, Or.inl (passSched_pos g pl h)⟩
    · have hk := key_final hw hL g (by omega)
      exact ⟨g, le_rfl, by omega, Or.inr (Or.inr ⟨by omega, zSched_pos g hk pl h⟩)⟩
  | succ d ih =>
    intro g hg pl hpl
    rcases List.mem_append.mp hpl with h | h
    · have hlt : g < lastPass w := by omega
      have hk := key_cont hw hL g hlt
      refine ⟨g, le_rfl, hlt.le, ?_⟩
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl (passSched_pos g pl h)
          · exact Or.inr (Or.inl ⟨hlt, Or.inl (preSched_pos g hk pl h)⟩)
        · exact Or.inr (Or.inl ⟨hlt, Or.inr (Or.inl (segSched_pos g hk pl h))⟩)
      · exact Or.inr (Or.inl ⟨hlt, Or.inr (Or.inr (hdSched_pos g hk pl h))⟩)
    · obtain ⟨g', h1, h2, h3⟩ := ih (g + 1) (by omega) pl h
      exact ⟨g', by omega, h2, h3⟩

/-- **Every placement of the DELAY stage lies in the exact box** of its pass. -/
theorem stageSched_exact : ∀ pl ∈ stageSched S μ p0 w, ∃ g ≤ lastPass w,
    RoundCell p0 w g pl.position ∧ ExactBox w.length (dlyLocal w.length g pl.position) := by
  intro pl hpl
  obtain ⟨g, -, hg, h⟩ := schedFrom_cells hw hL (lastPass w) 0 (by omega) pl hpl
  exact ⟨g, hg, h, roundCell_exact hw hL hg h⟩

/-- **Every placement of the DELAY stage lies in `dlyBox`** of its pass, except the
prefix of pass `0` and the gate route of the last pass. -/
theorem stageSched_dlyBox : ∀ pl ∈ stageSched S μ p0 w, ∃ g ≤ lastPass w,
    DlyBoxL w.length (dlyLocal w.length g pl.position) ∨ (g = 0 ∧ PreCell w 0 pl.position) ∨
      (g = lastPass w ∧ ZCell w g pl.position) := by
  intro pl hpl
  obtain ⟨g, -, hg, h⟩ := schedFrom_cells hw hL (lastPass w) 0 (by omega) pl hpl
  exact ⟨g, hg, roundCell_dlyBox hw hL hg h⟩

omit hw hL in
/-- The exact DELAY box lies in the footprint's `dlyBox`. -/
theorem exactBox_dlyBox (n : ℕ) (u : ScaleR5.Pt) (h : ExactBox (RetentionR5Home.Lz n) u) :
    R5ChainFootprint.dlyBox n u := by
  unfold ExactBox at h
  unfold R5ChainFootprint.dlyBox
  omega

/-- **Every placement of the DELAY stage lies in `R5ChainFootprint.dlyBox`** in the leg
frame of its pass `g ≤ lastPass w`, when the word has the R5 length `Lz n`. -/
theorem stageSched_footprint (n : ℕ) (hn : (w.length : ℤ) = RetentionR5Home.Lz n) :
    ∀ pl ∈ stageSched S μ p0 w, ∃ g ≤ lastPass w,
      R5ChainFootprint.dlyBox n (dlyLocal w.length g pl.position) := by
  intro pl hpl
  obtain ⟨g, hg, -, hb⟩ := stageSched_exact hw hL pl hpl
  refine ⟨g, hg, exactBox_dlyBox n _ ?_⟩
  unfold ExactBox at hb ⊢
  rw [← hn]
  exact hb

end Sched

#print axioms dlyLocal_firstLU
#print axioms roundCell_exact
#print axioms roundCell_dlyBox
#print axioms dlyBox_fails
#print axioms lastPass_eq_dlyLast
#print axioms stageSched_exact
#print axioms stageSched_dlyBox
#print axioms stageSched_footprint

end Tile.Section4.Round3.R5ChainDelayBox
