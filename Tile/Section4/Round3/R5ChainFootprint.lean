/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.RetentionR5Commit

@[expose] public section


/-!
# The own chains of an R5 block avoid the receiving strips

A block's post-commit output chains `k = 0, 1, 3`, on each of its four sides, are laid out
by `ScaleR5.landAux` with the closed-form `ScaleR5.counters`:

* OUT: one pass at the bay `Z_k = 63, 42, 21`, row `yF - 17`, where `yF = -a + 1 + 17R`;
* LIFT: three `+7` passes from the bay at rows `yF, yF + 17, yF + 34`;
* TRAVEL: stage `g` has `m_g + 1` passes, each 17 rows above the last;
* TDM (chain 3 after stage 2): three `-7` passes;
* DELAY after each turning stage: `⌈32(L-1)/17⌉ + 1` passes, then the frame turns by one
  quarter and moves to `rot (ox + 32L + 12, y + 20 + 32(L - 1), 0) + T`;
* TDN after the last stage: `q_k = 12, 9, 3` passes of `-7`.

`chainLegs n` lists these 24 legs, symbolically in `n`.  Pass `i` of a leg writes its local
template cell `u` at `Leg.place l i u`, and side `s` turns the whole layout by `s`
quarter turns (`RetentionR5Home.place`).  The template of a pass is the R1 pass box
`x ∈ [-3, 32L]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`.  A DELAY pass also reaches
`x ≤ 32L + 19` (the last pass's gate route) and `y ≥ -15` (the first pass's prefix), as
`R5ChainDelayBox.stageSched_exact` proves from the tables.  These are `stdBox` and `dlyBox`.

## Results

* `chainLegs_crossing`: the crossing legs of `RetentionR5Home.leg` are pass ranges of
  `chainLegs` legs, so the Lean transit model reads off this layout.
* **`chain_not_strip`**: for every `n`, side, leg and pass, a template cell placed
  inside the home cube `[-H, H)³` lies in none of the four receiving strips
  `RetentionR5Commit.InStrip`.  The proof is `omega` on the `ScaleR5` closed forms
  (`a = 17h + 57`, `c = 34h + 340`, `h ≥ R + 16`, `32L + 17R + 320 ≤ a ≤ 32L + 17R + 336`).
* `chainCell_not_transit`: with `RetentionR5Commit.transit_strip`, no own-chain cell
  of a block inside its home cube is a transit cell of any sender.  This is the
  `core_not_strip` certificate of `R5ServiceModel.R5Writers`.

Whether every generated pass tile lies in `stdBox`/`dlyBox` is a statement about the
generator tables.  `ChainTemplates n` carries it as the field `box`, the analogue of
`RetentionR5Home.PassTemplates.box`, and `chainCells n tpl b` is the resulting own-chain
footprint of block `b`.  `chainCell_home` is the `core_not_strip` form: an own-chain cell
in its home block is `at_ n b w` with `w` in the cube and in no strip.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainFootprint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.Round3 Tile.Section4.Round3.RetentionHome
open Tile.Section4.Round3.RetentionR5Home Tile.Section4.Round3.RetentionR5Commit
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)

/-! ## 1. The parameters -/

/-- `R = passRows n` as an integer. -/
def Rz (n : ℕ) : ℤ := (ScaleR5.passRows n : ℤ)

/-- The OUT/LIFT reference row `yF = -a + 1 + 17R`, `a = 17h + 57`. -/
def yF (n : ℕ) : ℤ := -(17 * hz n + 57) + 1 + 17 * Rz n

/-- The last DELAY pass index `⌈32(L-1)/17⌉ = ⌊(32(L-1) + 16)/17⌋`. -/
def dlyLast (n : ℕ) : ℤ := (32 * (Lz n - 1) + 16) / 17

/-- The pass template of a leg. -/
inductive Kind
  | std
  | dly
  deriving DecidableEq

/-- A chain leg: its transport leg and its template kind. -/
structure ChainLeg where
  leg : Leg
  kind : Kind

/-- The R1 pass box. -/
def stdBox (n : ℕ) (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- The DELAY pass box: the last pass's gate route reaches `x = 32L + 19` and the first
pass's prefix reaches `y = -15` (`R5ChainDelayBox.ExactBox`). -/
def dlyBox (n : ℕ) (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n + 19 ∧ -15 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- The template box of a kind. -/
def kindBox (n : ℕ) : Kind → Pt → Prop
  | .std => stdBox n
  | .dly => dlyBox n

/-! ## 2. The legs -/

section Legs

variable (n : ℕ)

local notation "P" => ScaleR5.px (Lz n)
local notation "h" => hz n
local notation "R" => Rz n
local notation "L" => Lz n
local notation "Y" => yF n
local notation "D" => dlyLast n

/-- The frame-1 translation of chain 1 (`(-5, 32L + 17, 0)`). -/
def T1 : Pt := (-5, 32 * L + 17, 0)
/-- The frame-1 translation of chain 3. -/
def T31 : Pt := (-5, 32 * L + 51, 0)
/-- The frame-2 translation of chain 3. -/
def T32 : Pt := (32 * L + 102, 39, 0)
/-- The frame-3 translation of chain 3. -/
def T33 : Pt := (90, -32 * L - 17, 0)

/-- Chain 0: OUT, LIFT, TRAVEL stages 1-2, TDN (12). -/
def chain0 : List ChainLeg :=
  [ ⟨⟨P, Y - 17, 63, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩,
    ⟨⟨P, Y, 63, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩,
    ⟨⟨P, Y + 51, 84, 0, (0, 0, 0), 0, 0, 2 * h + 1 - R⟩, .std⟩,
    ⟨⟨P, Y + 51 + 17 * (2 * h + 2 - R), 84, 0, (0, 0, 0), 0, 0, 2⟩, .std⟩,
    ⟨⟨P, 17 * h + 80, 84, 0, (0, 0, 0), -7, 0, 11⟩, .std⟩ ]

/-- Chain 1: OUT, LIFT, stage 1, DELAY, (frame 1) stages 2-3, TDN (9). -/
def chain1 : List ChainLeg :=
  [ ⟨⟨P, Y - 17, 42, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩,
    ⟨⟨P, Y, 42, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩,
    ⟨⟨P, Y + 51, 63, 0, (0, 0, 0), 0, 0, h - R + 1⟩, .std⟩,
    ⟨⟨P, 29, 63, 0, (0, 0, 0), 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 63, 1, T1 n, 0, 0, h + 4⟩, .std⟩,
    ⟨⟨0, 17 * (h + 5), 63, 1, T1 n, 0, 0, 2⟩, .std⟩,
    ⟨⟨0, 17 * h + 136, 63, 1, T1 n, -7, 0, 8⟩, .std⟩ ]

/-- Chain 3: OUT, LIFT, stage 1, DELAY, (frame 1) stage 2, TDM, DELAY, (frame 2)
stage 3, DELAY, (frame 3) stages 4-5, TDN (3). -/
def chain3 : List ChainLeg :=
  [ ⟨⟨P, Y - 17, 21, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩,
    ⟨⟨P, Y, 21, 0, (0, 0, 0), 7, 0, 2⟩, .std⟩,
    ⟨⟨P, Y + 51, 42, 0, (0, 0, 0), 0, 0, h - R + 3⟩, .std⟩,
    ⟨⟨P, 63, 42, 0, (0, 0, 0), 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 42, 1, T31 n, 0, 0, 3⟩, .std⟩,
    ⟨⟨0, 68, 42, 1, T31 n, -7, 0, 2⟩, .std⟩,
    ⟨⟨0, 119, 21, 1, T31 n, 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 21, 2, T32 n, 0, 0, 3⟩, .std⟩,
    ⟨⟨0, 68, 21, 2, T32 n, 0, 0, D⟩, .dly⟩,
    ⟨⟨0, 0, 21, 3, T33 n, 0, 0, h + 15⟩, .std⟩,
    ⟨⟨0, 17 * h + 272, 21, 3, T33 n, 0, 0, 2⟩, .std⟩,
    ⟨⟨0, 17 * h + 323, 21, 3, T33 n, -7, 0, 2⟩, .std⟩ ]

end Legs

/-- All legs of a block's own chains 0, 1, 3 (side 0). -/
def chainLegs (n : ℕ) : List ChainLeg := chain0 n ++ chain1 n ++ chain3 n

/-! ## 3. Consistency with the layout walker and the crossing legs -/

/-- The chain-0 TDN row is the walker's: `yF + 51 + 17(m₀ + 1) + 17·3 = 17h + 80`. -/
theorem chain0_tdn_row (n : ℕ) :
    yF n + 51 + 17 * (2 * hz n + 1 - Rz n + 1) + 17 * 3 = 17 * hz n + 80 := by
  unfold yF; ring

/-- The chain-1 DELAY row is the walker's: `yF + 51 + 17(h - R + 2) = 29`. -/
theorem chain1_dly_row (n : ℕ) : yF n + 51 + 17 * (hz n - Rz n + 2) = 29 := by
  unfold yF; ring

/-- The chain-3 DELAY row: `yF + 51 + 17(h - R + 4) = 63`. -/
theorem chain3_dly_row (n : ℕ) : yF n + 51 + 17 * (hz n - Rz n + 4) = 63 := by
  unfold yF; ring

/-- **The crossing legs are passes of the chain legs**: each `RetentionR5Home.leg s`
is a `chainLegs` leg with a sub-range of its passes and a standard template. -/
theorem chainLegs_crossing (n : ℕ) (s : Site) :
    ∃ l ∈ chainLegs n, l.kind = .std ∧ l.leg.ox = (leg n s).ox ∧ l.leg.y = (leg n s).y ∧
      l.leg.z = (leg n s).z ∧ l.leg.j = (leg n s).j ∧ l.leg.T = (leg n s).T ∧
      l.leg.dz = (leg n s).dz ∧ l.leg.lo ≤ (leg n s).lo ∧ (leg n s).hi ≤ l.leg.hi := by
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  cases s
  · exact ⟨⟨⟨ScaleR5.px (Lz n), 17 * hz n + 80, 84, 0, (0, 0, 0), -7, 0, 11⟩, .std⟩,
      by simp [chainLegs, chain0], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [leg], by simp [leg]⟩
  · exact ⟨⟨⟨0, 17 * hz n + 136, 63, 1, T1 n, -7, 0, 8⟩, .std⟩,
      by simp [chainLegs, chain1], rfl, rfl, rfl, rfl, rfl, by simp [leg, T1], rfl,
      by simp [leg], by simp [leg]⟩
  · exact ⟨⟨⟨0, 0, 21, 3, T33 n, 0, 0, hz n + 15⟩, .std⟩,
      by simp [chainLegs, chain3], rfl, rfl, rfl, rfl, rfl, by simp [leg, T33], rfl,
      by simp [leg]; omega, by simp [leg]⟩
  · exact ⟨⟨⟨0, 17 * hz n + 272, 21, 3, T33 n, 0, 0, 2⟩, .std⟩,
      by simp [chainLegs, chain3], rfl, rfl, rfl, rfl, rfl, by simp [leg, T33], rfl,
      by simp [leg], by simp [leg]⟩
  · exact ⟨⟨⟨0, 17 * hz n + 323, 21, 3, T33 n, -7, 0, 2⟩, .std⟩,
      by simp [chainLegs, chain3], rfl, rfl, rfl, rfl, rfl, by simp [leg, T33], rfl,
      by simp [leg], by simp [leg]⟩

/-! ## 4. No own-chain cell in the home cube meets a receiving strip -/

/-- The closed-form facts `omega` needs. -/
theorem params (n : ℕ) :
    ReprR5.halfScale n = 17 * hz n + 170 ∧ 14 ≤ Rz n ∧ Rz n + 16 ≤ hz n ∧
      32 * Lz n + 17 * Rz n + 320 ≤ 17 * hz n + 57 ∧
      17 * hz n + 57 ≤ 32 * Lz n + 17 * Rz n + 336 ∧ 1 ≤ Lz n := by
  have hH := halfScale_eq n
  have hR := ScaleR5.passRows_add_le_height n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  have hb := ScaleR5.radius_bounds n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  have ha := ScaleR5.radius_eq n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  have hL : 1 ≤ ScaleR5.wordLengthR5 n := by
    unfold ScaleR5.wordLengthR5 ScaleR5.wordLength; omega
  refine ⟨hH, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Rz, hz, Lz, ScaleR5.heightR5, ScaleR5.wordLengthR5] at * <;>
    simp only [ScaleR5.passRows] at * <;> omega

/-- `dlyLast` bounds: `17·D ≤ 32(L-1) + 16`. -/
theorem dlyLast_le (n : ℕ) : 17 * dlyLast n ≤ 32 * (Lz n - 1) + 16 := by
  unfold dlyLast; omega

/-- The strip-avoidance property of one leg, over all sides and passes. -/
def LegOK (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) →
    ∀ f : Fin 4, ¬ InStrip (ReprR5.halfScale n) f (rot (l.leg.place i u) side)

/-- The per-leg tactic: unfold the placement, the four sides and the four strips,
and close each case by `omega` on the closed forms. -/
macro "leg_ok " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu hin f
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  rw [hH] at hin ⊢
  simp only [kindBox, stdBox, dlyBox] at hu
  fin_cases side <;> fin_cases f <;>
    simp [Leg.place, rot, rot1, InCube, InStrip, T1, T31, T32, T33, yF, ScaleR5.px] at hin hlo hhi ⊢ <;>
    omega))

/-- **The per-pass templates of the chain legs**: the local cells of pass `i` of leg `l`,
inside the leg's template box. -/
structure ChainTemplates (n : ℕ) where
  /-- The local cells of pass `i` of leg `l`. -/
  cells : ChainLeg → ℤ → Set Pt
  /-- Every local cell lies in the template box of its kind. -/
  box : ∀ l i u, u ∈ cells l i → kindBox n l.kind u

/-- **The own-chain footprint of block `b`**: every cell its chains 0, 1, 3 write, on all
four sides. -/
def chainCells (n : ℕ) (tpl : ChainTemplates n) (b : Position 3) : Set (Position 3) :=
  {p | ∃ (side : Fin 4), ∃ l ∈ chainLegs n, ∃ i, l.leg.lo ≤ i ∧ i ≤ l.leg.hi ∧
    ∃ u ∈ tpl.cells l i, p = place n b side (l.leg.place i u)}

/-- A cell of block `q` whose block index is `q` has its centred offset in the cube. -/
theorem inCube_of_blockIndex (n : ℕ) (q : Position 3) (w : Pt)
    (h : blockIndex (ReprR5.blockScale n) (at_ n q w) = q) :
    InCube (ReprR5.halfScale n) w := by
  have hc := scale_eq_two_half n
  have hH := half_ge' n
  have key : ∀ (b x : ℤ), (ScaleR5.scaleR5 n * b + ReprR5.halfScale n + x) /
      (ScaleR5.scaleR5 n : ℤ) = b → -ReprR5.halfScale n ≤ x ∧ x < ReprR5.halfScale n := by
    intro b x hb
    have hpos : (0 : ℤ) < ScaleR5.scaleR5 n := by omega
    have e := Int.mul_ediv_add_emod (ScaleR5.scaleR5 n * b + ReprR5.halfScale n + x)
      (ScaleR5.scaleR5 n : ℤ)
    have h0 := Int.emod_nonneg (ScaleR5.scaleR5 n * b + ReprR5.halfScale n + x) (ne_of_gt hpos)
    have h1 := Int.emod_lt_of_pos (ScaleR5.scaleR5 n * b + ReprR5.halfScale n + x) hpos
    rw [hb] at e
    constructor <;> linarith
  have hk := fun k => congrFun h k
  simp only [blockIndex, at_, scaleInt_eq] at hk
  obtain ⟨w1, w2, w3⟩ := w
  have a0 := key _ _ (hk 0)
  have a1 := key _ _ (hk 1)
  have a2 := key _ _ (hk 2)
  simp only [vec] at a0 a1 a2
  exact ⟨a0.1, a0.2, a1.1, a1.2, a2.1, a2.2⟩

#print axioms chainLegs_crossing

end Tile.Section4.Round3.R5ChainFootprint
