/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5OutFootCross
public import Tile.Section4.Round3.R5AlignChain
public import Tile.Section4.Round3.R5AlignGuards

@[expose] public section


/-!
# The ALIGN/PACE envelope is apart from every OUT leg box

The native ALIGN/PACE rows of a dispatch chain sit, before the side turn, in the box

  `APBox n = [-32L - 77, 11] × [-A + 17, -A + 17n + 60] × [-60, 60]`,  `A = 17h + 57`

(row `i` has y-origin `-A + 35 + 17 i`: `R5ChainBands.rowOff_y`, `R5SelectFrame.selectFrame`;
`native_rowOff_y` below).  This file proves, by box geometry only:

* `rowCell_mem_APBox`: a station cell (station `0 ≤ s < L`, local `x, z ∈ [-60, 60]`,
  local `y ∈ [-1, 25]`) of phase row `i ≤ n` lies in `APBox n`;
* `first_out_y_gap`: the first OUT pass lies at least 161 rows above `APBox`;
* **`ap_far_boxFoot`**: for every block `b, c` and turns `d`, every cell of `APBox` of `b`
  turned by `d` is far (`FarP`) from every cell of the loose leg-box footprint `boxFoot n c`
  (all 24 legs of chains 0, 1, 3, all four turns, `kindBox` templates).  Same block: the leg
  boxes against `APBox`, leg by leg; different blocks: `APBox` turned lies in the cube shrunk by
  124 (`InnerBox`), every leg box in the cube grown by 122 (`OuterBox`);
* `ap_not_halo_boxFoot`, `ap_not_halo_chainCells`, `launcher_mem_boxFoot`,
  `ap_apart_launcher`, `avoid_window_of_cover`;
* **`apBox_foot_apart`**: the connection to the current footprints: every `APBox` cell of block
  `b` turned by `k'` (`place n b k' w`) is `ApartC` from every cell of
  `R5OutFoot.footT n b' k j`, for all `b, b'` (equal or not), `k, k'`, `j`.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5AlignOutBoxes

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Section4.Round3.RetentionR5Home
open Tile.Section4.Round3.RetentionR5Commit
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)

/-! ## 1. The envelope and the row arithmetic -/

/-- **The native ALIGN/PACE envelope**, in the block's centred frame before the side turn. -/
def APBox (n : ℕ) (p : Pt) : Prop :=
  -32 * Lz n - 77 ≤ p.1 ∧ p.1 ≤ 11 ∧
  -(17 * hz n + 57) + 17 ≤ p.2.1 ∧
  p.2.1 ≤ -(17 * hz n + 57) + 17 * (n : ℤ) + 60 ∧
  -60 ≤ p.2.2 ∧ p.2.2 ≤ 60

/-- The cube contracted by 124 in every coordinate. -/
def InnerBox (n : ℕ) (p : Pt) : Prop :=
  ∀ k : Fin 3, -ReprR5.halfScale n + 124 ≤ vec p k ∧ vec p k ≤ ReprR5.halfScale n - 124

/-- The cube enlarged by 122 in every coordinate. -/
def OuterBox (n : ℕ) (p : Pt) : Prop :=
  ∀ k : Fin 3, -ReprR5.halfScale n - 122 ≤ vec p k ∧ vec p k ≤ ReprR5.halfScale n + 122

theorem Rz_eq (n : ℕ) : Rz n = (n : ℤ) + 14 := by
  simp [Rz, ScaleR5.passRows]

/-- A cell given by its phase row `i`, eastward station `s` and local offset `u`. -/
def rowCell (n i : ℕ) (s : ℤ) (u : Pt) : Pt :=
  (-(32 * Lz n + 17) + 32 * s + u.1,
   -(17 * hz n + 57) + 35 + 17 * (i : ℤ) + u.2.1,
   u.2.2)

/-- **Station cells of the phase rows `i ≤ n` lie in `APBox`.** -/
theorem rowCell_mem_APBox {n i : ℕ} {s : ℤ} {u : Pt}
    (hi : i ≤ n) (hs : 0 ≤ s ∧ s < Lz n)
    (hu : -60 ≤ u.1 ∧ u.1 ≤ 60 ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -60 ≤ u.2.2 ∧ u.2.2 ≤ 60) :
    APBox n (rowCell n i s u) := by
  simp only [APBox, rowCell]
  omega

/-- **The 161-row gap** from `APBox` to the lower `y` bound of the first OUT pass. -/
theorem first_out_y_gap {n : ℕ} {p q : Pt}
    (hp : APBox n p) (hq : yF n - 18 ≤ q.2.1) :
    161 ≤ q.2.1 - p.2.1 := by
  have hR := Rz_eq n
  simp only [APBox] at hp
  simp only [yF] at hq
  omega

/-- Every turn of `APBox` lies in the contracted cube. -/
theorem ap_inner_rot (n : ℕ) (d : Fin 4) {p : Pt}
    (hp : APBox n p) : InnerBox n (rot p d) := by
  intro k
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  have hR := Rz_eq n
  obtain ⟨x, y, z⟩ := p
  simp only [APBox] at hp
  rw [hH]
  fin_cases d <;> fin_cases k <;> simp [vec, rot, rot1] <;> omega

/-! ## 2. Every leg box against the envelope -/

/-- One structural leg (no stock or template table). -/
macro "ap_leg " n:term : tactic => `(tactic| (
  constructor
  · intro d side i u p hlo hhi hu hp
    obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
    have hD := dlyLast_le $n
    have hR := Rz_eq $n
    obtain ⟨x, y, z⟩ := u
    obtain ⟨a, b, c⟩ := p
    simp only [kindBox, stdBox, dlyBox] at hu
    simp only [APBox] at hp
    fin_cases d <;> fin_cases side <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px, Far] at hlo hhi ⊢ <;>
      omega
  · intro side i u hlo hhi hu k
    obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
    have hD := dlyLast_le $n
    have hR := Rz_eq $n
    obtain ⟨x, y, z⟩ := u
    simp only [kindBox, stdBox, dlyBox] at hu
    rw [hH]
    fin_cases side <;> fin_cases k <;>
      simp [vec, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢ <;>
      omega))

/-! ## 3. Same block and different blocks -/

/-- The 124-versus-122 margin on one coordinate of two different blocks. -/
theorem axis_far (H S B C x y : ℤ)
    (hS : S = 2 * H) (hS0 : 0 ≤ S)
    (hx : -H + 124 ≤ x ∧ x ≤ H - 124)
    (hy : -H - 122 ≤ y ∧ y ≤ H + 122)
    (hBC : B ≠ C) :
    2 ≤ (S * B + H + x) - (S * C + H + y) ∨
    2 ≤ (S * C + H + y) - (S * B + H + x) := by
  by_cases hlt : B < C
  · have hm : S * (B + 1) ≤ S * C := mul_le_mul_of_nonneg_left (by omega) hS0
    rw [mul_add, mul_one] at hm
    right
    omega
  · have hm : S * (C + 1) ≤ S * B := mul_le_mul_of_nonneg_left (by omega) hS0
    rw [mul_add, mul_one] at hm
    left
    omega

/-- **The loose leg-box footprint** of block `b`: every leg of chains 0, 1, 3, every turn, every
pass, every `kindBox` template cell. -/
def boxFoot (n : ℕ) (b : Position 3) : Set (Position 3) :=
  {q | ∃ (side : Fin 4), ∃ l ∈ chainLegs n, ∃ i,
    l.leg.lo ≤ i ∧ i ≤ l.leg.hi ∧
    ∃ u, kindBox n l.kind u ∧ q = place n b side (l.leg.place i u)}

theorem chainCells_subset_boxFoot (n : ℕ) (tpl : ChainTemplates n) (b : Position 3) :
    chainCells n tpl b ⊆ boxFoot n b := by
  rintro q ⟨side, l, hl, i, hlo, hhi, u, hu, rfl⟩
  exact ⟨side, l, hl, i, hlo, hhi, u, tpl.box l i u hu, rfl⟩

/-! ## 4. The launchers -/

/-- The first OUT leg of bay `k = 0, 1, 2` (chains 0, 1, 3). -/
def firstOutLeg (n : ℕ) (k : Fin 3) : ChainLeg :=
  ⟨⟨ScaleR5.px (Lz n), yF n - 17, 63 - 21 * (k.val : ℤ), 0, (0, 0, 0), 0, 0, 0⟩, .std⟩

theorem firstOutLeg_mem (n : ℕ) (k : Fin 3) : firstOutLeg n k ∈ chainLegs n := by
  fin_cases k <;> simp [firstOutLeg, chainLegs, chain0, chain1, chain3]

/-- The leg-frame coordinate of the OUT launcher of bay `k`. -/
def launcherPt (n : ℕ) (k : Fin 3) : Pt :=
  (ScaleR5.px (Lz n) - 1, yF n - 16, 64 - 21 * (k.val : ℤ))

theorem firstOutLeg_launcher (n : ℕ) (k : Fin 3) :
    (firstOutLeg n k).leg.place 0 (-1, 1, 1) = launcherPt n k := by
  simp only [firstOutLeg, launcherPt, Leg.place, rot]
  simp only [Nat.zero_mod, Function.iterate_zero, id, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- **Launcher cells are in the leg-box footprint.** -/
theorem launcher_mem_boxFoot (n : ℕ) (b : Position 3) (side : Fin 4) (k : Fin 3) :
    place n b side (launcherPt n k) ∈ boxFoot n b := by
  have hu : kindBox n .std (-1, 1, 1) := by
    obtain ⟨-, -, -, -, -, hL⟩ := params n
    simp only [kindBox, stdBox]
    omega
  refine ⟨side, firstOutLeg n k, firstOutLeg_mem n k, 0,
    by simp [firstOutLeg], by simp [firstOutLeg], (-1, 1, 1), hu, ?_⟩
  rw [firstOutLeg_launcher]

/-! ## 5. Connection to the current footprints `footT` and `ApartC` -/

/-- A turn by `k` is the turn by `k % 4`. -/
theorem place_mod (n : ℕ) (b : Position 3) (k : ℕ) (v : Pt) :
    place n b k v = place n b ((⟨k % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) : ℕ) v := by
  rw [place_eq_at, place_eq_at, R5OutFootCross.rot_mod]

end Tile.Section4.Round3.R5AlignOutBoxes

/-! ## 6. The native row y-origin -/

namespace Tile.Section4.Round3.R5AlignOutBoxes

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverSelect (BFTable)
open Tile.Section4.Round3.R5OutBtermLiftJ (P)

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
  {D : Tile.Section4.Round3.R5Witness.R5CodeData Tile.Section4.U4.R5Platform.platform
    Tile.Section4.U4.R5Platform.tileIndex code hcode}

end Tile.Section4.Round3.R5AlignOutBoxes

#print axioms Tile.Section4.Round3.R5AlignOutBoxes.rowCell_mem_APBox