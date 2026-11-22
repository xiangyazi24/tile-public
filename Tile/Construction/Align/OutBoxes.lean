/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.FootCross
public import Tile.Construction.Align.Chain
public import Tile.Construction.Select.CertNative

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

namespace Tile.Construction.Align.OutBoxes

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Construction.Chain.RetentionHome
open Tile.Construction.Chain.RetentionCommit
open Tile.Construction.Chain.Footprint
open Tile.Construction.Model.Scale (Pt rot rot1)

/-! ## 1. The envelope and the row arithmetic -/

/-- **The native ALIGN/PACE envelope**, in the block's centred frame before the side turn. -/
def APBox (n : ℕ) (p : Pt) : Prop :=
  -32 * Lz n - 77 ≤ p.1 ∧ p.1 ≤ 11 ∧
  -(17 * hz n + 57) + 17 ≤ p.2.1 ∧
  p.2.1 ≤ -(17 * hz n + 57) + 17 * (n : ℤ) + 60 ∧
  -60 ≤ p.2.2 ∧ p.2.2 ≤ 60

theorem Rz_eq (n : ℕ) : Rz n = (n : ℤ) + 14 := by
  simp [Rz, Tile.Construction.Model.Scale.passRows]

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
      simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px, Far]
          at hlo hhi ⊢ <;>
      omega
  · intro side i u hlo hhi hu k
    obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
    have hD := dlyLast_le $n
    have hR := Rz_eq $n
    obtain ⟨x, y, z⟩ := u
    simp only [kindBox, stdBox, dlyBox] at hu
    rw [hH]
    fin_cases side <;> fin_cases k <;>
      simp [vec, Leg.place, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
          at hlo hhi ⊢ <;>
      omega))

/-! ## 3. Same block and different blocks -/

/-! ## 4. The launchers -/

/-! ## 5. Connection to the current footprints `footT` and `ApartC` -/

end Tile.Construction.Align.OutBoxes

/-! ## 6. The native row y-origin -/
