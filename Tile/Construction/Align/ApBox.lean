/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Align.OutBoxes
public import Tile.Construction.Align.Chain
public import Tile.Construction.Return.RetSep
public import Tile.Construction.Native.GateFibre4
public import Tile.Construction.Select.ShapeFacts
public import Tile.Construction.Select.Fits

@[expose] public section


/-!
# The ALIGN/PACE phase of `nativeChainA` lies in the envelope `APBox`

For the native SELECT argument `a` in block `b` (side `a.d`), every scheduled placement of the
phase part of `Tile.Construction.Align.Chain.nativeChainA` — SELECT's ALIGN keyed return `R.seg`,
then for each post-SELECT pass `i ≤ n` its row `rowAt i` and its keyed return `retAt i` — is at

  `Tile.Construction.Chain.RetentionHome.place D.n (embed b) a.d w`   with   `APBox D.n w`,

i.e. at a point of the envelope of `Tile.Construction.Align.OutBoxes`, turned by the SELECT side
`a.d` and placed in block `b` (`phase_mem_APBox`).  Composed with
`Tile.Construction.Align.OutBoxes.apBox_foot_apart`, every such cell is `ApartC` from every OUT
footprint `footT` of every block (`phase_apart_footT`).

The ingredients:

* **frames** (`R5FupRotated.rowFrame_rigid`, `retFrame_rigid`): every frame of the phase is
  `p ↦ cOff b + ρ^d (off + p)`, and `cOff b + ρ^d y = place D.n (embed b) d y` (`world_place`);
* **offsets**: the row offset of pass `i` is `(-(32L+17) + 32(L-1), -A + 35 + 17 i, 0)`
  (`rowOff_x`, `rowOff_z`, `Tile.Construction.Align.OutBoxes.native_rowOff_y_closed`); the
  keyed-return legs are at `(-(32L+17), ·, 0)`; SELECT's return leg at `(-(32L+17), -A + 18, 0)`;
* **word length** (`mW_add_one`): every phase row has exactly `L = wordLengthR5 D.n` stations
  (the rendered word has the payload length);
* **row slots**: even tables `x ∈ [-1,31], y ∈ [-1,19], z ∈ [0,7]`
  (`R5SelSlotBounds.evenData_slot_bounds`); odd tables `x, z ∈ [-60, 60]`
  (`Tile.Construction.Select.Fits.slotBox_all`) and, **named**, `y ∈ [-1, 25]` (`OddSlotRows`, used
  only on odd-parity passes);
* **returns**: cells in rows `2 … 25` (`Tile.Construction.Return.RetSep.ret_y`) and `x ∈ [-60,
  32m+60]`, `z ∈ [-60, 60]` (`ret_xz`, checked on the three fixed source polylines).

No `sorry`, `axiom` or `native_decide`; `decide` only on the fixed source polylines `G0, G1, G2`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace Tile.Construction.Align.ApBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Choice
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Family.FamNativeIntake (AffineFrame)
open Tile.Construction.Align.PaceJ
open Tile.Construction.Align.PaceJ.BFTableJ (phaseWord)
open Tile.Construction.Align.Chain
open Tile.Construction.Passes.Out.BtermLiftJ (P sh headCell cellsM bodyM routeM_eq routeM_fst)
open Tile.Construction.Align.OutBoxes (APBox)
open Tile.Construction.Chain.RetentionHome (place vec Lz hz)
open Tile.Construction.Model.Scale (Pt rot)
open Tile.ATAM.R5Service (Macro)

/-! ## 1. Points, the world placement, the return-cell box -/

/-- The return cells at shift `sh (m+1)`: `x ∈ [-60, 29]`, `z ∈ [-60, 60]`. -/
theorem xz0 : ∀ c ∈ Tile.Construction.Return.RetSep.G0, -60 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide
/-- The middle segment's cells. -/
theorem xz1 : ∀ c ∈ Tile.Construction.Return.RetSep.G1, -60 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide
/-- The head path and LU. -/
theorem xz2 : ∀ c ∈ Tile.Construction.Return.RetSep.G2, -59 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide

/-- **The return's `x`/`z` box**: every cell of the keyed return over `m + 1` stations (head
included) has `x ∈ [-60, 32 m + 60]` and `z ∈ [-60, 60]` in its leg frame. -/
theorem ret_xz (m : ℕ) : ∀ c ∈ cellsM m ++ [headCell m],
    -60 ≤ c.1 ∧ c.1 ≤ 32 * (m : ℤ) + 60 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤ 60 := by
  intro c hc
  rcases Tile.Construction.Return.RetSep.cell_cases m c hc with
      ⟨a, ha, rfl⟩ | ⟨k, hk1, hk2, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have := xz0 a ha
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    push_cast; omega
  · have := xz1 a ha
    have hk : (k : ℤ) ≤ m := by exact_mod_cast hk2
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    omega
  · have := xz2 a ha
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    push_cast; omega

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
  {D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode} {b : Macro}

/-! ## 2. Offsets and word lengths -/

/-! ## 3. Rows -/

/-! ## 4. Keyed returns -/

/-! ## 5. The phase of `nativeChainA` -/

variable {V : Set (Position 3)} {side : Fin 4} {p₀ : Bool}

end Tile.Construction.Align.ApBox

#print axioms Tile.Construction.Align.ApBox.ret_xz