/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossFinalNotch
public import Tile.Section4.Round3.R5ChainCrossSiteExact

@[expose] public section


/-!
# Actual TDN generator membership at the final notch

The exact site-kind equivalence transports the retained pass-template cell
back to the original `tdnCells` producer, without a box approximation.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossFinalTdnSource

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (Site leg place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)
open Tile.Section4.Round3.R5LaneR5 (laneCell)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx)
open Tile.Section4.Round3.R5ChainTemplatesGen (tdnCells)

/-- Every actual shallow chain crossing has an original generated TDN cell
at one of the three final passes, with its exact local row relation. -/
theorem actual_final_tdn_source
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      R5ServiceModel.crossCells n (R5ChainCrossSplit.passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : ScaleR5.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ (R5ChainCrossSplit.passTemplates n).cells s i ∧
      u ∈ tdnCells n ∧
      laneCell n e (keyPos x.1) =
        place n (slice.embed b) side ((leg n s).place i u) ∧
      RetentionR5Commit.face side s = e.2 ∧
      ((s = .c0tdn ∧ i = 11) ∨
       (s = .c1tdn ∧ i = 8) ∨
       (s = .c3tdn ∧ i = 2)) ∧
      u.2.1 = (keyPos x.1) 1 + 17 := by
  obtain ⟨side, s, i, u, hlo, hhi, hu, hp, hf, hsite, hrow⟩ :=
    R5ChainCrossFinalNotch.actual_final_notch hx hy e b hc
  have hkind :=
    (R5ChainCrossSiteExact.passTemplates_cells_exact n s i u).1 hu
  have htdn : u ∈ tdnCells n := by
    rcases hsite with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simpa [R5ChainCrossSiteKinds.siteTag,
        R5ChainTemplatesGen.kindCells] using hkind
  exact ⟨side, s, i, u, hlo, hhi, hu, htdn, hp, hf, hsite, hrow⟩

end Tile.Section4.Round3.R5ChainCrossFinalTdnSource

#print axioms Tile.Section4.Round3.R5ChainCrossFinalTdnSource.actual_final_tdn_source
