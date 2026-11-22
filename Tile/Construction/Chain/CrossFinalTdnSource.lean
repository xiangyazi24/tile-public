/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossFinalNotch
public import Tile.Construction.Chain.CrossSiteExact

@[expose] public section


/-!
# Actual TDN generator membership at the final notch

The exact site-kind equivalence transports the retained pass-template cell
back to the original `tdnCells` producer, without a box approximation.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalTdnSource

open Tile.Construction.Chain.RetentionHome (Site leg place)
open Tile.Construction.Model.ServiceInstallLayout (slice)
open Tile.Construction.Intake.Lane (laneCell)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)
open Tile.Construction.Chain.Templates (tdnCells)

/-- Every actual shallow chain crossing has an original generated TDN cell
at one of the three final passes, with its exact local row relation. -/
theorem actual_final_tdn_source
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Tile.Construction.Model.Scale.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ (Tile.Construction.Chain.CrossSplit.passTemplates n).cells s i ∧
      u ∈ tdnCells n ∧
      laneCell n e (keyPos x.1) =
        place n (slice.embed b) side ((leg n s).place i u) ∧
      Tile.Construction.Chain.RetentionCommit.face side s = e.2 ∧
      ((s = .c0tdn ∧ i = 11) ∨
       (s = .c1tdn ∧ i = 8) ∨
       (s = .c3tdn ∧ i = 2)) ∧
      u.2.1 = (keyPos x.1) 1 + 17 := by
  obtain ⟨side, s, i, u, hlo, hhi, hu, hp, hf, hsite, hrow⟩ :=
    Tile.Construction.Chain.CrossFinalNotch.actual_final_notch hx hy e b hc
  have hkind :=
    (Tile.Construction.Chain.CrossSiteExact.passTemplates_cells_exact n s i u).1 hu
  have htdn : u ∈ tdnCells n := by
    rcases hsite with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simpa [Tile.Construction.Chain.CrossSiteKinds.siteTag,
        Tile.Construction.Chain.Templates.kindCells] using hkind
  exact ⟨side, s, i, u, hlo, hhi, hu, htdn, hp, hf, hsite, hrow⟩

end Tile.Construction.Chain.CrossFinalTdnSource

#print axioms Tile.Construction.Chain.CrossFinalTdnSource.actual_final_tdn_source
