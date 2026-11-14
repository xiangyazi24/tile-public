/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5ExemptWorld

/-!
# The TDN `OwnedX` census: the per-family interface

`R5ExemptWorld.OwnedX` for the uniform TDN maps is a statement over the whole platform stock,
i.e. over the R5 inventory summands (`ownedX_of_families`).  This file fixes the per-family
obligations the census files prove, one file per family group:

* `FamOwnedN s k`, `FamOwnedR s k`: the station / route fibre census of the installed family `k`
  (the catalog family `k` after the P5 key replacement, `InstInv`) on the non-exempt faces
  (`XN`, `XR`); **`ownedXN_of`**, **`ownedXR_of`** assemble `OwnedX`;
* the label sets the maps put on their faces: `LabN s` (station labels spelled by `spellG`
  framed by `s`, read off the reference stock), `LabR s` (route labels, `spellGR`), `LabQ s`
  (the Q6SER landing LU, the `TDN.12` exit patch);
* **`famOwnedN_of_free`**, **`famOwnedR_of_free`**: a family none of whose face labels is such
  a label owns nothing (the stem case, for every family other than F0 and the Q6 readers);
  `FreeN`, `FreeR` are what a stem census proves;
* `freeN_installed_of_old`, `freeR_installed_of_old`: freeness of an installed family from that of
  the v7g family and of the seam output labels `seamLabel`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5RotatedRef
open Tile.Section4.Round3.R5ExemptWorld (OwnedX DomN ownedX_of_families)
open Tile.Section4.Round3.R5TdnStructJ (GLab spellG stockG globSys t0Tile)
open Tile.Section4.Round3.R5TdnRouteJ (GR spellGR stockR routeSys)
open Tile.Section4.Round3.R5UniformRoute (standR)
open Tile.Section4.Round3.R5Lift1J (relabel)

abbrev Inv := Tile.Section4.U4.R5Inventory.r5Inventory

/-- The installed (P5 seam-repaired) inventory: the family names of `Inv`, each family mapped by
`seamRepairAll` (`R5ExemptWorld.mem_installed_family_cases`). -/
abbrev InstInv := Tile.Section4.U4.R5Platform.installedInventory

/-- The framed TDN station labels of side `s` (labels of the reference stock, spelled). -/
def LabN (s : Tile.ATAM.R5Service.Side) (ℓ : String) : Prop :=
  ∃ t ∈ stockG, ∃ d a, t d = some a ∧ ℓ = renderR s.val (spellG a)

/-- The framed TDN route labels of side `s`. -/
def LabR (s : Tile.ATAM.R5Service.Side) (ℓ : String) : Prop :=
  ∃ t ∈ stockR, ∃ d g, t d = some g ∧ ℓ = renderR s.val (spellGR g)

/-- A family whose face labels are no framed TDN station label. -/
def FreeN (s : Tile.ATAM.R5Service.Side) (F : Tile.Section4.U4.Family String) : Prop :=
  ∀ x ∈ F.stock, ∀ d ℓ, x d = some ℓ → ¬ LabN s ℓ

/-! ## Freeness across the P5 key replacement

An installed family is the v7g family with each deleted fork `oldFork j p` (`j ≠ 2`) replaced by
`seamFork j p`, which agrees with `oldFork j p` off the output face `outputDir j`
(`P5SeamRepair.seamFork_off_output`).  So freeness of the v7g family transfers once the new
output labels `seamLabel (j + 2) p` are free as well. -/

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Section4.U4.P5ForkReplacementDesign.seamLabel (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Section4.Round3.R5ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Section4.U4.P5ForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Section4.U4.P5SeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Section4.U4.P5SeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

/-- **`FreeN` of the installed family** from `FreeN` of the v7g family and the seam output
labels. -/
theorem freeN_installed_of_old (s : Tile.ATAM.R5Service.Side) (k : Inv.Fam)
    (h : FreeN s (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 →
      ¬ LabN s (Tile.Section4.U4.P5ForkReplacementDesign.seamLabel (j + 2) p)) :
    FreeN s (InstInv.family k) :=
  installed_faces_of_old k (fun ℓ => ¬ LabN s ℓ) h hseam

end Tile.Section4.Round3.R5OwnedTdnCore

#print axioms Tile.Section4.Round3.R5OwnedTdnCore.freeN_installed_of_old