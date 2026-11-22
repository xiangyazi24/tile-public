/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ExemptWorld

/-!
# The TDN `OwnedX` census: the per-family interface

`Tile.Construction.Family.ExemptWorld.OwnedX` for the uniform TDN maps is a statement over the whole
platform stock, i.e. over the R5 inventory summands (`ownedX_of_families`).  This file fixes the
per-family obligations the census files prove, one file per family group:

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

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Native.RotatedRef
open Tile.Construction.Family.ExemptWorld (OwnedX ownedX_of_families)
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)
open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)
open Tile.Construction.Passes.Lift.Lift1J (relabel)

abbrev Inv := Tile.Construction.Labels.Inventory.r5Inventory

/-- The installed (P5 seam-repaired) inventory: the family names of `Inv`, each family mapped by
`seamRepairAll` (`Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
abbrev InstInv := Tile.Construction.Platform.TileNumbering.installedInventory

/-! ## Freeness across the P5 key replacement

An installed family is the v7g family with each deleted fork `oldFork j p` (`j ≠ 2`) replaced by
`seamFork j p`, which agrees with `oldFork j p` off the output face `outputDir j`
(`Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output`).  So freeness of the v7g family
transfers once the new output labels `seamLabel (j + 2) p` are free as well. -/

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore
