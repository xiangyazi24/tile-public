/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossSplit

@[expose] public section


/-!
# Generated kind of each R5 crossing site

The five symbolic crossing sites select three TDN legs and two TRAVEL legs
from the actual 24-leg generator role table. This is the source bridge needed
before applying a local shape certificate to a crossing cell.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossSiteKinds

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (Site)
open Tile.Section4.Round3.R5ChainCrossSplit (siteLeg)
open Tile.Section4.Round3.R5ChainCrossSplit (passTemplates)
open Tile.Section4.Round3.R5ChainTemplatesAll (genBoxes)
open Tile.Section4.Round3.RetentionR5Home (leg place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice portOwn)
open Tile.Section4.Round3.R5ChainTemplatesGen
open Tile.Section4.Round3.R5ChainFootprint

/-- The generated role attached to each of the five crossing sites. -/
def siteTag : Site → GenKind
  | .c0tdn | .c1tdn | .c3tdn => .tdn
  | .c3stage4 | .c3stage5 => .travel

/-- A crossing site's leg cannot be matched to a different generator role. -/
theorem siteLeg_role_kind (n : ℕ) (s : Site) {k : GenKind}
    (h : (siteLeg n s, k) ∈ chainRoles n) : k = siteTag s := by
  cases s <;>
    simp [siteTag, siteLeg, chainRoles, chain0, chain1, chain3,
      kinds0, kinds1, kinds3] at h ⊢ <;>
    tauto

/-- The actual pass template at a crossing site has exactly that site's
generated kind; no other generator family is hidden in its cell set. -/
theorem passTemplates_site_kind (n : ℕ) (s : Site) (i : ℤ)
    {u : Tile.Section4.Round3.ScaleR5.Pt}
    (hu : u ∈ (passTemplates n).cells s i) :
    u ∈ kindCells n (genBoxes n) (siteTag s) i := by
  change (∃ k, (siteLeg n s, k) ∈ chainRoles n ∧
    u ∈ kindCells n (genBoxes n) k i) at hu
  obtain ⟨k, hk, hv⟩ := hu
  rw [siteLeg_role_kind n s hk] at hv
  exact hv

/-- Every *actual* crossing cell comes from one of the five site legs, with
that site's exact generated kind and one of the four side orientations. -/
theorem crossCells_site_kind (n : ℕ) (b : Tile.ATAM.R5Service.Macro)
    {p : Tile.ATAM.R5Service.Cell}
    (hp : p ∈ Tile.Section4.Round3.R5ServiceModel.crossCells n (passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Tile.Section4.Round3.ScaleR5.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ kindCells n (genBoxes n) (siteTag s) i ∧
      p = place n (slice.embed b) side ((leg n s).place i u) ∧
      ∀ c, p ∉ portOwn n c := by
  obtain ⟨⟨⟨side, s, i, hlo, hhi, u, hu, hplace⟩, _⟩, hport⟩ := hp
  exact ⟨side, s, i, u, hlo, hhi, passTemplates_site_kind n s i hu,
    hplace, hport⟩

end Tile.Section4.Round3.R5ChainCrossSiteKinds

#print axioms Tile.Section4.Round3.R5ChainCrossSiteKinds.siteLeg_role_kind
#print axioms Tile.Section4.Round3.R5ChainCrossSiteKinds.passTemplates_site_kind
#print axioms Tile.Section4.Round3.R5ChainCrossSiteKinds.crossCells_site_kind
