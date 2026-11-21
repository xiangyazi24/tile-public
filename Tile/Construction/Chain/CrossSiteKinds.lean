/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossSplit

@[expose] public section


/-!
# Generated kind of each R5 crossing site

The five symbolic crossing sites select three TDN legs and two TRAVEL legs
from the actual 24-leg generator role table. This is the source bridge needed
before applying a local shape certificate to a crossing cell.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSiteKinds

open Tile.Construction.Chain.RetentionHome (Site)
open Tile.Construction.Chain.CrossSplit (siteLeg)
open Tile.Construction.Chain.CrossSplit (passTemplates)
open Tile.Construction.Chain.TemplatesAll (genBoxes)
open Tile.Construction.Chain.RetentionHome (leg place)
open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)
open Tile.Construction.Chain.Templates
open Tile.Construction.Chain.Footprint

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
    {u : Tile.Construction.Model.Scale.Pt}
    (hu : u ∈ (passTemplates n).cells s i) :
    u ∈ kindCells n (genBoxes n) (siteTag s) i := by
  change (∃ k, (siteLeg n s, k) ∈ chainRoles n ∧
    u ∈ kindCells n (genBoxes n) k i) at hu
  obtain ⟨k, hk, hv⟩ := hu
  rw [siteLeg_role_kind n s hk] at hv
  exact hv

end Tile.Construction.Chain.CrossSiteKinds

#print axioms Tile.Construction.Chain.CrossSiteKinds.siteLeg_role_kind
#print axioms Tile.Construction.Chain.CrossSiteKinds.passTemplates_site_kind
