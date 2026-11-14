/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossSiteKinds

@[expose] public section


/-!
# Exact generated cells of each R5 crossing site

The forward site-kind reduction also has a reverse: every generated cell of
the site's listed kind is in its actual pass template. This preserves source
membership for a potential positive collision witness.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossSiteExact

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (Site)
open Tile.Section4.Round3.R5ChainCrossSplit (siteLeg passTemplates)
open Tile.Section4.Round3.R5ChainCrossSiteKinds (siteTag passTemplates_site_kind)
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.R5ChainTemplatesGen
open Tile.Section4.Round3.R5ChainTemplatesAll (genBoxes)

/-- The advertised generator role really occurs in the source's role table. -/
theorem siteRole_mem (n : ℕ) (s : Site) :
    (siteLeg n s, siteTag s) ∈ chainRoles n := by
  cases s <;>
    simp [siteTag, siteLeg, chainRoles, chain0, chain1, chain3,
      kinds0, kinds1, kinds3]

/-- Exact source membership at each of the five crossing sites, all n and
all legal or illegal pass indices alike (pass range is checked separately). -/
theorem passTemplates_cells_exact (n : ℕ) (s : Site) (i : ℤ)
    (u : ScaleR5.Pt) :
    u ∈ (passTemplates n).cells s i ↔
      u ∈ kindCells n (genBoxes n) (siteTag s) i := by
  constructor
  · exact passTemplates_site_kind n s i
  · intro hu
    change ∃ k, (siteLeg n s, k) ∈ chainRoles n ∧
      u ∈ kindCells n (genBoxes n) k i
    exact ⟨siteTag s, siteRole_mem n s, hu⟩

end Tile.Section4.Round3.R5ChainCrossSiteExact

#print axioms Tile.Section4.Round3.R5ChainCrossSiteExact.siteRole_mem
#print axioms Tile.Section4.Round3.R5ChainCrossSiteExact.passTemplates_cells_exact
