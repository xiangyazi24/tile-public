/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedCertificate

@[expose] public section


/-!
# Root-component extensions checked by a relative positive-bond walk

A large compiler seed often contains an already certified root component and
a target-dependent finite tree attached to one root cell.  Rechecking a
spanning tree over the entire old component is unnecessary.  This file turns a
successful `walkOKB` for only the new positions into binding connectivity of
the union, provided every large-seed position belongs either to the old
component or to the checked child list.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
/-- Extend one binding-connected root component by a checked rooted walk.
The old binding graph is transported through the raw-assembly inclusion; the
walk begins at one occupied old anchor and covers only the new support. -/
theorem bindingConnected_of_root_walk
    {law : Model.InteractionLaw (GluePort Label)}
    {rootSeed largeSeed : RawAssembly d (GluePort Label)}
    {anchor : Geometry.Position d}
    {children : List (Geometry.Position d)}
    {parents : List (ParentStep d)}
    (hsub : Configuration.IsSubconfiguration rootSeed largeSeed)
    (hrootConnected : BindingConnected law rootSeed)
    (hanchor : anchor ∈ rootSeed.support)
    (hwalk : walkOKB law largeSeed {anchor} children parents = true)
    (hcover : ∀ position ∈ largeSeed.support,
      position ∈ rootSeed.support ∨ position ∈ children) :
    BindingConnected law largeSeed := by
  have hinvariant : ReachInvariant law largeSeed anchor {anchor} := by
    intro position hposition
    simp only [Finset.mem_singleton] at hposition
    subst position
    exact ⟨hsub.support_mono hanchor, Relation.ReflTransGen.refl⟩
  have hchildren := walkOKB_reaches hinvariant hwalk
  have hreaches : ∀ position ∈ largeSeed.support,
      Relation.ReflTransGen
        (Geometry.RestrictedEdge (Bonded law largeSeed) largeSeed.support)
        anchor position := by
    intro position hposition
    rcases hcover position hposition with hold | hchild
    · exact Relation.ReflTransGen.mono (restrictedBonded_mono hsub)
        anchor position (hrootConnected hanchor hold)
    · exact (hchildren position hchild).2
  intro first hfirst second hsecond
  have hfirstAnchor := Geometry.reflTransGen_symm_of_symm
    (fun _ _ edge => ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
    (hreaches first hfirst)
  exact hfirstAnchor.trans (hreaches second hsecond)

end Tile.Checker.FiniteSeed
