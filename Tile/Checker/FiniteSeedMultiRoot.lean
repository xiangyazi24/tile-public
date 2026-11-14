/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedFlatWalk

@[expose] public section


/-!
# Many components, each anchored in the old seed

A real program seed carries one scaffold per candidate of each owner, so the
extension is not one tree hanging off one socket but a family of trees, each
hanging off its own.  Connectivity still follows, because every anchor already
lies in the old seed and the old seed is connected: any two cells of the
extension reach their own anchors, the anchors reach each other, and the
transport of the old binding graph into the new one carries the middle of the
path.

`bindingConnected_of_root_walks` is `bindingConnected_of_root_walk` for a list
of components at once.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
/-- **Extend a binding-connected assembly by a family of checked rooted
walks.**  Each component starts at a cell of the old assembly. -/
theorem bindingConnected_of_root_walks
    {law : Model.InteractionLaw (GluePort Label)}
    {rootSeed largeSeed : RawAssembly d (GluePort Label)}
    {anchor : Geometry.Position d}
    {comps : List (Geometry.Position d × List (Geometry.Position d) × List (ParentStep d))}
    (hsub : Configuration.IsSubconfiguration rootSeed largeSeed)
    (hrootConnected : BindingConnected law rootSeed)
    (hanchor : anchor ∈ rootSeed.support)
    (hanchors : ∀ c ∈ comps, c.1 ∈ rootSeed.support)
    (hwalks : ∀ c ∈ comps, walkOKB law largeSeed {c.1} c.2.1 c.2.2 = true)
    (hcover : ∀ position ∈ largeSeed.support,
      position ∈ rootSeed.support ∨ ∃ c ∈ comps, position ∈ c.2.1) :
    BindingConnected law largeSeed := by
  have hold : ∀ x ∈ rootSeed.support,
      Relation.ReflTransGen
        (Geometry.RestrictedEdge (Bonded law largeSeed) largeSeed.support) anchor x := by
    intro x hx
    exact Relation.ReflTransGen.mono (restrictedBonded_mono hsub) anchor x
      (hrootConnected hanchor hx)
  have hreaches : ∀ position ∈ largeSeed.support,
      Relation.ReflTransGen
        (Geometry.RestrictedEdge (Bonded law largeSeed) largeSeed.support)
        anchor position := by
    intro position hposition
    rcases hcover position hposition with hin | ⟨c, hc, hmem⟩
    · exact hold position hin
    · have hinv : ReachInvariant law largeSeed c.1 {c.1} := by
        intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact ⟨hsub.support_mono (hanchors c hc), Relation.ReflTransGen.refl⟩
      have hchild := walkOKB_reaches hinv (hwalks c hc) position hmem
      exact (hold c.1 (hanchors c hc)).trans hchild.2
  intro first hfirst second hsecond
  have hfirstAnchor := Geometry.reflTransGen_symm_of_symm
    (fun _ _ edge => ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
    (hreaches first hfirst)
  exact hfirstAnchor.trans (hreaches second hsecond)

#print axioms bindingConnected_of_root_walks

end Tile.Checker.FiniteSeed
