/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Inventory

@[expose] public section


/-!
# Face-sensitive label ownership

The generic core of the source analysis: source-generator face-label contracts restrict an
inventory fibre to any proved owner upper bound. Multiple owners retain their
full family fibres, allowing intentional shared labels. This module supplies
neither an R5 registry nor concrete family contracts or consumer owner bounds.
-/

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- Every nonblank generator face satisfies a direction-sensitive label grammar.
The contract refers to the source generator and leaves blank faces unrestricted. -/
def FaceLabelsIn {Label : Type} (F : Family Label)
    (P : Direction 3 → Label → Prop) : Prop :=
  ∀ (i : F.Index) (e : Direction 3) (l : Label),
    F.gen i e = some l → P e l

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

#print axioms Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn

end Tile.Construction.Family
