/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory

@[expose] public section


/-!
# Face-sensitive label ownership

The generic core of the source analysis: source-generator face-label contracts restrict an
inventory fibre to any proved owner upper bound. Multiple owners retain their
full family fibres, allowing intentional shared labels. This module supplies
neither an R5 registry nor concrete family contracts or consumer owner bounds.
-/

set_option autoImplicit false

namespace Tile.Section4.U4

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
  obtain ⟨hs, he⟩ := Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

namespace Inventory

/-- Source face-label contracts restrict the inventory fibre to a supplied owner
upper bound. This filters `fibre_eq_biUnion` using generator provenance; it does
not require unique ownership or identify tiles from different owner families. -/
theorem fibre_eq_ownerBiUnion
    {Label : Type} [DecidableEq Label]
    (I : Inventory Label) [DecidableEq I.Fam]
    (P : I.Fam → Direction 3 → Label → Prop)
    (hP : ∀ f, (I.family f).FaceLabelsIn (P f))
    (owners : Finset I.Fam)
    (e : Direction 3) (l : Label)
    (howners : ∀ f, P f e l → f ∈ owners) :
    I.fibre e (some l) =
      owners.biUnion (fun f => (I.family f).fibre e (some l)) := by
  rw [Inventory.fibre_eq_biUnion I e (some l)]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, ht⟩
    have hp : P f e l := by
      obtain ⟨hs, he⟩ := Family.mem_fibre.mp ht
      obtain ⟨i, hi⟩ := Family.mem_stock.mp hs
      apply hP f i e l
      rw [hi]
      exact he
    exact ⟨f, howners f hp, ht⟩
  · rintro ⟨f, _, ht⟩
    exact ⟨f, ht⟩

end Inventory

#print axioms Family.fibre_eq_empty_of_faceLabelsIn
#print axioms Inventory.fibre_eq_ownerBiUnion

end Tile.Section4.U4
