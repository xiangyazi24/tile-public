/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.KeptSupportProjection

@[expose] public section


/-!
# Deleting a causally closed future

`PlacementRun.KeptSupportClosed` is stated positively: every occurrence at a
kept cell must have an earlier kept support.  A construction that wants to walk
a state back does not think that way.  It thinks: *delete this cell, and
everything that grew out of it.*

The two are complementary, and this file is the translation.  Fix the
temperature-one support choice -- at temperature one every placement has a
single sufficient bond, so the choice exists -- and call a set of cells `D`
*growth closed* when whatever that choice supports from inside `D` is itself in
`D`.  Then the complement of `D` is kept-support closed, provided `D` misses the
source.

The gain is the direction of the quantifier.  Growth closure is a statement
about what a deleted cell can carry; kept-support closure is a statement about
every surviving cell.  For the Section 4 walk-back the deleted set is the
claimed centre of an undecoded macroblock together with the return path, the
`L1` climb and the partial selection row that grew out of it, and growth closure
is exactly the sentence "nothing outside that grew from the claim".

Nothing here is about anchors or blocks; the file is general.
-/

namespace Tile
namespace ATAM
namespace System
namespace PlacementRun

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
  (S : System d Label) {source realization : S.State} {placements : List S.Placement}

/-- The occurrence chosen to support `child`, when the chosen parent is an
earlier placement rather than a cell of the source. -/
noncomputable def supportOccurrence
    (run : S.PlacementRun source placements realization) (htemperature : S.TemperatureOne)
    (child : S.PlacementOccurrence placements) :
    Option (S.PlacementOccurrence placements) :=
  ((run.supportCertificate_of_temperatureOne S htemperature).support child).parent.occurrence?

/-- **Growth closure.**  Whatever the chosen support carries out of `D` stays in
`D`. -/
def GrowthClosed (run : S.PlacementRun source placements realization)
    (htemperature : S.TemperatureOne) (D : Set (Geometry.Position d)) : Prop :=
  ∀ (child parent : S.PlacementOccurrence placements),
    run.supportOccurrence S htemperature child = some parent →
      parent.node.1 ∈ D → child.node.1 ∈ D

/-- **The complement of a growth-closed set is kept-support closed.**

Read the two cases of the chosen parent.  An initial parent is a cell of the
source, and `hsource` says the source is undeleted.  An earlier placement that
were deleted would have carried the child into `D` by growth closure, and the
child is not in `D`. -/
theorem keptSupportClosed_compl_of_growthClosed
    (run : S.PlacementRun source placements realization) (htemperature : S.TemperatureOne)
    (D : Set (Geometry.Position d))
    (hsource : ∀ cell ∈ source.1.support, cell ∉ D)
    (hD : run.GrowthClosed S htemperature D) :
    run.KeptSupportClosed S {cell | cell ∉ D} := by
  classical
  intro child hchild
  simp only [Set.mem_setOf_eq] at hchild
  refine ⟨(run.supportCertificate_of_temperatureOne S htemperature).support child, ?_⟩
  simp only [Set.mem_setOf_eq]
  set edge := (run.supportCertificate_of_temperatureOne S htemperature).support child with hedge
  cases hparent : edge.parent with
  | initial node present =>
    change node.1 ∉ D
    refine hsource node.1 ?_
    rw [Configuration.mem_support, present]
    exact Option.some_ne_none node.2
  | prior occurrence before =>
    have hocc : run.supportOccurrence S htemperature child = some occurrence := by
      unfold supportOccurrence
      rw [← hedge, hparent]
      rfl
    change occurrence.node.1 ∉ D
    intro hmem
    exact hchild (hD child occurrence hocc hmem)

/-- **The usable kept set.**  The complement of the deletion inside the
realization's support: the pure complement contains cells no one ever occupied,
which the causal restriction theorem does not want. -/
theorem keptSupportClosed_diff_of_growthClosed
    (run : S.PlacementRun source placements realization) (htemperature : S.TemperatureOne)
    (D : Set (Geometry.Position d))
    (hsource : ∀ cell ∈ source.1.support, cell ∉ D)
    (hD : run.GrowthClosed S htemperature D) :
    run.KeptSupportClosed S (realization.1.support \ D) := by
  classical
  intro child hchild
  refine ⟨(run.supportCertificate_of_temperatureOne S htemperature).support child, ?_⟩
  set edge := (run.supportCertificate_of_temperatureOne S htemperature).support child with hedge
  cases hparent : edge.parent with
  | initial node present =>
    change node.1 ∈ realization.1.support \ D
    have hpresent : realization.1 node.1 = some node.2 :=
      run.isSubconfiguration S _ _ present
    refine ⟨?_, hsource node.1 ?_⟩
    · rw [Configuration.mem_support, hpresent]
      exact Option.some_ne_none node.2
    · rw [Configuration.mem_support, present]
      exact Option.some_ne_none node.2
  | prior occurrence before =>
    have hocc : run.supportOccurrence S htemperature child = some occurrence := by
      unfold supportOccurrence
      rw [← hedge, hparent]
      rfl
    change occurrence.node.1 ∈ realization.1.support \ D
    refine ⟨?_, ?_⟩
    · rw [Configuration.mem_support, run.occurrence_present S occurrence]
      exact Option.some_ne_none occurrence.node.2
    · intro hmem
      exact hchild.2 (hD child occurrence hocc hmem)

/-- **The causal restriction from a growth-closed deletion.**  The construction
names what it deletes; the theorem hands back a legal intermediate state. -/
theorem exists_restrictionCore_of_growthClosed (htemperature : S.TemperatureOne)
    (run : S.PlacementRun source placements realization)
    (D : Set (Geometry.Position d))
    (hsource : ∀ cell ∈ source.1.support, cell ∉ D)
    (hD : run.GrowthClosed S htemperature D) :
    ∃ core : S.State, S.FiniteProduces source core ∧
      Configuration.IsSubconfiguration core.1 realization.1 ∧
        core.1.support = realization.1.support \ D ∧
          S.FiniteProduces core realization := by
  refine run.exists_restrictionCore_of_keptSupportClosed S htemperature _ ?_
    Set.sdiff_subset (run.keptSupportClosed_diff_of_growthClosed S htemperature D hsource hD)
  intro cell hcell
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
    ((Configuration.mem_support _ _).mp hcell)
  refine ⟨?_, hsource cell hcell⟩
  rw [Configuration.mem_support, run.isSubconfiguration S cell t ht]
  exact Option.some_ne_none t

end PlacementRun
end System
end ATAM
end Tile

namespace Tile.ATAM.System.PlacementRun
#check GrowthClosed
#check keptSupportClosed_compl_of_growthClosed
#check keptSupportClosed_diff_of_growthClosed
#check exists_restrictionCore_of_growthClosed

#print axioms keptSupportClosed_compl_of_growthClosed
#print axioms keptSupportClosed_diff_of_growthClosed
#print axioms exists_restrictionCore_of_growthClosed
end Tile.ATAM.System.PlacementRun
