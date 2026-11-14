/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.DeletedFuture
public import Tile.ATAM.OmegaKeptSupportProjection

@[expose] public section


/-!
# Deleting a causally closed future from an omega history

`Tile/ATAM/DeletedFuture.lean` translates "delete a causally closed future"
into the finite kept-support restriction: fix the temperature-one chosen
support, call `D` growth closed when whatever that choice carries out of `D`
stays in `D`, and read off that the realization support minus `D` is
kept-support closed.

This file is the omega dual.  The omega side also fixes its chosen support
once, on the global clock (`OmegaPlacementSupportCertificate.ofTemperatureOne`),
so the same translation works verbatim: an initial parent is a cell of the
source, where `hsource` says the source is undeleted, and a prior parent that
were deleted would have dragged the child into `D` by growth closure.

The two halves are then combined into a `Produces`-level theorem.  A walk-back
needs both because `S.Produces` is the union of finite histories and omega
limits, and a construction does not get to choose which branch its realization
came from: `exists_restrictionCore_of_growthClosed` asks for the growth-closure
sentence on each branch and returns a legal intermediate core with support
exactly `realization.support \ D`.

## Contents

* `OmegaPlacementTrace.supportIndex` - the globally chosen supporting
  occurrence of a child;
* `OmegaPlacementTrace.GrowthClosed` - deleted cells carry nothing out;
* `OmegaPlacementTrace.keptSupportClosed_diff_of_growthClosed` - the omega
  complement is kept-support closed;
* `Produces.exists_restrictionCore_of_growthClosed` - finite and omega
  combined.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System
namespace OmegaCausalProjection

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label}
  {start : S.State} {source : S.OmegaSequence start}

namespace OmegaPlacementTrace

/-- The globally chosen supporting occurrence of `child`, when that parent is
an earlier placement rather than a cell of the source. -/
noncomputable def supportIndex (trace : OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne) (child : ℕ) : Option ℕ :=
  ((OmegaPlacementSupportCertificate.ofTemperatureOne trace htemperature).support
    child).parent.occurrence?

/-- **Growth closure.**  Whatever the globally chosen support carries out of
`D` stays in `D`. -/
def GrowthClosed (trace : OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne) (D : Set (Geometry.Position d)) : Prop :=
  ∀ (child parent : ℕ),
    trace.supportIndex htemperature child = some parent →
      (trace.placement parent).position ∈ D →
        (trace.placement child).position ∈ D

/-- **The omega complement of a growth-closed deletion is kept-support
closed.**  An initial parent is a cell of the source, which `hsource` keeps
undeleted; a prior parent that were deleted would have carried the child into
`D`, and the child is not in `D`. -/
theorem keptSupportClosed_diff_of_growthClosed
    (trace : OmegaPlacementTrace S source) (htemperature : S.TemperatureOne)
    (D : Set (Geometry.Position d))
    (hsource : ∀ cell ∈ start.1.support, cell ∉ D)
    (hD : trace.GrowthClosed htemperature D) :
    trace.KeptSupportClosed ((source.limitState S).1.support \ D) := by
  classical
  intro child hchild
  refine ⟨(OmegaPlacementSupportCertificate.ofTemperatureOne trace htemperature).support
    child, ?_⟩
  set edge := (OmegaPlacementSupportCertificate.ofTemperatureOne trace htemperature).support
    child with hedge
  cases hparent : edge.parent with
  | initial node present =>
      change node.1 ∈ (source.limitState S).1.support \ D
      refine ⟨?_, hsource node.1 ?_⟩
      · have hlim : (source.limitState S).1 node.1 = some node.2 := by
          simpa only [OmegaSequence.limitState_val] using
            source.stage_le_limitRaw S 0 node.1 node.2
              (by simpa [source.start] using present)
        rw [Configuration.mem_support, hlim]
        exact Option.some_ne_none node.2
      · rw [Configuration.mem_support, present]
        exact Option.some_ne_none node.2
  | prior occurrence before =>
      have hocc : trace.supportIndex htemperature child = some occurrence := by
        unfold supportIndex
        rw [← hedge, hparent]
        rfl
      change (trace.placement occurrence).position ∈
        (source.limitState S).1.support \ D
      refine ⟨?_, ?_⟩
      · have hmem : trace.placement occurrence ∈
            trace.prefixPlacements (occurrence + 1) := by
          rw [← trace.prefixPlacements_get (occurrence + 1)
            ⟨occurrence, by simp⟩]
          exact List.get_mem _ _
        have hstage : (source.state (occurrence + 1)).1
            (trace.placement occurrence).position =
              some (trace.placement occurrence).tile :=
          PlacementRun.final_value_of_mem S (trace.prefixRun (occurrence + 1)) hmem
        have hlim : (source.limitState S).1 (trace.placement occurrence).position =
            some (trace.placement occurrence).tile := by
          simpa only [OmegaSequence.limitState_val] using
            source.stage_le_limitRaw S (occurrence + 1) _ _ hstage
        rw [Configuration.mem_support, hlim]
        exact Option.some_ne_none _
      · intro hmem
        exact hchild.2 (hD child occurrence hocc hmem)

end OmegaPlacementTrace

/-- **Causal restriction from a growth-closed deletion, finite or omega.**
The walk-back names the deleted future `D` once; this theorem asks for the
growth-closure sentence on the finite branch and on the omega branch, and
returns a legal core with support exactly the undeleted part of the
realization. -/
theorem Produces.exists_restrictionCore_of_growthClosed
    (S : System d Label) (htemperature : S.TemperatureOne)
    {source realization : S.State}
    (h : S.Produces source realization) (D : Set (Geometry.Position d))
    (hsource : ∀ cell ∈ source.1.support, cell ∉ D)
    (hfinite : ∀ {placements : List S.Placement}
      (run : S.PlacementRun source placements realization),
        run.GrowthClosed S htemperature D)
    (homega : ∀ (run : S.OmegaSequence source)
        (trace : OmegaPlacementTrace S run),
        run.limitState S = realization → trace.GrowthClosed htemperature D) :
    ∃ core : S.State, S.Produces source core ∧
      Configuration.IsSubconfiguration core.1 realization.1 ∧
        core.1.support = realization.1.support \ D ∧ S.Produces core realization := by
  refine OmegaCausalProjection.Produces.exists_restrictionCore S htemperature h
    (realization.1.support \ D) ?_ Set.sdiff_subset ?_ ?_
  · intro cell hcell
    refine ⟨?_, hsource cell hcell⟩
    rw [Configuration.mem_support]
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
      ((Configuration.mem_support _ _).mp hcell)
    rw [Produces.isSubconfiguration S h cell t ht]
    exact Option.some_ne_none t
  · intro placements run
    exact run.keptSupportClosed_diff_of_growthClosed S htemperature D hsource
      (hfinite run)
  · intro run trace hres
    have hclosed := trace.keptSupportClosed_diff_of_growthClosed htemperature D
      hsource (homega run trace hres)
    rwa [hres] at hclosed

end OmegaCausalProjection
end System
end ATAM
end Tile

namespace Tile.ATAM.System.OmegaCausalProjection
#print axioms OmegaPlacementTrace.supportIndex
#print axioms OmegaPlacementTrace.GrowthClosed
#print axioms OmegaPlacementTrace.keptSupportClosed_diff_of_growthClosed
#print axioms Produces.exists_restrictionCore_of_growthClosed
end Tile.ATAM.System.OmegaCausalProjection
