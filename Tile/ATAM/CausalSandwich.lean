/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.CausalProjection

@[expose] public section


/-!
# Finite causal sandwiches

This file packages the finite causal-projection theorem as an interval between
one source state and one realized state.  A sandwich remembers the genuine
placement run obtained by retaining selected source occurrences, its inclusion
in the realized assembly, and the genuine finite production that replays all
skipped source events.

This is only a finite-history interface.  It introduces no transition system
and makes no construction-specific claim about semantic closure, decoding,
branch identity, or infinite runs.  Those properties must be supplied by later
clients when they choose the retained occurrence set.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Source--core--realization intervals -/

/-- A finite causal sandwich records a retained source-order subtrace together
with its exact physical position between the source and the original realized
state.  The final field certifies that every omitted source event can still be
replayed from the retained core. -/
structure FiniteCausalSandwich {S : System d Label}
    {start realization : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements realization)
    (keep : Finset (S.PlacementOccurrence placements)) where
  /-- The state reached after replaying exactly the retained occurrences. -/
  core : S.State
  /-- The retained occurrences form a genuine placement run in their original
  source order. -/
  retainedRun : S.PlacementRun start
    (S.retainedPlacements placements keep) core
  /-- Every tile in the retained core occurs in the original realization. -/
  belowRealization :
    Configuration.IsSubconfiguration core.1 realization.1
  /-- The omitted source events can be replayed to recover the exact original
  realization. -/
  replayToRealization : S.FiniteProduces core realization

namespace FiniteCausalSandwich

/-- The retained source-order run gives the lower reachability edge of the
source--core--realization interval in the system's finite-production
relation. -/
theorem sourceToCore {S : System d Label}
    {start realization : S.State} {placements : List S.Placement}
    {run : S.PlacementRun start placements realization}
    {keep : Finset (S.PlacementOccurrence placements)}
    (sandwich : S.FiniteCausalSandwich run keep) :
    S.FiniteProduces start sandwich.core :=
  sandwich.retainedRun.toFiniteProduces S

end FiniteCausalSandwich

namespace PlacementRun

/-- Physical support closure is sufficient to place a retained core between
the source and realization of a finite placement run.  Semantic dependencies
are not used by this generic attachment argument. -/
theorem exists_finiteCausalSandwich_of_supportClosed (S : System d Label)
    {start realization : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements realization)
    (certificate : S.PlacementDependencyCertificate run)
    (keep : Finset (S.PlacementOccurrence placements))
    (hkeep : certificate.SupportClosed keep) :
    Nonempty (S.FiniteCausalSandwich run keep) := by
  rcases run.exists_projection_of_supportClosed S certificate keep hkeep with
    ⟨projection⟩
  exact ⟨{
    core := projection.state
    retainedRun := projection.projectedRun
    belowRealization := projection.belowSource
    replayToRealization := projection.replaySourceFinish
  }⟩

/-- Full dependency downward closure yields a finite causal sandwich by first
forgetting the semantic edges and retaining the certified physical supports.
The resulting core still follows the selected occurrences in source order. -/
theorem exists_finiteCausalSandwich (S : System d Label)
    {start realization : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements realization)
    (certificate : S.PlacementDependencyCertificate run)
    (keep : Finset (S.PlacementOccurrence placements))
    (hkeep : certificate.DownwardClosed keep) :
    Nonempty (S.FiniteCausalSandwich run keep) :=
  run.exists_finiteCausalSandwich_of_supportClosed S certificate keep
    hkeep.supportClosed

end PlacementRun

end System
end ATAM
end Tile
