/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun

/-!
# Exact local classifiers for canonical placement plans

These predicates describe a fixed chronological list using the ordinary aTAM
transition system.  They contain no scheduler and make no fairness claim.
The two-sided classifier is the construction-specific obligation: at every
reachable prefix, the enabled placements are exactly the next list entry.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- At every state reached by a prefix of `plan`, each enabled placement is the
syntactic next entry.  At the full prefix the conclusion is impossible, so the
predicate also says that the completed isolated plan has no successor. -/
def CanonicalNext (S : System d Label) (start : S.State)
    (plan : List S.Placement) : Prop :=
  ∀ (leading : List S.Placement) (current : S.State),
    leading <+: plan →
      S.PlacementRun start leading current →
        ∀ (placement : S.Placement),
          S.CanAttach current placement.position placement.tile →
            ∃ trailing, plan = leading ++ placement :: trailing

/-- The exact local candidate equation for a closed canonical plan.  At every
genuine prefix, a placement is enabled if and only if it is the next list
entry.  At the complete plan both sides are false for every placement. -/
def ExactCanonicalCandidates (S : System d Label) (start : S.State)
    (plan : List S.Placement) : Prop :=
  ∀ (leading : List S.Placement) (current : S.State),
    leading <+: plan →
      S.PlacementRun start leading current →
        ∀ (placement : S.Placement),
          S.CanAttach current placement.position placement.tile ↔
            ∃ trailing, plan = leading ++ placement :: trailing

end System
end ATAM
end Tile
