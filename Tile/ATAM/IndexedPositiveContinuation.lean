/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Replay
import Mathlib.Data.List.OfFn

/-!
# Indexed positive continuations

This module adapts a finite table indexed by `Fin (n + 1)` to the public
collision-free replay theorem.  Index zero is an already occupied parent;
the generated chronological list contains exactly indices one through `n`.

The adapter carries only the hypotheses needed by positive path replay:
temperature one, one positive predecessor bond per edge, inventory membership,
initial tail vacancy, and distinct positions.  It introduces no receiver,
frontier, or uniqueness condition.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Convert pointwise consecutive edges of an indexed tuple into the labeled
path consumed by `placementRunPositivePath`. -/
private theorem positiveLabeledPath_ofFn_succ
    {PortState : Type*} {n : ℕ}
    (law : Model.InteractionLaw PortState)
    (nodeAt : Fin n.succ →
      Geometry.Position d × TileType d PortState)
    (hedge : ∀ i : Fin n,
      PositiveRouteStep law
        (nodeAt i.castSucc) (nodeAt i.succ)) :
    PositiveLabeledPath law (nodeAt 0)
      (List.ofFn fun i : Fin n => nodeAt i.succ) := by
  induction n with
  | zero =>
      simpa using
        (PositiveLabeledPath.nil (law := law) (nodeAt 0))
  | succ n ih =>
      have hfirst :
          PositiveRouteStep law (nodeAt 0)
            (nodeAt (0 : Fin n.succ).succ) := by
        simpa only [Fin.castSucc_zero] using
          hedge (0 : Fin n.succ)
      have hrest :
          PositiveLabeledPath law
            (nodeAt (0 : Fin n.succ).succ)
            (List.ofFn fun i : Fin n => nodeAt i.succ.succ) := by
        apply ih
          (nodeAt := fun j : Fin n.succ => nodeAt j.succ)
        intro i
        simpa only [Fin.castSucc_succ] using hedge i.succ
      rw [List.ofFn_succ]
      exact PositiveLabeledPath.cons hfirst hrest

/-- Occurrences `1,…,n` as labeled replay nodes. -/
def indexedContinuationNodes {n : ℕ}
    (positionAt : Fin n.succ → Geometry.Position d)
    (tileAt : Fin n.succ → TileType d (GluePort Label)) :
    List (Geometry.Position d × TileType d (GluePort Label)) :=
  List.ofFn fun i : Fin n =>
    (positionAt i.succ, tileAt i.succ)

/-- Occurrences `1,…,n` in exact `PlacementRun` syntax. -/
def indexedContinuationPlacements (S : System d Label)
    {n : ℕ}
    (positionAt : Fin n.succ → Geometry.Position d)
    (tileAt : Fin n.succ → TileType d (GluePort Label)) :
    List S.Placement :=
  (indexedContinuationNodes positionAt tileAt).map
    (placementOfNode S)

/-- Replay occurrences `1,…,n` after occurrence zero is present.

All later vacancy induction is delegated to `placementRunPositivePath`; this
theorem only converts the indexed edge, stock, and vacancy tables to its list
interface. -/
theorem placementRun_indexedPositiveContinuation
    {n : ℕ} (S : System d Label)
    (positionAt : Fin n.succ → Geometry.Position d)
    (tileAt : Fin n.succ → TileType d (GluePort Label))
    (current : S.State)
    (htemperature : S.TemperatureOne)
    (hzero : current.1 (positionAt 0) = some (tileAt 0))
    (hpositions : (List.ofFn positionAt).Nodup)
    (hinventory : ∀ i : Fin n,
      tileAt i.succ ∈ S.tileSet)
    (hvacant : ∀ i : Fin n,
      Configuration.Vacant current.1 (positionAt i.succ))
    (hedge : ∀ i : Fin n,
      PositiveRouteStep S.glue.interactionLaw
        (positionAt i.castSucc, tileAt i.castSucc)
        (positionAt i.succ, tileAt i.succ)) :
    ∃ finish : S.State,
      S.PlacementRun current
          (indexedContinuationPlacements S positionAt tileAt) finish ∧
        ∀ i : Fin n,
          finish.1 (positionAt i.succ) = some (tileAt i.succ) := by
  have hchain :
      PositiveLabeledPath S.glue.interactionLaw
        (positionAt 0, tileAt 0)
        (indexedContinuationNodes positionAt tileAt) := by
    exact positiveLabeledPath_ofFn_succ
      S.glue.interactionLaw
      (fun i => (positionAt i, tileAt i)) hedge

  have htailPositionNodup :
      (List.ofFn fun i : Fin n => positionAt i.succ).Nodup := by
    have hall := hpositions
    rw [List.ofFn_succ] at hall
    exact (List.nodup_cons.mp hall).2

  have htailNodup :
      ((indexedContinuationNodes positionAt tileAt).map Prod.fst).Nodup := by
    simpa [indexedContinuationNodes, Function.comp_def]
      using htailPositionNodup

  have htailInventory :
      ∀ node ∈ indexedContinuationNodes positionAt tileAt,
        node.2 ∈ S.tileSet := by
    intro node hnode
    rw [indexedContinuationNodes, List.mem_ofFn] at hnode
    rcases hnode with ⟨i, rfl⟩
    exact hinventory i

  have htailVacant :
      ∀ node ∈ indexedContinuationNodes positionAt tileAt,
        Configuration.Vacant current.1 node.1 := by
    intro node hnode
    rw [indexedContinuationNodes, List.mem_ofFn] at hnode
    rcases hnode with ⟨i, rfl⟩
    exact hvacant i

  rcases placementRunPositivePath S htemperature current
      (positionAt 0, tileAt 0)
      (indexedContinuationNodes positionAt tileAt)
      hzero hchain htailNodup htailInventory htailVacant with
    ⟨finish, hrun, hvalues, _⟩
  refine ⟨finish, ?_, ?_⟩
  · simpa [indexedContinuationPlacements] using hrun
  · intro i
    apply hvalues (positionAt i.succ, tileAt i.succ)
    rw [indexedContinuationNodes, List.mem_ofFn]
    exact ⟨i, rfl⟩

/-- Append an indexed positive continuation to an already checked prefix run. -/
theorem PlacementRun.append_indexedPositiveContinuation
    {n : ℕ} (S : System d Label)
    {before current : S.State}
    {leading : List S.Placement}
    (prefixRun : S.PlacementRun before leading current)
    (positionAt : Fin n.succ → Geometry.Position d)
    (tileAt : Fin n.succ → TileType d (GluePort Label))
    (htemperature : S.TemperatureOne)
    (hzero : current.1 (positionAt 0) = some (tileAt 0))
    (hpositions : (List.ofFn positionAt).Nodup)
    (hinventory : ∀ i : Fin n,
      tileAt i.succ ∈ S.tileSet)
    (hvacant : ∀ i : Fin n,
      Configuration.Vacant current.1 (positionAt i.succ))
    (hedge : ∀ i : Fin n,
      PositiveRouteStep S.glue.interactionLaw
        (positionAt i.castSucc, tileAt i.castSucc)
        (positionAt i.succ, tileAt i.succ)) :
    ∃ finish : S.State,
      S.PlacementRun before
          (leading ++ indexedContinuationPlacements S positionAt tileAt)
          finish ∧
        ∀ i : Fin n,
          finish.1 (positionAt i.succ) = some (tileAt i.succ) := by
  rcases placementRun_indexedPositiveContinuation
      S positionAt tileAt current htemperature hzero hpositions
      hinventory hvacant hedge with
    ⟨finish, htail, hvalues⟩
  exact ⟨finish, prefixRun.append S htail, hvalues⟩

/-- If tail sites are vacant just before occurrence zero, full position
nodup preserves their vacancy across that one attachment. -/
theorem tailVacant_after_attach_zero
    {n : ℕ} (S : System d Label)
    (positionAt : Fin n.succ → Geometry.Position d)
    (tileAt : Fin n.succ → TileType d (GluePort Label))
    (before : S.State)
    (hpositions : (List.ofFn positionAt).Nodup)
    (hzeroAttach : S.CanAttach before (positionAt 0) (tileAt 0))
    (htailBefore : ∀ i : Fin n,
      Configuration.Vacant before.1 (positionAt i.succ)) :
    ∀ i : Fin n,
      Configuration.Vacant
        (S.attachState before (positionAt 0) (tileAt 0) hzeroAttach).1
        (positionAt i.succ) := by
  have hall := hpositions
  rw [List.ofFn_succ] at hall
  intro i
  have hne : positionAt i.succ ≠ positionAt 0 := by
    intro heq
    exact (List.nodup_cons.mp hall).1
      ((List.mem_ofFn).2 ⟨i, heq⟩)
  rw [S.attachState_val]
  unfold Configuration.Vacant
  rw [Configuration.place_of_ne before.1 (tileAt 0) hne]
  exact htailBefore i

#check placementRun_indexedPositiveContinuation
#check PlacementRun.append_indexedPositiveContinuation
#check tailVacant_after_attach_zero

#print axioms placementRun_indexedPositiveContinuation
#print axioms PlacementRun.append_indexedPositiveContinuation
#print axioms tailVacant_after_attach_zero

end System
end ATAM
end Tile
