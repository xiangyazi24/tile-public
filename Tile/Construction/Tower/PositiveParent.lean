/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.BirthChain
import Tile.Construction.Invariant.ParentPresent

/-!
# Positive parents exist (Lemma PP)

`docs/r5-sender-fibre-proof.md` §2.2 (E1).  Every nonseed occurrence of every history has a
`PositiveParent`: its finite past enables it
(`Tile.Construction.Invariant.ParentPresent.past_canAttach`), so some neighbour bonds positively
(`System.exists_supporting_neighbour`, any positive temperature). That neighbour is a seed atom or
an earlier placement of the past run (`PlacementRun.start_value_or_exists_placement`), which
`lookup_of_mem_before` names by an earlier rank of the same history.

This discharges the hypothesis `Tile.Construction.Tower.BirthChain.PositiveParentExists`.
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.PositiveParent

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}

/-- A placement of the finite past is an earlier rank of the same history. -/
theorem lookup_of_mem_before (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) {pl : (simulator code hcode hseed).Placement}
    (hmem : pl ∈ history.placementsBefore c) :
    ∃ m, m < history.rank c ∧ history.lookup m = some (pl.position, pl.tile) := by
  cases history with
  | finite placements run =>
    change Fin placements.length at c
    change pl ∈ placements.take c.val at hmem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hlen : (placements.take c.val).length = c.val := by
      rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt c.isLt)
    have hic : i < c.val := hlen ▸ hi
    refine ⟨i, hic, ?_⟩
    change placements[i]?.map (fun pl => (pl.position, pl.tile)) = some (pl.position, pl.tile)
    rw [List.getElem_take] at hget
    rw [List.getElem?_eq_getElem (lt_trans hic c.isLt), hget]
    rfl
  | omega source trace finish_eq =>
    change Nat at c
    change pl ∈ List.ofFn (fun i : Fin c => trace.placement i.1) at hmem
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
    refine ⟨i.1, i.2, ?_⟩
    change some ((trace.placement i.1).position, (trace.placement i.1).tile) = _
    rw [hi]

/-- **Lemma PP.** -/
theorem positiveParent_nonempty (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) : Nonempty (history.PositiveParent c) := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hattach := past_canAttach c past
  obtain ⟨direction, neighbour, hnb, hpos⟩ :=
    (simulator code hcode hseed).exists_supporting_neighbour hattach
  rcases past.run.start_value_or_exists_placement (simulator code hcode hseed) hnb with
    hseedv | ⟨pl, hmem, hplpos, hpltile⟩
  · refine ⟨⟨⟨.seed (Position.translate direction.step (history.placement c).position),
      Position.translate direction.step (history.placement c).position, neighbour,
      ⟨rfl, hseedv⟩, trivial⟩, direction, rfl, hpos⟩⟩
  · obtain ⟨m, hm, hlook⟩ := lookup_of_mem_before history c hmem
    rw [hplpos, hpltile] at hlook
    exact ⟨⟨⟨.birth m, Position.translate direction.step (history.placement c).position,
      neighbour, hlook, hm⟩, direction, rfl, hpos⟩⟩

/-- `Tile.Construction.Tower.BirthChain.PositiveParentExists` holds. -/
theorem positiveParentExists : Tile.Construction.Tower.BirthChain.PositiveParentExists code hcode
    hseed :=
  fun _ history c => positiveParent_nonempty history c

#print axioms lookup_of_mem_before
#print axioms positiveParent_nonempty
#print axioms positiveParentExists

end Tile.Construction.Tower.PositiveParent
