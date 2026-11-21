/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreStart
public import Tile.Construction.Passes.Fan.ExcursionReceivers

@[expose] public section


/-! Source-indexed return receivers for nativeReturnPiece_route. The private
returnPath label recovers the semantic transition and source successor index.
Native patches replace selected faces but do not create returnPath labels. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReturnReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralGuide (toward)
open Tile.Construction.Passes.Fan.StructuralReturn

/-- The four source return polylines do not immediately reverse. -/
theorem no_reverse (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    toward (returnPoint p w i) (predecessor p w i) ≠
      toward (returnPoint p w i) (successor p w i) := by
  decide +revert

/-- The original return row receives its own private path index. -/
theorem incoming_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    returnTile p s b i (toward (returnPoint p (output s b).1 i)
      (predecessor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) i.val)) := by
  simp [returnTile]

/-- An internal original return row emits the successor index. -/
theorem outgoing_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val + 1 < (returnPoints p (output s b).1).length) :
    returnTile p s b i (toward (returnPoint p (output s b).1 i)
      (successor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) (i.val+1))) := by
  simp [returnTile,Ne.symm (no_reverse p (output s b).1 i),hi]

/-- The native return patch can remove a path face, but cannot create one. -/
theorem changed_path_source (p : Parity) (s : State) (b : Bool)
    (j : Fin (returnPoints p (output s b).1).length) (e : Direction 3)
    (tr : Transition) (k : Nat)
    (hf : changedReturnTile p s b j e = some (.north (.returnPath tr k))) :
    returnTile p s b j e = some (.north (.returnPath tr k)) := by
  simp only [changedReturnTile] at hf
  split_ifs at hf <;> try (solve | simp at hf)
  exact hf

/-- Return path labels retain parity, state and the read bit. -/
theorem receiver_label (q p : Parity) (u s : State) (c b : Bool)
    (j : Fin (returnPoints q (output u c).1).length) (e : Direction 3) (k : Nat)
    (hf : returnTile q u c j e = some (.north (.returnPath (transition p s b) k))) :
    q = p ∧ u = s ∧ c = b := by
  simp only [returnTile] at hf
  split_ifs at hf <;> try (solve | simp at hf)
  all_goals
    have h := (NorthPort.returnPath.inj (Label.north.inj (Option.some.inj hf))).1
    exact Tile.Construction.Passes.Fan.StoreStart.transition_key p q s u b c h

/-- The opposite face of an internal producer selects its successor row. -/
theorem receiver_index (p : Parity) (s : State) (b : Bool)
    (i j : Fin (returnPoints p (output s b).1).length)
    (hi : i.val + 1 < (returnPoints p (output s b).1).length)
    (hf : returnTile p s b j
      (toward (returnPoint p (output s b).1 i) (successor p (output s b).1 i)).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1)))) : j.val = i.val+1 := by
  let w := (output s b).1
  let d := toward (returnPoint p w i) (successor p w i)
  change returnTile p s b j d.opposite = _ at hf
  by_cases hin : d.opposite = toward (returnPoint p w j) (predecessor p w j)
  · rw [hin,incoming_face] at hf
    exact (NorthPort.returnPath.inj (Label.north.inj (Option.some.inj hf))).2
  · by_cases hout : d.opposite = toward (returnPoint p w j) (successor p w j)
    · dsimp [w] at hin hout
      simp only [returnTile] at hf
      rw [if_neg hin,if_pos hout] at hf
      split_ifs at hf <;> try (solve | simp at hf)
      have he := (NorthPort.returnPath.inj (Label.north.inj (Option.some.inj hf))).2
      have hj : j = i := Fin.ext (by omega)
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · dsimp [w] at hin hout
      simp [returnTile,hin,hout] at hf

/-- Consecutive original return vertices see opposite sides of the same edge. -/
theorem adjacent_opposite (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) :
    (toward (returnPoint p w i) (successor p w i)).opposite =
      toward (returnPoint p w ⟨i.val+1,hi⟩) (predecessor p w ⟨i.val+1,hi⟩) := by
  decide +revert

/-- A descending bridge producer receives from above, never from below. -/
theorem crossDown_not_incoming (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) (hc : crossesDown p w i = true) :
    toward (returnPoint p w i) (predecessor p w i) ≠ ym := by
  decide +revert

/-- The native incoming path face survives away from the crossing and first row. -/
theorem changed_incoming_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (hi : 0 < i.val)
    (hc : crossesIn p (output s b).1 i = false) :
    changedReturnTile p s b i (toward (returnPoint p (output s b).1 i)
      (predecessor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) i.val)) := by
  have hn : i.val ≠ 0 := by omega
  by_cases hd : crossesDown p (output s b).1 i = true
  · simp [changedReturnTile,hn,hc,hd,crossDown_not_incoming p (output s b).1 i hd,incoming_face]
  · simp [changedReturnTile,hn,hc,hd,incoming_face]

/-- Every native internal-path receiver has the original semantic key and
successor index, even in the presence of return bridge and excursion patches. -/
theorem native_receiver_index (q p : Parity) (u s : State) (c b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (j : Fin (returnPoints q (output u c).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hf : changedReturnTile q u c j
      (toward (returnPoint p (output s b).1 i) (successor p (output s b).1 i)).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1)))) :
    q = p ∧ u = s ∧ c = b ∧ j.val = i.val+1 := by
  have hr := changed_path_source q u c j _ _ _ hf
  obtain ⟨hq,hu,hc⟩ := receiver_label q p u s c b j _ _ hr
  subst q; subst u; subst c
  exact ⟨rfl,rfl,rfl,receiver_index p s b i j hi hr⟩

/-- The first return row leaves away from both excursion-patched faces. -/
theorem first_outgoing (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val = 0) :
    toward (returnPoint p w i) (successor p w i) ≠ xm ∧
    toward (returnPoint p w i) (successor p w i) ≠ zm := by
  decide +revert

/-- The row below the inserted bridge leaves away from its patched input face. -/
theorem crossIn_not_outgoing (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) (hc : crossesIn p w i = true) :
    toward (returnPoint p w i) (successor p w i) ≠ yp := by
  decide +revert

/-- Consecutive rows mark the two sides of the same descending insertion. -/
theorem crossing_next (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) :
    crossesIn p w ⟨i.val+1,hi⟩ = crossesDown p w i := by
  decide +revert

/-- An internal edge that does not insert a bridge keeps its private output. -/
theorem changed_outgoing_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hc : crossesDown p (output s b).1 i = false) :
    changedReturnTile p s b i (toward (returnPoint p (output s b).1 i)
      (successor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) (i.val+1))) := by
  simp only [changedReturnTile]
  rw [if_neg (fun h => (first_outgoing p (output s b).1 i h.1).1 h.2),
      if_neg (fun h => (first_outgoing p (output s b).1 i h.1).2 h.2),
      if_neg (by simp [hc]),
      if_neg (fun h => crossIn_not_outgoing p (output s b).1 i h.1 h.2)]
  exact outgoing_face p s b i hi

/-- The unbroken native successor receives across the producer's opposite face. -/
theorem changed_successor_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hc : crossesDown p (output s b).1 i = false) :
    changedReturnTile p s b ⟨i.val+1,hi⟩
      (toward (returnPoint p (output s b).1 i) (successor p (output s b).1 i)).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1))) := by
  rw [adjacent_opposite]
  exact changed_incoming_face p s b ⟨i.val+1,hi⟩ (by change 0 < i.val+1; omega)
    (by rw [crossing_next]; exact hc)

#print axioms changed_outgoing_face
#print axioms changed_successor_face
#print axioms changed_incoming_face
#print axioms native_receiver_index
#print axioms changed_path_source
#print axioms receiver_label
#print axioms receiver_index
end Tile.Construction.Passes.Fan.ReturnReceivers
