/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.Receivers

@[expose] public section


/-! Source-indexed receiver decoding for FAN excursions.  Labels recover
parity, control, and read bit before their edge index identifies the next
polyline vertex.  Only the coordinate geometry is finitely checked. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ExcursionReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralGuide (toward)
open Tile.Construction.Passes.Fan.StructuralExcursion

/-- The entrance is edge zero and the exit follows the final vertex. -/
def portCode (n : Nat) : ExcursionPort → Nat
  | .entrance => 0 | .edge i => i + 1 | .exit => n

theorem portCode_incoming (w : Output) (i : Fin (excursionPoints w).length) :
    portCode (excursionPoints w).length (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming,portCode,hi]
  · simp [incoming,portCode,hi]
    omega

theorem portCode_outgoing (w : Output) (i : Fin (excursionPoints w).length) :
    portCode (excursionPoints w).length (outgoing w i) = i.val + 1 := by
  by_cases hi : i.val + 1 < (excursionPoints w).length
  · simp [outgoing,portCode,hi]
  · simp [outgoing,portCode,hi]
    omega

/-- The source polyline never immediately reverses at a vertex. This
quantifies over only its eight output-coordinate configurations. -/
theorem no_reverse (w : Output) (i : Fin (excursionPoints w).length) :
    toward (excursionPoint w i) (predecessor w i) ≠
      toward (excursionPoint w i) (successor w i) := by
  decide +revert

theorem incoming_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i (toward (excursionPoint (output s b) i)
      (predecessor (output s b) i)) = some (.excursion p s b (incoming i)) := by
  simp [excursionTile]

theorem outgoing_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i (toward (excursionPoint (output s b) i)
      (successor (output s b) i)) = some (.excursion p s b (outgoing (output s b) i)) := by
  simp [excursionTile,Ne.symm (no_reverse (output s b) i)]

/-- Every excursion face preserves the full semantic transition key. -/
theorem receiver_label (q p : Parity) (u s : State) (c b : Bool)
    (j : Fin (excursionPoints (output u c)).length) (e : Direction 3) (g : ExcursionPort)
    (hf : excursionTile q u c j e = some (.excursion p s b g)) :
    q = p ∧ u = s ∧ c = b := by
  simp only [excursionTile] at hf
  split_ifs at hf
  · have h := Label.excursion.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have h := Label.excursion.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- A receiver of an internal edge is the next source index; the producer
cannot receive its own label across the opposite face. -/
theorem receiver_index (p : Parity) (s : State) (b : Bool)
    (i j : Fin (excursionPoints (output s b)).length)
    (hi : i.val + 1 < (excursionPoints (output s b)).length)
    (hf : excursionTile p s b j
      (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite =
      some (.excursion p s b (outgoing (output s b) i))) : j.val = i.val + 1 := by
  let w := output s b
  let d := toward (excursionPoint w i) (successor w i)
  change excursionTile p s b j d.opposite = _ at hf
  by_cases hin : d.opposite = toward (excursionPoint w j) (predecessor w j)
  · rw [hin,incoming_face] at hf
    have h := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg (portCode (excursionPoints w).length) h
    simpa only [w,portCode_incoming,portCode_outgoing] using hc
  · by_cases hout : d.opposite = toward (excursionPoint w j) (successor w j)
    · rw [hout,outgoing_face] at hf
      have h := (Label.excursion.inj (Option.some.inj hf)).2.2.2
      have hc := congrArg (portCode (excursionPoints w).length) h
      have hj : j = i := by
        apply Fin.ext
        simp only [w,portCode_outgoing] at hc
        omega
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · dsimp [w] at hin hout
      simp [excursionTile,hin,hout] at hf

/-- The next polyline vertex sees the selected edge on its incoming face. -/
theorem adjacent_opposite (w : Output) (i : Fin (excursionPoints w).length)
    (hi : i.val + 1 < (excursionPoints w).length) :
    (toward (excursionPoint w i) (successor w i)).opposite =
      toward (excursionPoint w ⟨i.val + 1,hi⟩) (predecessor w ⟨i.val + 1,hi⟩) := by
  decide +revert

/-- Matching source indices give the next tile's receiving face. -/
theorem successor_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (hi : i.val + 1 < (excursionPoints (output s b)).length) :
    excursionTile p s b ⟨i.val + 1,hi⟩
      (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite =
      some (.excursion p s b (outgoing (output s b) i)) := by
  rw [adjacent_opposite _ _ hi,incoming_face]
  simp [incoming,outgoing,hi]

#print axioms no_reverse
#print axioms receiver_label
#print axioms receiver_index
end Tile.Construction.Passes.Fan.ExcursionReceivers
