/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Symbolic decoding of the actual odd working-reset labels.
   Natural edge indices remain unbounded; no stock rows are enumerated. -/
module
public import Tile.Section4.Round3.Q6StructuralWorkingReset
public import Std.Data.String.ToNat
public import Mathlib.Tactic.SplitIfs

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset

private theorem prefix_char (n : Nat) (pre tail : String)
    (h : n < pre.toList.length) :
    (pre ++ tail).toList[n]? = pre.toList[n]? := by
  rw [String.toList_append]
  exact List.getElem?_append_left h

private theorem regroup2 (a b c d e f g : String) :
    a ++ (b ++ c ++ d ++ e ++ f) ++ g =
      (a ++ b) ++ (c ++ d ++ e ++ f ++ g) := by
  simp only [String.append_assoc]

private theorem regroup4 (a b c d e f g : String) :
    a ++ (b ++ c ++ d ++ e ++ f) ++ g =
      (a ++ b ++ c ++ d) ++ (e ++ f ++ g) := by
  simp only [String.append_assoc]

private theorem edge_prefix (p : ResetPhase) (k : Nat) :
    edge p k = ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[") ++
      (edgeStem p ++ "," ++ toString k ++ "]" ++ "]") := by
  exact regroup2 "c43-r1-Q6SER-working-reset[" "c43-r1-edge["
    (edgeStem p) "," (toString k) "]" "]"

/-- The common source prefix is independent of phase and decimal index. -/
theorem edge_char (p : ResetPhase) (k n : Nat)
    (hn : n < ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[").toList.length) :
    (edge p k).toList[n]? =
      ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[").toList[n]? := by
  rw [edge_prefix]
  exact prefix_char _ _ _ hn

def coarseMark : ResetPhase → Char
  | .tail => 't'
  | .lowerFirst | .lowerMiddle => 'l'
  | .west => 'w'
  | .head => 'h'

theorem edge_phase_char (p : ResetPhase) (k : Nat) :
    (edge p k).toList[39]? = some (coarseMark p) := by
  have hp : edge p k =
      ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++ edgeStem p ++ ",") ++
        (toString k ++ "]" ++ "]") := by
    exact regroup4 "c43-r1-Q6SER-working-reset[" "c43-r1-edge["
      (edgeStem p) "," (toString k) "]" "]"
  rw [hp]
  cases p <;> exact prefix_char _ _ _ (by decide)

private theorem edge_lowerFirst_char (k : Nat) :
    (edge .lowerFirst k).toList[47]? = some 'f' := by
  have hp : edge .lowerFirst k =
      ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++ "lower,o,first" ++ ",") ++
        (toString k ++ "]" ++ "]") := by
    exact regroup4 "c43-r1-Q6SER-working-reset[" "c43-r1-edge["
      "lower,o,first" "," (toString k) "]" "]"
  rw [hp]
  exact prefix_char _ _ _ (by decide)

private theorem edge_lowerMiddle_char (k : Nat) :
    (edge .lowerMiddle k).toList[47]? = some 'm' := by
  have hp : edge .lowerMiddle k =
      ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++ "lower,o,middle" ++ ",") ++
        (toString k ++ "]" ++ "]") := by
    exact regroup4 "c43-r1-Q6SER-working-reset[" "c43-r1-edge["
      "lower,o,middle" "," (toString k) "]" "]"
  rw [hp]
  exact prefix_char _ _ _ (by decide)

theorem edge_phase_injective (p q : ResetPhase) (i j : Nat)
    (h : edge p i = edge q j) : p = q := by
  have hm : coarseMark p = coarseMark q := by
    apply Option.some.inj
    rw [← edge_phase_char p i, ← edge_phase_char q j, h]
  have hl := congrArg (fun s : String => s.toList[47]?) h
  cases p <;> cases q <;> simp only [coarseMark] at hm
  all_goals first
    | rfl
    | exact False.elim (absurd hm (by decide))
    | rw [edge_lowerFirst_char, edge_lowerMiddle_char] at hl; cases hl
    | rw [edge_lowerMiddle_char, edge_lowerFirst_char] at hl; cases hl

theorem namespaceReset_injective : Function.Injective namespaceReset := by
  intro a b h
  exact (String.append_right_inj _).mp ((String.append_left_inj "]").mp h)

theorem edge_index_injective (p : ResetPhase) : Function.Injective (edge p) := by
  intro i j h
  have hi := namespaceReset_injective h
  apply Nat.repr_injective
  exact (String.append_right_inj _).mp ((String.append_left_inj "]").mp hi)

/-- Exact source decoder for all phases and all natural indices. -/
theorem edge_eq_iff (p q : ResetPhase) (i j : Nat) :
    edge p i = edge q j ↔ p = q ∧ i = j := by
  constructor
  · intro h
    have hp := edge_phase_injective p q i j h
    subst q
    exact ⟨rfl, edge_index_injective p h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem firstLabel_ne_edge (p q : ResetPhase) (k : Nat) :
    firstLabel p ≠ edge q k := by
  intro h
  cases p with
  | tail =>
      have hc := congrArg (fun s : String => s.toList[7]?) h
      rw [edge_char q k 7 (by decide)] at hc
      exact absurd hc (by decide)
  | lowerFirst | lowerMiddle | west | head =>
      have hc := congrArg (fun s : String => s.toList[34]?) h
      rw [edge_char q k 34 (by decide)] at hc
      exact absurd hc (by decide)

theorem finalLabel_ne_edge (p q : ResetPhase) (k : Nat) :
    finalLabel p ≠ edge q k := by
  intro h
  cases p with
  | head =>
      have hc := congrArg (fun s : String => s.toList[13]?) h
      rw [edge_char q k 13 (by decide)] at hc
      exact absurd hc (by decide)
  | tail | lowerFirst | lowerMiddle | west =>
      have hc := congrArg (fun s : String => s.toList[34]?) h
      rw [edge_char q k 34 (by decide)] at hc
      exact absurd hc (by decide)

theorem resetFork_ne_edge (b : Bool) (d : Direction 3) (q : ResetPhase) (k : Nat) :
    resetFork b d ≠ some (edge q k) := by
  intro h
  cases b <;> simp only [resetFork, Bool.false_eq_true, if_false, if_true] at h
  all_goals split_ifs at h
  all_goals first
    | exact (firstLabel_ne_edge _ _ _) (Option.some.inj h)
    | exact (finalLabel_ne_edge .tail _ _) (Option.some.inj h)
    | exact (finalLabel_ne_edge .west _ _) (Option.some.inj h)
    | cases h

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.edge_eq_iff
#print axioms Tile.Section4.Round3.WorkingResetFibres.firstLabel_ne_edge
#print axioms Tile.Section4.Round3.WorkingResetFibres.finalLabel_ne_edge
#print axioms Tile.Section4.Round3.WorkingResetFibres.resetFork_ne_edge
