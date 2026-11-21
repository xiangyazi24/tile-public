/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual periodic-return source receiver fibres at Tile pin 602169ee.
Proofs split symbolic constructor conditions, never an installed stock table.
Compilation status and matching source hash are recorded separately.
-/
module
public import Tile.Construction.Prefix.Return
public import Std.Data.String.ToNat
public import Mathlib.Tactic.SplitIfs

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Return

/-- Decimal spellings retain the unbounded natural index. -/
theorem lab_injective (phase : String) : Function.Injective (lab phase) := by
  intro m n h
  apply Nat.repr_injective
  apply (String.append_right_inj _).mp
  exact (String.append_left_inj "]").mp h

def mark : Port → Char
  | .entrance _ => 'e'
  | .middle _ => 'm'
  | .terminal _ => 't'
  | .forkIn => 'f'
  | .continuePort => 'c'
  | .stopPort => 's'
  | .fromHead => 'o'
  | .toQ0 => '-'

/-- Fixed-prefix extraction does not reduce the unknown decimal suffix. -/
theorem prefixed_mark (head tail : String) (h : 29 < head.toList.length) :
    (head ++ tail).toList[29]? = head.toList[29]? := by
  rw [String.toList_append]
  exact List.getElem?_append_left h

/-- A fixed character separates every constructor, including the two seams. -/
theorem spell_mark (p : Port) : (spell p).toList[29]? = some (mark p) := by
  cases p with
  | entrance n =>
      have hs : spell (.entrance n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | middle n =>
      have hs : spell (.middle n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | terminal n =>
      have hs : spell (.terminal n) =
          ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
            (toString n ++ "]") := String.append_assoc
      rw [hs]
      exact prefixed_mark _ _ (by decide)
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

/-- Exact production spelling, not an assumed injective abstract encoder. -/
theorem spell_injective : Function.Injective spell := by
  intro p q h
  have hm : mark p = mark q := by
    apply Option.some.inj
    rw [← spell_mark, ← spell_mark, h]
  cases p <;> cases q <;> simp only [mark] at hm
  all_goals first
    | exact absurd hm (by decide)
    | rfl
    | exact congrArg Port.entrance (lab_injective "entrance" h)
    | exact congrArg Port.middle (lab_injective "middle" h)
    | exact congrArg Port.terminal (lab_injective "terminal" h)

/-- Equality of an actual String face reflects the semantic source port. -/
theorem faces_eq_some_iff (r : Role) (e : Direction 3) (p : Port) :
    faces r e = some (spell p) ↔ typedFaces r e = some p := by
  unfold faces facesWith
  cases h : typedFaces r e with
  | none => simp
  | some q => simp only [Option.map_some, Option.some.injEq]
              exact ⟨fun h => spell_injective h, fun h => congrArg spell h⟩


end Tile.Construction.Return.PeriodicReturnFibres

#print axioms Tile.Construction.Return.PeriodicReturnFibres.spell_injective
#print axioms Tile.Construction.Return.PeriodicReturnFibres.faces_eq_some_iff
