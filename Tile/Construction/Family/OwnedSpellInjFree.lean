/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.OwnedSpellInjChars

@[expose] public section


/-!
# Delimiter-free fields of the Q6SER station spelling

A character is a *field character* (`fldB`) when it is none of `,`, `]`, `@`. Every atomic
field of the character grammar `Tile.Construction.Family.OwnedSpellInjChars.labelChars` (parity
letter, bit, decimal numeral, bit word, source state name, parity-qualified state key, store-edge
name, bridge direction word) consists of field characters only (`Free`). This is the fact behind
both the field separation used for injectivity and the absence of `@`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Family.OwnedSpellInjChars

/-- A field character: not a field separator `,`, not a closing bracket, not the frame
delimiter `@`. -/
def fldB (c : Char) : Bool := c != ',' && c != ']' && c != '@'

/-- A character list made of field characters. -/
def Free (a : List Char) : Prop := ∀ c ∈ a, fldB c = true

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem fld_of_digit {c : Char} (h : c.isDigit = true) : fldB c = true := by
  have h1 : c ≠ ',' := by rintro rfl; exact absurd h (by decide)
  have h2 : c ≠ ']' := by rintro rfl; exact absurd h (by decide)
  have h3 : c ≠ '@' := by rintro rfl; exact absurd h (by decide)
  simp [fldB, h1, h2, h3]

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_nat (n : Nat) : Free (natChars n) :=
  fun c hc => fld_of_digit (digits_isDigit n c hc)

theorem free_parity (p : Parity) : Free (parityChars p) := by
  cases p <;> exact free_of_all (by decide)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_dir (b : Bool) : Free (dirChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_storeEdge (e : StoreEdge) : Free (storeEdgeChars e) := by
  cases e <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (chars% "0" ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (chars% "1" ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

/-- A source state name has no separator, bracket or `@`: literal stems, decimal counters
and bit words. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_bits _
      | exact free_nat _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

theorem free_state (p : Parity) (s : State) : Free (stateChars p s) :=
  show Free (parityChars p ++ chars% ":k" ++ nameChars s) from
    free_append (free_append (free_parity p) (free_of_all (by decide))) (free_name s)

end Tile.Construction.Family.OwnedSpellInjFree

#print axioms Tile.Construction.Family.OwnedSpellInjFree.free_name
#print axioms Tile.Construction.Family.OwnedSpellInjFree.free_state
