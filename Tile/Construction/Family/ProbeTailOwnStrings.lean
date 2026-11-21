/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Frames.Frozen
public import Tile.Construction.Prefix.EvenSourceLabels
public import Lean.Elab.Tactic
import all Init.Prelude
import all Init.Data.Option.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice

@[expose] public section


/-!
# String-level tools of the structural P5 ownership proof (P5T, step 5)

Two groups of facts about labels, with no tile, stock or platform in sight:

* **Literal head namespaces.** `HeadIn H ℓ` (ℓ begins with a head of `H`), `Sep p H` (the stem
  `p` is prefix-incomparable with every head of `H`, decided) and `not_headIn_of_sep`.  These are
  the definitions of `Tile.Construction.Family.OwnedCore` restated verbatim (that module sits on the installed
  catalogue; the ownership proof needs the string layer alone).  `p5_head_tac` peels a
  left-associated spelling to a closed literal and decides its membership.
* **Frames by the last character.** A frozen frame appends `@F1`, `@F2` or `@F3` (nothing in
  frame `0`), so a framed label ends in its frame digit; a closed source label (`]`-terminated,
  `Tile.Construction.Prefix.EvenSourceLabels.Closed`) or the side-zero tag (`0`-terminated) is `Shaped`, and a shaped label
  is never the nonzero-frame image of anything (`Unframed`).  `label_eq_of_closed`,
  `label_ne_of_closed`, `label_ne_of_closed_zero` compare framed labels without any `@`-freeness
  of the source alphabets; `unframed_side` handles the RACE55 side tags by the second-to-last
  character.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)
open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-! ## 1. Literal head namespaces (as in `Tile.Construction.Family.OwnedCore`) -/

/-- The namespace of the literal heads `H`: labels beginning with one of them. -/
def HeadIn (H : List String) (ℓ : String) : Prop := ∃ h ∈ H, h.toList <+: ℓ.toList

/-- A literal stem `p` separates from every head of `H`: prefix-incomparable with each. -/
def Sep (p : String) (H : List String) : Prop :=
  ∀ h ∈ H, ¬ p.toList <+: h.toList ∧ ¬ h.toList <+: p.toList

instance (p : String) (H : List String) : Decidable (Sep p H) := by
  unfold Sep; infer_instance

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

/-- A separating literal is itself outside the namespace. -/
theorem not_headIn_lit {H : List String} {ℓ : String} (h : Sep ℓ H) : ¬ HeadIn H ℓ := by
  have := not_headIn_of_sep (rest := "") h
  rwa [String.append_empty] at this

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

open Lean Elab Tactic in
/-- Succeeds exactly when the main goal mentions no local hypothesis or variable (so that a
following `decide` runs on closed terms only). -/
elab "p5_closed_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasExprMVar then throwError "p5_closed_goal: the goal is not closed"

/-- Peel a left-associated spelling down to a closed prefix in the head set. -/
macro "p5_head_tac" : tactic =>
  `(tactic| repeat (first
      | (p5_closed_goal; exact headIn_of_any (by decide))
      | apply HeadIn.append))

/-- Fold the literal head of a spelling, re-associate, and separate it from the head set. -/
macro "p5_sep_tac" : tactic =>
  `(tactic| ((try simp only [← String.append_assoc, String.reduceAppend])
             (try simp only [String.append_assoc])
             first
               | (p5_closed_goal; exact not_headIn_lit (by decide))
               | (apply not_headIn_of_sep; decide)))

/-! ## 2. Frames are told apart by the last character -/

/-- The last character of a string. -/
abbrev lastChar (s : String) : Option Char := s.toList.getLast?

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

/-- The frame digit. -/
def digit : Fin 4 → Char
  | 0 => ' '
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

/-- A source-shaped label: closed (`]`-terminated) or the side-zero tag (`0`-terminated). -/
def Shaped (ℓ : String) : Prop := Closed ℓ ∨ lastChar ℓ = some '0'

theorem Shaped.ne_digit {ℓ : String} (h : Shaped ℓ) {j : Fin 4} (hj : j ≠ 0) :
    lastChar ℓ ≠ some (digit j) := by
  intro hd
  rcases h with hc | hc
  · exact digit_ne_rbracket hj (Option.some.inj (hd.symm.trans hc))
  · exact digit_ne_zero hj (Option.some.inj (hd.symm.trans hc))

/-- `m` is not the nonzero-frame image of any label (it does not end in `@F1`, `@F2`, `@F3`). -/
def Unframed (m : String) : Prop := ∀ j : Fin 4, j ≠ 0 → ∀ ℓ, m ≠ label j ℓ

theorem Shaped.unframed {m : String} (h : Shaped m) : Unframed m := by
  intro j hj ℓ hm
  exact h.ne_digit hj (by rw [hm, lastChar_label hj])

theorem Closed.unframed {m : String} (h : Closed m) : Unframed m :=
  Shaped.unframed (Or.inl h)

theorem unframed_of_closed_or_side {ℓ : String} (h : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0") :
    Unframed ℓ := by
  rcases h with h | ⟨a, rfl⟩
  · exact Closed.unframed h
  · refine Shaped.unframed (Or.inr ?_)
    rw [lastChar_append _ (by decide)]
    rfl

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

/-- **Two framed closed source labels agree only in the same frame with the same label.** -/
theorem label_eq_of_closed {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ) (hℓ' : Closed ℓ')
    (h : label j ℓ = label j' ℓ') : j = j' ∧ ℓ = ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  have hℓ0' : lastChar ℓ' = some ']' := hℓ'
  by_cases hjj : j = j'
  · subst hjj
    exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst hj
      have hj' : j' ≠ 0 := fun h0 => hjj h0.symm
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
      exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
    · by_cases hj' : j' = 0
      · subst hj'
        rw [Tile.Construction.Frames.Frozen.label_zero] at h
        have h1 : lastChar ℓ' = some (digit j) := by rw [← h, lastChar_label hj]
        exact digit_ne_rbracket hj (Option.some.inj (h1.symm.trans hℓ0'))
      · have h1 : some (digit j) = some (digit j') := by
          rw [← lastChar_label hj, ← lastChar_label hj', h]
        exact hjj (digit_injective hj hj' (Option.some.inj h1))

/-! ## 3. Side tags by the second-to-last character -/

/-- The second-to-last character of a string. -/
abbrev penult (s : String) : Option Char := s.toList.reverse[1]?

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

theorem penult_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) : penult (label j ℓ) = some 'F' := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem penult_side (a : String) (j : Fin 4) :
    penult (a ++ ("#side" ++ toString j.val)) = some 'e' := by
  rw [penult_append _ (by fin_cases j <;> decide)]
  fin_cases j <;> rfl

/-- A side-tagged label is unframed. -/
theorem unframed_side (a : String) (j : Fin 4) :
    Unframed (a ++ ("#side" ++ toString j.val)) := by
  intro j'' hj'' ℓ h
  have h1 := penult_side a j
  rw [h, penult_label hj''] at h1
  exact absurd (Option.some.inj h1) (by decide)

/-- A side-tagged label is not closed. -/
theorem side_not_closed (a : String) (j : Fin 4) :
    ¬ Closed (a ++ ("#side" ++ toString j.val)) := by
  intro h
  have h1 : lastChar (a ++ ("#side" ++ toString j.val)) = some ']' := h
  rw [lastChar_append _ (by fin_cases j <;> decide)] at h1
  revert h1
  fin_cases j <;> decide

end Tile.Construction.Family.ProbeTailOwnStrings

#print axioms Tile.Construction.Family.ProbeTailOwnStrings.not_headIn_of_sep
#print axioms Tile.Construction.Family.ProbeTailOwnStrings.label_eq_of_closed
#print axioms Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed_zero
#print axioms Tile.Construction.Family.ProbeTailOwnStrings.unframed_side
