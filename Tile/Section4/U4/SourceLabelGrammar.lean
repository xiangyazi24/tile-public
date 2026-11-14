/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SourceSpell
public import Lean.Elab.Tactic.Omega
import all Init.Prelude
import all Init.Data.Option.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
Kernel-sized grammar fragment of the pinned occurrence proof.
The frame and side operations below are the actual SourceSpell operations.
No inventory, tile, state, transition, or resource-limit override is used.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SourceLabelGrammar

open SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

macro "four_cases " x:ident : tactic =>
  `(tactic| rcases fin_four_cases $x with h | h | h | h <;> subst $x)

abbrev lastChar (s : String) : Option Char := s.toList.getLast?
abbrev penult (s : String) : Option Char := s.toList.reverse[1]?
def Closed (s : String) : Prop := lastChar s = some ']'
def Unframed (s : String) : Prop := ∀ j : Fin 4, j ≠ 0 → ∀ a, s ≠ frame a j

def digit : Fin 4 → Char
  | 0 => ' '
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame SourceSpell.suffix
  four_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame SourceSpell.suffix
  four_cases j
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  four_cases j <;> four_cases k
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  four_cases j
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by four_cases s <;> decide)]
  four_cases s <;> decide

theorem side_eq_of_eq {a b : String} {s t : Fin 4}
    (h : side a s = side b t) : s = t ∧ a = b := by
  change a ++ ("#side" ++ toString s.val) = b ++ ("#side" ++ toString t.val) at h
  have hd := congrArg lastChar h
  rw [lastChar_append a (by four_cases s <;> decide),
    lastChar_append b (by four_cases t <;> decide)] at hd
  have hst : s = t := by
    four_cases s <;> four_cases t
    all_goals first | rfl | exact absurd hd (by decide)
  subst t
  exact ⟨rfl, (String.append_left_inj _).mp h⟩

/-- Complete injectivity for actual SourceSpell framing and side tags. -/
theorem framed_side_eq_iff {a b : String} {j k s t : Fin 4} :
    frame (side a s) j = frame (side b t) k ↔ j = k ∧ s = t ∧ a = b := by
  constructor
  · intro h
    obtain ⟨hjk, hab⟩ := frame_eq_of_unframed (side_unframed a s) (side_unframed b t) h
    obtain ⟨hst, hab⟩ := side_eq_of_eq hab
    exact ⟨hjk, hst, hab⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by four_cases s <;> decide)] at hd
  cases travel <;> four_cases s
  all_goals exact absurd hd (by decide)

/-- Exact source recipe used by Race55Source.baseSpell (.resetTerminal p). -/
def terminalBase (p : Bool) : String :=
  SourceSpell.rlab "reset-start" [if p then "o" else "e", "terminal"]

theorem terminalBase_injective {p q : Bool} (h : terminalBase p = terminalBase q) : p = q := by
  cases p <;> cases q
  all_goals first | rfl | exact absurd h (by decide)

/-- All three terminal coordinates are determined by their actual source spelling recipe. -/
theorem framed_terminal_eq_iff {j k s t : Fin 4} {p q : Bool} :
    frame (side (terminalBase p) s) j = frame (side (terminalBase q) t) k ↔
      j = k ∧ s = t ∧ p = q := by
  rw [framed_side_eq_iff]
  constructor
  · rintro ⟨hjk, hst, hpq⟩
    exact ⟨hjk, hst, terminalBase_injective hpq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

end Tile.Section4.U4.SourceLabelGrammar

#print axioms Tile.Section4.U4.SourceLabelGrammar.frame_eq_of_unframed
#print axioms Tile.Section4.U4.SourceLabelGrammar.framed_nonclosed_ne_closed
#print axioms Tile.Section4.U4.SourceLabelGrammar.framed_mode_ne_closed
#print axioms Tile.Section4.U4.SourceLabelGrammar.framed_side_eq_iff
#print axioms Tile.Section4.U4.SourceLabelGrammar.framed_mode_ne_side
#print axioms Tile.Section4.U4.SourceLabelGrammar.framed_terminal_eq_iff
