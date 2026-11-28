/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.SpellWord
import all Init.Data.List.Lemmas
import all Init.Data.Repr
import all Init.Prelude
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
# The FAN source spelling is injective

`Tile.Construction.Passes.Fan.Spelling.spell : Label → String` is injective (`spell_injective`), for
every label, with every natural-number field arbitrary.  The proof reads a spelling as a
right-nested chain of literals and fields.  Fields (`paritySpell`, `bitSpell`, decimal numbers,
store edges and the two tag choices) contain no separator character, and every field is followed by
a literal that starts with a separator, so equal chains have equal fields (`fld_split`).  Literals
are compared by their characters (`apart_ne`).  The tactic `peel` performs these steps; it inspects
only the two spellings of the goal.  Hence `Tile.Construction.Passes.Fan.String.labelName side` is
injective too (`labelName_injective`).

No `sorry`, `axiom` or `native_decide`; no stock or label list is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling
open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)
open Tile.Construction.Passes.Fan.SpellWord (ssn)

/-! ## 1. Literals -/

/-- Two character lists differ at a position both of them have. -/
def apartL : List Char → List Char → Bool
  | [], _ => false
  | _ :: _, [] => false
  | c :: cs, d :: ds => (c != d) || apartL cs ds

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

/-- Two literals differing at a common position. -/
abbrev Apart (P Q : String) : Prop := apartL P.toList Q.toList = true

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

/-! ## 2. Fields -/

/-- The separator characters. -/
def sepChars : List Char := [',', ']', ':', '.', '#', '[']

/-- A field: no separator character. -/
def Fld (a : String) : Prop := ∀ c ∈ a.toList, c ∉ sepChars

/-- The first character is a separator. -/
def sepHeadB : List Char → Bool
  | [] => false
  | c :: _ => sepChars.contains c

abbrev SepHead (r : String) : Prop := sepHeadB r.toList = true

theorem sepHead_app {L : String} (hL : SepHead L) (R : String) : SepHead (L ++ R) := by
  unfold SepHead at *
  rw [String.toList_append]
  cases h : L.toList with
  | nil => rw [h] at hL; simp [sepHeadB] at hL
  | cons c t => rw [h] at hL; simpa [sepHeadB] using hL

theorem list_fld_split {a c r r' : List Char} (ha : ∀ x ∈ a, x ∉ sepChars)
    (hc : ∀ x ∈ c, x ∉ sepChars) (hr : sepHeadB r = true) (hr' : sepHeadB r' = true)
    (h : a ++ r = c ++ r') : a = c ∧ r = r' := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, h⟩
    | cons y ys =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr
      exact hc y (by simp) (by simpa using hr)
  | cons x xs ih =>
    cases c with
    | nil =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr'
      exact ha x (by simp) (by simpa using hr')
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨h1, h2⟩ := ih (fun z hz => ha z (by simp [hz])) (fun z hz => hc z (by simp [hz])) ht
      exact ⟨by rw [h1], h2⟩

/-- **Field splitting.** -/
theorem fld_split {a c r r' : String} (ha : Fld a) (hc : Fld c) (hr : SepHead r)
    (hr' : SepHead r') (h : a ++ r = c ++ r') : a = c ∧ r = r' := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨h1, h2⟩ := list_fld_split ha hc hr hr' ht
  exact ⟨String.toList_injective h1, String.toList_injective h2⟩

theorem fld_lit {s : String} (h : (s.toList.all fun c => !sepChars.contains c) = true) : Fld s := by
  intro c hc hm
  have := List.all_eq_true.mp h c hc
  simp [List.contains_iff_mem, hm] at this

theorem fld_par (p : Parity) : Fld (paritySpell p) := by
  cases p <;> exact fld_lit (by decide)

theorem fld_bit (b : Bool) : Fld (bitSpell b) := by
  cases b <;> exact fld_lit (by decide)

theorem fld_edge (e : StoreEdge) : Fld (storeEdgeSpell e) := by
  cases e <;> exact fld_lit (by decide)

theorem fld_nat (n : Nat) : Fld (toString n) := by
  intro c hc hm
  have hd : c.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
    (by simpa using hc)
  simp only [sepChars, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd

theorem fld_ite (c : Prop) [Decidable c] {a b : String} (ha : Fld a) (hb : Fld b) :
    Fld (if c then a else b) := by
  split <;> assumption

theorem par_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem bit_inj {p q : Bool} (h : bitSpell p = bitSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem edge_inj {p q : StoreEdge} (h : storeEdgeSpell p = storeEdgeSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem nat_inj {m n : Nat} (h : toString m = toString n) : m = n := Nat.repr_injective h

theorem ite_inj {a b : String} (hab : a ≠ b) {c c' : Bool}
    (h : (if c = true then a else b) = (if c' = true then a else b)) : c = c' := by
  cases c <;> cases c' <;> simp_all

theorem bay_inj {k k' : Bay} (h : bayName k = bayName k') : k = k' := by
  unfold bayName at h
  apply Fin.ext
  have := k.isLt; have := k'.isLt
  split_ifs at h <;> omega

/-! ## 3. The peel tactic -/

section Peel

/-- `fld_split` with the remainders as character lists. -/
theorem fld_split_l {a c : String} {r r' : List Char} (ha : Fld a) (hc : Fld c)
    (hr : sepHeadB r = true) (hr' : sepHeadB r' = true) (h : a.toList ++ r = c.toList ++ r') :
    a = c ∧ r = r' :=
  have ⟨h1, h2⟩ := list_fld_split ha hc hr hr' h
  ⟨String.toList_injective h1, h2⟩

/-- Equal state-name numbers name the same state. -/
theorem state_inj {s t : State} (h : toString (stateRank s).val = toString (stateRank t).val) : s = t :=
  Tile.Construction.Passes.Fan.StructuralStateCode.stateRank_injective (Fin.ext (nat_inj h))

/-- A remainder that starts with a separator character. -/
theorem sh_comma (r : List Char) : sepHeadB (',' :: r) = true := rfl
theorem sh_rbrack (r : List Char) : sepHeadB (']' :: r) = true := rfl
theorem sh_colon (r : List Char) : sepHeadB (':' :: r) = true := rfl
theorem sh_dot (r : List Char) : sepHeadB ('.' :: r) = true := rfl
theorem sh_hash (r : List Char) : sepHeadB ('#' :: r) = true := rfl
theorem sh_lbrack (r : List Char) : sepHeadB ('[' :: r) = true := rfl

set_option hygiene false in
/-- `sepHeadB r = true` for a remainder starting with a separator character. -/
macro "sh_tac" : tactic => `(tactic| with_reducible first
  | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
  | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _)

/-- Compare the characters of two spellings: literal characters are matched one by one (the first
difference gives `False`), up to the first field on either side. -/
macro "peel_chars " h:ident : tactic => `(tactic| try
  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at $h:ident)

set_option hygiene false in
/-- `Fld x` for a field term `x` of the FAN spellings (a field, or a two-way choice of fields). -/
macro "fld_tac" : tactic => `(tactic| with_reducible first
      | (first
        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide)))

set_option hygiene false in
/-- One field step: split at the first field (`fld_split_l`), identify the two field values, and
compare the characters that follow. -/
macro "peel_fld " h:ident : tactic => `(tactic| (
      obtain ⟨hx, $h:ident⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by fld_tac) (by fld_tac) (by sh_tac) (by sh_tac) $h:ident
      with_reducible first
        | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
        | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
        | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
        | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
        | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
        | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
        | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
        | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
      peel_chars $h:ident))

set_option hygiene false in
/-- Peel the hypothesis `h : spell g = spell g'` completely: character comparison, then field steps
until the equation is used up (or a character difference closes the goal). -/
macro "peel " h:ident : tactic => `(tactic| first
  | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ $h:ident).elim
  | exact absurd $h:ident (by decide +kernel)
  | (replace $h:ident := congrArg String.toList $h:ident
     peel_chars $h:ident
     repeat peel_fld $h:ident))

end Peel

/-! ## 4. Injectivity -/

macro "label_cases " g:ident : tactic => `(tactic|
  rcases $g:ident with
    ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
      ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
      ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
    ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
    ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)

macro "spell_norm" : tactic => `(tactic| (
  dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
    excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
  simp only [ssn, stateName, String.append_assoc,
    Tile.Construction.Passes.Fan.SpellWord.litMerge, String.reduceAppend] at *))

theorem inj_lo (p : Parity) (s : State) (n : Nat) (g' : Label)
    (h : spell (.north (.lo p s n)) = spell g') : (.north (.lo p s n) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_ln (p : Parity) (s : State) (n : Fin 2) (g' : Label)
    (h : spell (.north (.ln p s n)) = spell g') : (.north (.ln p s n) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bi (p : Parity) (s : State) (g' : Label)
    (h : spell (.north (.bi p s)) = spell g') : (.north (.bi p s) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_cp (p : Parity) (s : State) (g' : Label)
    (h : spell (.north (.cp p s)) = spell g') : (.north (.cp p s) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_branch (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.branch p s b)) = spell g') : (.north (.branch p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_q (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.q p s b)) = spell g') : (.north (.q p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_d (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.d p s b)) = spell g') : (.north (.d p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_sa (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.sa p s b)) = spell g') : (.north (.sa p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_store (tr : Transition) (e : StoreEdge) (g' : Label)
    (h : spell (.north (.store tr e)) = spell g') : (.north (.store tr e) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_northPath (tr : Transition) (n : Nat) (g' : Label)
    (h : spell (.north (.northPath tr n)) = spell g') : (.north (.northPath tr n) : Label) =
        g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_evenJog (tr : Transition) (e : Fin 2) (g' : Label)
    (h : spell (.north (.evenJog tr e)) = spell g') : (.north (.evenJog tr e) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_evenDrop (tr : Transition) (e : Fin 2) (g' : Label)
    (h : spell (.north (.evenDrop tr e)) = spell g') : (.north (.evenDrop tr e) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_oddRepair (tr : Transition) (n : Nat) (g' : Label)
    (h : spell (.north (.oddRepair tr n)) = spell g') : (.north (.oddRepair tr n) : Label) =
        g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_returnPath (tr : Transition) (n : Nat) (g' : Label)
    (h : spell (.north (.returnPath tr n)) = spell g') : (.north (.returnPath tr n) : Label) =
        g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bridge (tr : Transition) (n : Fin 2) (o : Bool) (g' : Label)
    (h : spell (.north (.bridge tr n o)) = spell g') : (.north (.bridge tr n o) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_guideIn (p : Parity) (s : State) (g' : Label)
    (h : spell (.guide p s .entrance) = spell g') : (.guide p s .entrance : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_guideEdge (p : Parity) (s : State) (i : Fin 62) (g' : Label)
    (h : spell (.guide p s (.edge i)) = spell g') : (.guide p s (.edge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_guideFork (p : Parity) (s : State) (g' : Label)
    (h : spell (.guide p s .fork) = spell g') : (.guide p s .fork : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_excIn (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.excursion p s b .entrance) = spell g') : (.excursion p s b .entrance : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_excEdge (p : Parity) (s : State) (b : Bool) (i : Nat) (g' : Label)
    (h : spell (.excursion p s b (.edge i)) = spell g') : (.excursion p s b (.edge i) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_excOut (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.excursion p s b .exit) = spell g') : (.excursion p s b .exit : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_resetLive (p : Parity) (g' : Label)
    (h : spell (.resetStart p .live) = spell g') : (.resetStart p .live : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_resetDormant (p : Parity) (s : State) (g' : Label)
    (h : spell (.resetStart p (.dormant s)) = spell g') : (.resetStart p (.dormant s) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_westIn (p : Parity) (g' : Label)
    (h : spell (.west p .entrance) = spell g') : (.west p .entrance : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_westEdge (p : Parity) (i : Fin 29) (g' : Label)
    (h : spell (.west p (.edge i)) = spell g') : (.west p (.edge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_westArrive (p : Parity) (g' : Label)
    (h : spell (.west p .arrive) = spell g') : (.west p .arrive : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_tailEdge (p : Parity) (i : Nat) (g' : Label)
    (h : spell (.route p (.tailEdge i)) = spell g') : (.route p (.tailEdge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_tailFork (p : Parity) (g' : Label)
    (h : spell (.route p .tailFork) = spell g') : (.route p .tailFork : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_lowerStart (p : Parity) (f : Bool) (g' : Label)
    (h : spell (.route p (.lowerStart f)) = spell g') : (.route p (.lowerStart f) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_upperStart (p : Parity) (g' : Label)
    (h : spell (.route p .upperStart) = spell g') : (.route p .upperStart : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_lowerEdge (p : Parity) (f : Bool) (i : Nat) (g' : Label)
    (h : spell (.route p (.lowerEdge f i)) = spell g') : (.route p (.lowerEdge f i) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_headEdge (p : Parity) (i : Nat) (g' : Label)
    (h : spell (.route p (.headEdge i)) = spell g') : (.route p (.headEdge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_gateWire (p : Parity) (k : Bay) (g' : Label)
    (h : spell (.gateWire p k) = spell g') : (.gateWire p k : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bfLaunch (p : Parity) (g' : Label)
    (h : spell (.bfLaunch p) = spell g') : (.bfLaunch p : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bfReaderStart (p : Parity) (g' : Label)
    (h : spell (.bfReaderStart p) = spell g') : (.bfReaderStart p : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

/-- **The FAN source spelling is injective.** -/
theorem spell_injective : Function.Injective spell := by
  intro g g' h
  label_cases g
  · exact inj_lo (h := h)
  · exact inj_ln (h := h)
  · exact inj_bi (h := h)
  · exact inj_cp (h := h)
  · exact inj_branch (h := h)
  · exact inj_q (h := h)
  · exact inj_d (h := h)
  · exact inj_sa (h := h)
  · exact inj_store (h := h)
  · exact inj_northPath (h := h)
  · exact inj_evenJog (h := h)
  · exact inj_evenDrop (h := h)
  · exact inj_oddRepair (h := h)
  · exact inj_returnPath (h := h)
  · exact inj_bridge (h := h)
  · exact inj_guideIn (h := h)
  · exact inj_guideEdge (h := h)
  · exact inj_guideFork (h := h)
  · exact inj_excIn (h := h)
  · exact inj_excEdge (h := h)
  · exact inj_excOut (h := h)
  · exact inj_resetLive (h := h)
  · exact inj_resetDormant (h := h)
  · exact inj_westIn (h := h)
  · exact inj_westEdge (h := h)
  · exact inj_westArrive (h := h)
  · exact inj_tailEdge (h := h)
  · exact inj_tailFork (h := h)
  · exact inj_lowerStart (h := h)
  · exact inj_upperStart (h := h)
  · exact inj_lowerEdge (h := h)
  · exact inj_headEdge (h := h)
  · exact inj_gateWire (h := h)
  · exact inj_bfLaunch (h := h)
  · exact inj_bfReaderStart (h := h)

/-- **The FAN side spelling is injective.** -/
theorem labelName_injective (side : Fin 4) : Function.Injective
    (Tile.Construction.Passes.Fan.String.labelName side) :=
  fun _ _ h => spell_injective (Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell side h)

end Tile.Construction.Passes.Fan.SpellInj

#print axioms Tile.Construction.Passes.Fan.SpellInj.spell_injective
#print axioms Tile.Construction.Passes.Fan.SpellInj.labelName_injective
