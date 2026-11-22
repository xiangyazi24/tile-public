/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.Prime
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Partrec
public import Init.Data.Nat.ToString
public import Init.Data.Char.Lemmas

@[expose] public section


/-!
Total PASS and four-pair prime-TAKE label recognizers on natural-number
codepoints. Only the Task 6 parser is implemented; no block/native decoder.
The exact source grammar uses the native side index and its existing frame suffix.
-/

set_option autoImplicit false

namespace Tile.Construction.Platform.ExecutablePassParser

abbrev Chars := List Nat

def codepoints (s : String) : Chars := s.toList.map Char.toNat

theorem codepoints_injective : Function.Injective codepoints := by
  intro s t h
  apply String.toList_injective
  exact (List.map_inj_right (fun _ _ h => Char.toNat_inj.mp h)).mp h

theorem codepoints_append (s t : String) :
    codepoints (s ++ t) = codepoints s ++ codepoints t := by
  simp [codepoints, String.toList_append]

def literalB (word chars : Chars) : Bool := decide (chars = word)

theorem literalB_spec (word chars : Chars) :
    literalB word chars = true ↔ chars = word := by
  simp [literalB]

/-- Consume a fixed prefix, rejecting truncated and mismatched prefixes. -/
def prefixB (word : Chars) (parser : Chars → Bool) (chars : Chars) : Bool :=
  decide (chars.take word.length = word) && parser (chars.drop word.length)

theorem prefixB_spec (word chars : Chars) (parser : Chars → Bool) :
    prefixB word parser chars = true ↔
      ∃ rest, chars = word ++ rest ∧ parser rest = true := by
  simp only [prefixB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, hp⟩
    refine ⟨chars.drop word.length, ?_, hp⟩
    exact (List.take_append_drop word.length chars).symm.trans
      (congrArg (· ++ chars.drop word.length) hw)
  · rintro ⟨rest, rfl, hp⟩
    simpa using hp

/-- Search only the `length + 1` cuts of the input, never a source stock. -/
def seqB (left right : Chars → Bool) (chars : Chars) : Bool :=
  (List.range (chars.length + 1)).any
    (fun n => left (chars.take n) && right (chars.drop n))

theorem seqB_spec (left right : Chars → Bool) (chars : Chars) :
    seqB left right chars = true ↔
      ∃ a b, chars = a ++ b ∧ left a = true ∧ right b = true := by
  simp only [seqB, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨n, _, ha, hb⟩
    exact ⟨chars.take n, chars.drop n, (List.take_append_drop n chars).symm, ha, hb⟩
  · rintro ⟨a, b, rfl, ha, hb⟩
    refine ⟨a.length, by simp <;> omega, ?_, ?_⟩ <;> simpa

theorem list_any_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {items : α → List β} {test : α → β → Bool}
    (hi : Primrec items) (ht : Primrec₂ test) :
    Primrec (fun a => (items a).any (test a)) := by
  have hf : Primrec (fun a => (items a).foldr
      (fun b acc => test a b || acc) false) :=
    Primrec.list_foldr hi (Primrec.const false)
      (Primrec.or.comp (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  apply hf.of_eq
  intro a
  induction items a with
  | nil => rfl
  | cons b bs ih => simp [ih]

theorem literalB_primrec {α : Type} [Primcodable α] {word : α → Chars}
    (hw : Primrec word) :
    Primrec (fun x : α × Chars => literalB (word x.1) x.2) :=
  Primrec.eq.decide.comp Primrec.snd (hw.comp Primrec.fst)

theorem prefixB_primrec {α : Type} [Primcodable α]
    {word : α → Chars} {parser : α → Chars → Bool}
    (hw : Primrec word) (hp : Primrec₂ parser) :
    Primrec (fun x : α × Chars => prefixB (word x.1) (parser x.1) x.2) := by
  have hlen : Primrec (fun x : α × Chars => (word x.1).length) :=
    Primrec.list_length.comp (hw.comp Primrec.fst)
  exact Primrec.and.comp
    (Primrec.eq.decide.comp (Primrec.list_take.comp hlen Primrec.snd)
      (hw.comp Primrec.fst))
    (hp.comp Primrec.fst (Primrec.list_drop.comp hlen Primrec.snd))

theorem seqB_primrec {α : Type} [Primcodable α]
    {left right : α → Chars → Bool}
    (hl : Primrec₂ left) (hr : Primrec₂ right) :
    Primrec (fun x : α × Chars => seqB (left x.1) (right x.1) x.2) := by
  apply list_any_primrec
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
  exact (Primrec.and.comp
    (hl.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
    (hr.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_drop.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂

#print axioms codepoints_injective
#print axioms codepoints_append
#print axioms literalB_spec
#print axioms prefixB_spec
#print axioms seqB_spec
#print axioms list_any_primrec
#print axioms literalB_primrec
#print axioms prefixB_primrec
#print axioms seqB_primrec

end Tile.Construction.Platform.ExecutablePassParser

set_option autoImplicit false
namespace Tile.Construction.Platform.ExecutablePassParser

/-- The canonical decimal spelling as natural-number codepoints. -/
def decimalChars (n : Nat) : List Nat := (toString n).toList.map Char.toNat

/-- One ASCII decimal digit. Values outside the ASCII range are rejected. -/
def decimalDigitB (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)

/-- Positive canonical decimal spellings have a nonzero leading digit. -/
def positiveDecimalB : List Nat → Bool
  | [] => false
  | c :: cs => decide (49 ≤ c ∧ c ≤ 57) && cs.all decimalDigitB

/-- Exactly zero or a positive canonical decimal spelling. -/
def decimalB (cs : List Nat) : Bool := decide (cs = [48]) || positiveDecimalB cs

private theorem decimalChars_single {n : Nat} (hn : n < 10) :
    decimalChars n = [48 + n] := by
  simp [decimalChars, Nat.toDigits_of_lt_base hn, Nat.toNat_digitChar_of_lt_ten hn]

private theorem decimalChars_append {n d : Nat} (hn : 0 < n) (hd : d < 10) :
    decimalChars (10 * n + d) = decimalChars n ++ [48 + d] := by
  simp only [decimalChars, Nat.toString_eq_repr, Nat.toList_repr]
  rw [← Nat.toDigits_append_toDigits (by decide : 1 < 10) hn hd,
    List.map_append, Nat.toDigits_of_lt_base hd]
  simp [Nat.toNat_digitChar_of_lt_ten hd]

private theorem positiveDecimalB_append {xs ys : List Nat}
    (hx : positiveDecimalB xs = true) (hy : ys.all decimalDigitB = true) :
    positiveDecimalB (xs ++ ys) = true := by
  cases xs with
  | nil => simp [positiveDecimalB] at hx
  | cons c cs => simpa [positiveDecimalB, List.all_append, hy] using hx

private theorem decimalChars_pos (n : Nat) :
    0 < n → positiveDecimalB (decimalChars n) = true := by
  induction n using Nat.base_induction 10 (by decide) with
  | single n hn =>
      intro hpos
      rw [decimalChars_single hn]
      simp [positiveDecimalB]
      omega
  | digit n d hd hn ih =>
      intro _
      rw [decimalChars_append hn hd]
      exact positiveDecimalB_append (ih hn) (by simp [decimalDigitB]; omega)

/-- Appending digits to a positive numeral again produces a positive numeral. -/
private theorem decimalChars_append_digits (n : Nat) (hn : 0 < n) (cs : List Nat)
    (hc : cs.all decimalDigitB = true) :
    ∃ m, 0 < m ∧ decimalChars n ++ cs = decimalChars m := by
  induction cs generalizing n with
  | nil => exact ⟨n, hn, by simp⟩
  | cons c cs ih =>
      have hc' : 48 ≤ c ∧ c ≤ 57 := by
          simpa [decimalDigitB] using (List.all_eq_true.mp hc c (by simp))
      have hcs : cs.all decimalDigitB = true := by
        apply List.all_eq_true.mpr
        intro x hx
        exact List.all_eq_true.mp hc x (by simp [hx])
      have hd : c - 48 < 10 := by omega
      have hm : 0 < 10 * n + (c - 48) := by omega
      obtain ⟨m, hm', heq⟩ := ih (10 * n + (c - 48)) hm hcs
      refine ⟨m, hm', ?_⟩
      rw [decimalChars_append hn hd] at heq
      have hceq : 48 + (c - 48) = c := by omega
      simpa [hceq, List.append_assoc] using heq

private theorem positiveDecimalB_exists {cs : List Nat} (h : positiveDecimalB cs = true) :
    ∃ n, cs = decimalChars n := by
  cases cs with
  | nil => simp [positiveDecimalB] at h
  | cons c cs =>
      have hh : (49 ≤ c ∧ c ≤ 57) ∧ cs.all decimalDigitB = true := by
          simpa [positiveDecimalB] using h
      have hn : 0 < c - 48 := by omega
      have hd : c - 48 < 10 := by omega
      obtain ⟨n, _, heq⟩ := decimalChars_append_digits (c - 48) hn cs hh.2
      refine ⟨n, ?_⟩
      rw [decimalChars_single hd] at heq
      have hceq : 48 + (c - 48) = c := by omega
      simpa [hceq] using heq

/-- The recognizer accepts exactly canonical decimal numerals, with no bound on their value. -/
theorem decimalB_spec (cs : List Nat) :
    decimalB cs = true ↔ ∃ n : Nat, cs = (toString n).toList.map Char.toNat := by
  constructor
  · intro h
    have hh : cs = [48] ∨ positiveDecimalB cs = true := by simpa [decimalB] using h
    rcases hh with hzero | hpos
    · exact ⟨0, hzero.trans (decimalChars_single (by decide : 0 < 10)).symm⟩
    · exact positiveDecimalB_exists hpos
  · rintro ⟨n, rfl⟩
    change decimalB (decimalChars n) = true
    cases n with
    | zero => simp [decimalB, decimalChars_single (by decide : 0 < 10)]
    | succ n => simp [decimalB, decimalChars_pos (n + 1) (by omega)]

theorem decimalDigitB_primrec : Primrec decimalDigitB := by
  exact ((Primrec.nat_le.comp (Primrec.const 48) Primrec.id).and
    (Primrec.nat_le.comp Primrec.id (Primrec.const 57))).decide

private theorem decimalDigits_all_primrec :
    Primrec (fun cs : List Nat => cs.all decimalDigitB) := by
  have hf : Primrec (fun cs : List Nat =>
      cs.foldr (fun c b => decimalDigitB c && b) true) :=
    Primrec.list_foldr Primrec.id (Primrec.const true)
      (Primrec.and.comp (decimalDigitB_primrec.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  apply hf.of_eq
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]

private theorem positiveDecimalB_primrec : Primrec positiveDecimalB := by
  have hhead : Primrec (fun c : Nat => decide (49 ≤ c ∧ c ≤ 57)) :=
    ((Primrec.nat_le.comp (Primrec.const 49) Primrec.id).and
      (Primrec.nat_le.comp Primrec.id (Primrec.const 57))).decide
  have hcases := Primrec.list_casesOn (α := List Nat) Primrec.id (Primrec.const false)
    (Primrec.and.comp (hhead.comp (Primrec.fst.comp Primrec.snd))
      (decimalDigits_all_primrec.comp (Primrec.snd.comp Primrec.snd))).to₂
  exact hcases.of_eq (fun cs => by cases cs <;> rfl)

/-- The decimal recognizer is primitive recursive on the existing List Nat carrier. -/
theorem decimalB_primrec : Primrec decimalB :=
  Primrec.or.comp ((Primrec.eq.comp Primrec.id (Primrec.const [48])).decide)
    positiveDecimalB_primrec

theorem decimalB_computable : Computable decimalB := decimalB_primrec.to_comp

#print axioms decimalChars_single
#print axioms decimalChars_append
#print axioms positiveDecimalB_append
#print axioms decimalChars_pos
#print axioms decimalChars_append_digits
#print axioms positiveDecimalB_exists
#print axioms decimalB_spec
#print axioms decimalDigitB_primrec
#print axioms decimalDigits_all_primrec
#print axioms positiveDecimalB_primrec
#print axioms decimalB_primrec
#print axioms decimalB_computable

end Tile.Construction.Platform.ExecutablePassParser

set_option autoImplicit false
namespace Tile.Construction.Platform.ExecutablePassParser

/-- The arbitrary decimal state and the four reserved state headers. -/
def stateB (chars : Chars) : Bool :=
  prefixB (codepoints "q") decimalB chars ||
  literalB (codepoints "H.sel") chars ||
  literalB (codepoints "H.al") chars ||
  literalB (codepoints "H.pa") chars ||
  literalB (codepoints "H.out") chars

theorem stateB_spec_core (chars : Chars) :
    stateB chars = true ↔
      (∃ n : Nat, chars = codepoints ("q" ++ toString n)) ∨
      chars = codepoints "H.sel" ∨
      chars = codepoints "H.al" ∨
      chars = codepoints "H.pa" ∨
      chars = codepoints "H.out" := by
  simp only [stateB, Bool.or_eq_true, literalB_spec, prefixB_spec, decimalB_spec]
  simp only [codepoints, String.toList_append, List.map_append]
  aesop

theorem stateB_primrec : Primrec stateB := by
  have hq : Primrec (prefixB (codepoints "q") decimalB) :=
    (prefixB_primrec (α := Unit) (Primrec.const (codepoints "q"))
      (decimalB_primrec.comp Primrec.snd).to₂).comp
        ((Primrec.const ()).pair Primrec.id)
  have hl (s : String) : Primrec (literalB (codepoints s)) :=
    Primrec.eq.decide.comp Primrec.id (Primrec.const _)
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.or.comp hq (hl "H.sel")) (hl "H.al")) (hl "H.pa")) (hl "H.out")

/-- Two state fields separated and surrounded by exact fixed words.
There are at most `(length + 1)^2` candidate cut pairs. -/
def fieldsB (pre mid post : Chars) (chars : Chars) : Bool :=
  prefixB pre
    (seqB stateB (prefixB mid (seqB stateB (literalB post)))) chars

theorem fieldsB_spec (pre mid post chars : Chars) :
    fieldsB pre mid post chars = true ↔
      ∃ s t, chars = pre ++ s ++ mid ++ t ++ post ∧
        stateB s = true ∧ stateB t = true := by
  simp only [fieldsB, prefixB_spec, seqB_spec, literalB_spec]
  constructor
  · rintro ⟨rest, rfl, s, rest', rfl, hs, rest'', rfl, t, last, rfl, ht, rfl⟩
    exact ⟨s, t, by simp [List.append_assoc], hs, ht⟩
  · rintro ⟨s, t, rfl, hs, ht⟩
    refine ⟨s ++ mid ++ t ++ post, by simp [List.append_assoc], s,
      mid ++ t ++ post, by simp [List.append_assoc], hs,
      t ++ post, by simp [List.append_assoc], t, post, rfl, ht, rfl⟩

theorem fieldsB_primrec {α : Type} [Primcodable α]
    {pre mid post : α → Chars}
    (hpre : Primrec pre) (hmid : Primrec mid) (hpost : Primrec post) :
    Primrec (fun x : α × Chars => fieldsB (pre x.1) (mid x.1) (post x.1) x.2) := by
  unfold fieldsB
  exact prefixB_primrec (parser := fun a =>
    seqB stateB (prefixB (mid a) (seqB stateB (literalB (post a))))) hpre
    (seqB_primrec (left := fun _ => stateB)
      (right := fun a => prefixB (mid a) (seqB stateB (literalB (post a))))
      (stateB_primrec.comp Primrec.snd).to₂
      (prefixB_primrec (parser := fun a => seqB stateB (literalB (post a))) hmid
        (seqB_primrec (left := fun _ => stateB)
          (right := fun a => literalB (post a))
          (stateB_primrec.comp Primrec.snd).to₂
          (literalB_primrec hpost).to₂).to₂).to₂).to₂

#print axioms stateB_spec_core
#print axioms stateB_primrec
#print axioms fieldsB_spec
#print axioms fieldsB_primrec

end Tile.Construction.Platform.ExecutablePassParser

set_option autoImplicit false
namespace Tile.Construction.Platform.ExecutablePassParser

open Tile.Construction.Native.CommonSelectSourceDecoder

theorem stateB_spec (chars : Chars) :
    stateB chars = true ↔ ∃ s : StateName, chars = codepoints s.text := by
  rw [stateB_spec_core]
  constructor
  · rintro (⟨n, hn⟩ | hs | ha | hp | ho)
    · exact ⟨.q n, hn⟩
    · exact ⟨.sel, hs⟩
    · exact ⟨.al, ha⟩
    · exact ⟨.pa, hp⟩
    · exact ⟨.out, ho⟩
  · rintro ⟨s, rfl⟩
    cases s with
    | q n => exact Or.inl ⟨n, rfl⟩
    | sel => exact Or.inr (Or.inl rfl)
    | al => exact Or.inr (Or.inr (Or.inl rfl))
    | pa => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | out => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

def passPrefixText (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) : String :=
  "c43-r1-BF" ++ toString d.val ++ ":north[north17[base,store[" ++
    p.text ++ "," ++ p.text ++ ":k"

def passMiddleText (p : Tile.Construction.Labels.SourceSpell.Parity) : String :=
  ",0,0," ++ p.text ++ ":k"

def passSuffixText (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) : String :=
  "," ++ (match p with | .e => "sa-sb" | .o => "sa-sa2") ++ "]]]" ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)

/-- The actual source spelling, not an independently assumed grammar.
The native side index is used unchanged; only `cbpFrameIndex` selects its suffix. -/
theorem framedPass_text (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (s t : StateName) :
    Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
        (storeLabel d p false s t) =
      passPrefixText d p ++ s.text ++ passMiddleText p ++ t.text ++ passSuffixText d p := by
  cases p <;>
    simp [storeLabel, wrap_eq, Tile.Construction.Frames.Frozen.label,
        Tile.Construction.Labels.SourceSpell.lab, stateSpell,
      bitText, Tile.Construction.Labels.SourceSpell.Parity.text, passPrefixText, passMiddleText,
          passSuffixText,
      String.append_assoc]
    <;> apply String.toList_injective
    <;> simp [String.toList_append]

theorem framedPass_codepoints (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (s t : StateName) :
    codepoints
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
      (storeLabel d p false s t)) =
      codepoints (passPrefixText d p) ++ codepoints s.text ++
      codepoints (passMiddleText p) ++ codepoints t.text ++ codepoints (passSuffixText d p) := by
  rw [framedPass_text]
  simp only [codepoints_append]

def passParityB (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (chars : Chars) :
    Bool :=
  fieldsB (codepoints (passPrefixText d p)) (codepoints (passMiddleText p))
    (codepoints (passSuffixText d p)) chars

theorem passParityB_spec (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (chars : Chars) :
    passParityB d p chars = true ↔
      ∃ s t : StateName, chars = codepoints
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
            (storeLabel d p false s t)) := by
  rw [passParityB, fieldsB_spec]
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨s, rfl⟩ := (stateB_spec a).mp ha
    obtain ⟨t, rfl⟩ := (stateB_spec b).mp hb
    exact ⟨s, t, h.trans (framedPass_codepoints d p s t).symm⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨codepoints s.text, codepoints t.text, framedPass_codepoints d p s t,
      (stateB_spec _).mpr ⟨s, rfl⟩, (stateB_spec _).mpr ⟨t, rfl⟩⟩

/-- A total PASS recognizer on first-order codepoint lists.
It performs only fixed-word comparisons, decimal scans, and bounded input cuts. -/
def passLabelB (d : Fin 4) (chars : List Nat) : Bool :=
  passParityB d .e chars || passParityB d .o chars

theorem passLabelB_spec (d : Fin 4) (chars : List Nat) :
    passLabelB d chars = true ↔
      ∃ (p : Tile.Construction.Labels.SourceSpell.Parity) (s t : StateName),
        chars =
            (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            d)
          (storeLabel d p false s t)).toList.map (fun c => c.toNat) := by
  simp only [passLabelB, Bool.or_eq_true, passParityB_spec]
  constructor
  · rintro (⟨s, t, h⟩ | ⟨s, t, h⟩)
    · exact ⟨.e, s, t, h⟩
    · exact ⟨.o, s, t, h⟩
  · rintro ⟨p, s, t, h⟩
    cases p with
    | e => exact Or.inl ⟨s, t, h⟩
    | o => exact Or.inr ⟨s, t, h⟩

theorem passParityB_primrec (p : Tile.Construction.Labels.SourceSpell.Parity) :
    Primrec (fun x : Fin 4 × List Nat => passParityB x.1 p x.2) := by
  unfold passParityB
  exact fieldsB_primrec
    (pre := fun d : Fin 4 => codepoints (passPrefixText d p))
    (mid := fun _ : Fin 4 => codepoints (passMiddleText p))
    (post := fun d : Fin 4 => codepoints (passSuffixText d p))
    (Primrec.dom_finite _) (Primrec.const _) (Primrec.dom_finite _)

theorem passLabelB_primrec :
    Primrec (fun x : Fin 4 × List Nat => passLabelB x.1 x.2) :=
  Primrec.or.comp (passParityB_primrec .e) (passParityB_primrec .o)

theorem passLabelB_computable :
    Computable (fun p : Fin 4 × List Nat => passLabelB p.1 p.2) :=
  passLabelB_primrec.to_comp

/-- Every input outside the exact framed source grammar returns `false`. -/
theorem passLabelB_false_iff (d : Fin 4) (chars : List Nat) :
    passLabelB d chars = false ↔
      ¬ ∃ (p : Tile.Construction.Labels.SourceSpell.Parity) (s t : StateName),
        chars =
            (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            d)
          (storeLabel d p false s t)).toList.map (fun c => c.toNat) := by
  rw [← passLabelB_spec]
  cases passLabelB d chars <;> simp

/-- Injective codepoints identify the actual String face, not just its bytes. -/
theorem passLabelB_string_spec (d : Fin 4) (label : String) :
    passLabelB d (codepoints label) = true ↔
      ∃ (p : Tile.Construction.Labels.SourceSpell.Parity) (s t : StateName),
        label =
            Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            d)
          (storeLabel d p false s t) := by
  rw [passLabelB_spec]
  constructor
  · rintro ⟨p, s, t, h⟩
    exact ⟨p, s, t, codepoints_injective h⟩
  · rintro ⟨p, s, t, rfl⟩
    exact ⟨p, s, t, rfl⟩

/-- The four prime-TAKE words are compared explicitly, with even parity only. -/
def takeLabelB (d : Fin 4) (chars : List Nat) : Bool :=
  literalB (codepoints (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (storeLabel d .e true (.q 0) (.q 2282)))) chars ||
  literalB (codepoints (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (storeLabel d .e true (.q 1) (.q 1046)))) chars ||
  literalB (codepoints (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (storeLabel d .e true (.q 1666) (.q 2282)))) chars ||
  literalB (codepoints (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (storeLabel d .e true (.q 2357) (.q 1046)))) chars

theorem takeLabelB_spec (d : Fin 4) (chars : List Nat) :
    takeLabelB d chars = true ↔
      ∃ s t : StateName, Tile.Construction.Take.Prime.SemTake s t ∧
        chars =
            (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            d)
          (storeLabel d .e true s t)).toList.map (fun c => c.toNat) := by
  simp only [takeLabelB, Bool.or_eq_true, or_assoc, literalB_spec]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.q 0, .q 2282, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨.q 1, .q 1046, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
    · exact ⟨.q 1666, .q 2282, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h⟩
    · exact ⟨.q 2357, .q 1046, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), h⟩
  · rintro ⟨s, t, hst, h⟩
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem takeLabelB_primrec :
    Primrec (fun x : Fin 4 × List Nat => takeLabelB x.1 x.2) := by
  have ht (s t : StateName) : Primrec (fun x : Fin 4 × List Nat =>
      literalB (codepoints (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex x.1)
        (storeLabel x.1 .e true s t))) x.2) :=
    literalB_primrec
      (word := fun d : Fin 4 => codepoints
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
            (storeLabel d .e true s t)))
      (Primrec.dom_finite _)
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (ht (.q 0) (.q 2282)) (ht (.q 1) (.q 1046)))
    (ht (.q 1666) (.q 2282))) (ht (.q 2357) (.q 1046))

theorem takeLabelB_computable :
    Computable (fun p : Fin 4 × List Nat => takeLabelB p.1 p.2) :=
  takeLabelB_primrec.to_comp

theorem takeLabelB_false_iff (d : Fin 4) (chars : List Nat) :
    takeLabelB d chars = false ↔
      ¬ ∃ s t : StateName, Tile.Construction.Take.Prime.SemTake s t ∧
        chars =
            (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            d)
          (storeLabel d .e true s t)).toList.map (fun c => c.toNat) := by
  rw [← takeLabelB_spec]
  cases takeLabelB d chars <;> simp

#print axioms stateB_spec
#print axioms framedPass_text
#print axioms framedPass_codepoints
#print axioms passParityB_spec
#print axioms passLabelB_spec
#print axioms passParityB_primrec
#print axioms passLabelB_primrec
#print axioms passLabelB_computable
#print axioms passLabelB_false_iff
#print axioms passLabelB_string_spec
#print axioms takeLabelB_spec
#print axioms takeLabelB_primrec
#print axioms takeLabelB_computable
#print axioms takeLabelB_false_iff

end Tile.Construction.Platform.ExecutablePassParser
