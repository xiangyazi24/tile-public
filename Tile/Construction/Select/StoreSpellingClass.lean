/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.DescriptorFacts
public import Tile.Construction.Labels.SourceSpell
import all Init.Prelude
import all Init.Data.Nat.Lemmas
import all Init.Data.Repr
import all Init.Core
import all Init.Data.String.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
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
# `SpellStoreClass`: a SELECT spelling that is a store label has a store class

`Tile.Construction.Take.LastClosed.SpellStoreClass odd` (a `StaticFacts` premise of field 8,
`take_last`) says: if `Tile.Construction.Family.SelectSpelling.spell d (odd, l)` is a source store
label `storeLabel d p bp s t`, then `l.1` is one of the two store classes
`Tile.Construction.Native.SelectClassifier.storeClass odd bp'` (even `112`/`184`, odd `116`/`194`).

`spellStoreClassU` proves it for `storeLabelU` / `storeClassU`, which are `storeLabel` /
`storeClass` with every definition copied verbatim (`bitTextU`, `stateSpellU`, `wrapU`), so the
Round3 adapter is definitional. The cases, by the descriptor lookup laws of
`Tile.Construction.Passes.Cbp.DescriptorFacts`:

* **invalid code** (`~CBP-invalid:…`), **`c43-r1-FUP0…`** and **`c43-r1-n…`** private entries:
  `sideSpell` keeps a prefix (`~`, `c43-r1-F`, `c43-r1-n`) that differs from `c43-r1-B`.
* **a `qHeads` head** (non-store templates, `BF0` private entries): the placeholder
  substitutions keep `c43-r1-BF0` and the head (`replace_keep`), the side substitution turns
  `BF0` into `BFd` and keeps the head (`replace_hit_keep`, `replace_keep`); the head is
  prefix-incomparable with `:north[north17[base,store[` (`qHeads_sep`).
* **a store shape** `c43-r1-BF0:north[north17[base,store[p,p:k{0},r,w,p:k{1},T]]]`: the three
  substitutions are computed exactly (`replace_one`, `replace_none`); comparing comma-separated
  fields with the store label forces `p` to be its parity, `r = 0` and `T` its tail, which
  holds only for the four store classes (`storeShapes_class`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook
open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)
open Tile.Construction.Select.Select (Label)

/-! ## 1. The store label, verbatim (`Tile.Construction.Native.SelectClassifierSourceWrite`) -/

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.bitText`, verbatim. -/
def bitTextU (bp : Bool) : String := if bp then "1" else "0"

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.stateSpell`, verbatim. -/
def stateSpellU (p : Tile.Construction.Labels.SourceSpell.Parity) (s : StateName) : String :=
  p.text ++ ":k" ++ s.text

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.wrap`, verbatim. -/
def wrapU (d : Fin 4) (raw : String) : String :=
  Tile.Construction.Labels.SourceSpell.pfx ("BF" ++ toString d.val)
    (Tile.Construction.Labels.SourceSpell.rlab "north"
        [Tile.Construction.Labels.SourceSpell.lab "north17" ["base", raw]])

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel`, verbatim. -/
def storeLabelU (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) : String :=
  wrapU d (Tile.Construction.Labels.SourceSpell.lab "store"
    [p.text, stateSpellU p s, "0", bitTextU bp, stateSpellU p t,
      match p with | .e => "sa-sb" | .o => "sa-sa2"])

/-- `Tile.Construction.Native.SelectClassifier.storeClass`, verbatim. -/
def storeClassU (odd bp : Bool) : Nat :=
  if odd then (if bp then 194 else 116) else (if bp then 184 else 112)

/-- The parity's store tail. -/
def tailText (p : Tile.Construction.Labels.SourceSpell.Parity) : String :=
  match p with | .e => "sa-sb" | .o => "sa-sa2"

theorem wrapU_eq (d : Fin 4) (raw : String) :
    wrapU d raw = "c43-r1-BF" ++ toString d.val ++ ":north[north17[base," ++ raw ++ "]]" := by
  apply String.toList_injective
  simp [wrapU, Tile.Construction.Labels.SourceSpell.pfx, Tile.Construction.Labels.SourceSpell.rlab,
      Tile.Construction.Labels.SourceSpell.lab,
    String.startsWith_string_iff, String.toList_append, List.append_assoc]

/-- The characters of a store label, field by field. -/
theorem storeLabelU_toList (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    (storeLabelU d p bp s t).toList =
      ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] ++ ((toString d.val).toList ++
        (storeChars ++ (p.text.toList ++ (',' :: (p.text.toList ++ (':' :: 'k' ::
          (s.text.toList ++ (',' :: '0' :: ',' :: ((bitTextU bp).toList ++ (',' ::
          (p.text.toList ++ (':' :: 'k' :: (t.text.toList ++ (',' ::
          ((tailText p).toList ++ [']', ']', ']']))))))))))))))) := by
  have ht : (match p with | .e => "sa-sb" | .o => "sa-sa2") = tailText p := by cases p <;> rfl
  unfold storeLabelU
  rw [ht, wrapU_eq]
  simp [Tile.Construction.Labels.SourceSpell.lab, stateSpellU, String.toList_append, storeChars,
    String.intercalate_cons_cons, String.intercalate_singleton]

/-! ## 2. Bytes and separators of the variable fields -/

/-- No byte of `A` equals `b`. -/
def NoByteBA (b : UInt8) (A : ByteArray) : Prop :=
  ∀ i (hi : i < A.size), A[i] ≠ b

instance (b : UInt8) (A : ByteArray) : Decidable (NoByteBA b A) :=
  inferInstanceAs (Decidable (∀ i (hi : i < A.size), A[i] ≠ b))

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

/-- `Tile.Construction.Passes.Delay.SpellingFields.nat_separator_absent`, for the comma. -/
theorem comma_not_mem_toString (n : Nat) : ',' ∉ (toString n).toList := by
  intro hm
  have hd : (',').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no comma
(`Tile.Construction.Native.CommonSelectSourceDecoder.StateName.comma_free`). -/
theorem stateText_comma (s : StateName) : ',' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using comma_not_mem_toString n
  | sel | al | pa | out => decide

theorem parity_comma (p : Tile.Construction.Labels.SourceSpell.Parity) : ',' ∉ p.text.toList := by
  cases p <;> decide

theorem bitTextU_comma (bp : Bool) : ',' ∉ (bitTextU bp).toList := by
  cases bp <;> decide

/-- `Tile.Construction.Passes.Delay.SpellingFields.list_separator_inj`, for characters. -/
theorem sep_inj (sep : Char) :
    ∀ (a b c d : List Char), sep ∉ a → sep ∉ c → a ++ sep :: b = c ++ sep :: d →
      a = c ∧ b = d
  | [], b, [], d, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _, x :: xs, _, _, hc, h => by
      have he : sep = x := (List.cons.inj h).1
      exact False.elim (hc (by simp [he]))
  | x :: xs, _, [], _, ha, _, h => by
      have he : x = sep := (List.cons.inj h).1
      exact False.elim (ha (by simp [he]))
  | x :: xs, b, y :: ys, d, ha, hc, h => by
      obtain ⟨hxy, htail⟩ := List.cons.inj h
      obtain ⟨hp, hs⟩ := sep_inj sep xs b ys d (fun hm => ha (List.mem_cons_of_mem x hm))
        (fun hm => hc (List.mem_cons_of_mem y hm)) htail
      exact ⟨by rw [hxy, hp], hs⟩

/-- Two lists with prefix-incomparable heads are different. -/
theorem prefix_contra {a b c d : List Char} (h : a ++ b = c ++ d) (h1 : ¬ a <+: c)
    (h2 : ¬ c <+: a) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hc, -⟩ | ⟨c', ha, -⟩
  · exact h1 ⟨a', hc.symm⟩
  · exact h2 ⟨c', ha.symm⟩

/-! ## 3. `NoStartIn` from bytes -/

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

/-- A prefix avoiding the first byte, followed by a string admitting no start. -/
theorem noStartIn_append_left {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) (hq : NoStartIn q pat) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_left (by omega), hb]
    intro he
    exact hp i h (by simpa using Option.some.inj he)
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

theorem h0BF : 0 < "BF0".toByteArray.size := by decide
theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide
theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide
theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide
theorem h0P0 : 0 < "{0}".toByteArray.size := by decide
theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide
theorem h0P1 : 0 < "{1}".toByteArray.size := by decide
theorem hbP1 : "{1}".toByteArray[0]'h0P1 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

/-! ## 4. `sideSpell` on the three kinds of side-`0` prefix -/

/-- A prefix with no start of `BF0` or `FUP0` is kept. -/
theorem side_keep (d : Fin 4) (P R : String) (hB : NoStartIn P "BF0")
    (hF : NoStartIn P "FUP0") : ∃ R', sideSpell d (P ++ R) = P ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep P R "BF0" ("BF" ++ toString d.val) (by decide) hB
  rw [h1]
  exact replace_keep P R1 "FUP0" _ (by decide) hF

/-- `c43-r1-BF0` and a head `Q` without `B`, `F`: the side changes and the head is kept. -/
theorem side_bf (d : Fin 4) (Q R : String) (hB : NoByte 66 Q) (hF : NoByte 70 Q) :
    ∃ R', sideSpell d ("c43-r1-BF0" ++ Q ++ R) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold sideSpell
  have e : "c43-r1-BF0" ++ Q ++ R = "c43-r1-" ++ ("BF0" ++ (Q ++ R)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  rw [e]
  obtain ⟨T1, h1⟩ := replace_hit_keep "c43-r1-" "BF0" Q R ("BF" ++ toString d.val) (by decide)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB)
  rw [h1]
  have e2 : "c43-r1-" ++ (("BF" ++ toString d.val) ++ (Q ++ T1)) =
      ("c43-r1-" ++ ("BF" ++ toString d.val) ++ Q) ++ T1 := by
    simp only [String.append_assoc]
  rw [e2]
  exact replace_keep _ T1 "FUP0" _ (by decide)
    (noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hF)

/-- `c43-r1-FUP0`: the side changes, keeping `c43-r1-F`. -/
theorem side_fup (d : Fin 4) (R : String) :
    ∃ R', sideSpell d ("c43-r1-FUP0" ++ R) = "c43-r1-F" ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep "c43-r1-FUP0" R "BF0" ("BF" ++ toString d.val) (by decide)
    (by decide +kernel)
  rw [h1]
  have e : "c43-r1-FUP0" ++ R1 = "c43-r1-" ++ ("FUP0" ++ ("" ++ R1)) := by
    rw [show ("c43-r1-FUP0" : String) = "c43-r1-" ++ "FUP0" by decide]
    simp only [String.append_assoc, String.empty_append]
  rw [e]
  obtain ⟨T1, h2⟩ := replace_hit_keep "c43-r1-" "FUP0" "" R1 ("FUP" ++ toString d.val)
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [h2]
  refine ⟨"UP" ++ toString d.val ++ T1, ?_⟩
  rw [show ("c43-r1-F" : String) = "c43-r1-" ++ "F" by decide,
    show ("FUP" : String) = "F" ++ "UP" by decide]
  simp only [String.append_assoc, String.empty_append]

/-! ## 5. The non-store cases -/

/-- The first eight characters of a store label. -/
theorem storeLabelU_head8 (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ X, (storeLabelU d p bp s t).toList = ['c', '4', '3', '-', 'r', '1', '-', 'B'] ++ X := by
  rw [storeLabelU_toList]
  exact ⟨_, rfl⟩

/-- A kept prefix incomparable with `c43-r1-B`. -/
theorem kept_ne (d : Fin 4) (P R : String) (hB : NoStartIn P "BF0") (hF : NoStartIn P "FUP0")
    (h1 : ¬ P.toList <+: ['c', '4', '3', '-', 'r', '1', '-', 'B'])
    (h2 : ¬ ['c', '4', '3', '-', 'r', '1', '-', 'B'] <+: P.toList)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool) (s t : StateName) :
    sideSpell d (P ++ R) ≠ storeLabelU d p bp s t := by
  intro h
  obtain ⟨R', hR'⟩ := side_keep d P R hB hF
  obtain ⟨X, hX⟩ := storeLabelU_head8 d p bp s t
  have hl := congrArg String.toList h
  rw [hR', hX, String.toList_append] at hl
  exact prefix_contra hl h1 h2

/-- The invalid-code fallback is not a store label. -/
theorem invalid_ne (d : Fin 4) (n : Nat) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) :
    sideSpell d ("~CBP-invalid:" ++ toString n) ≠ storeLabelU d p bp s t := by
  rw [show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact kept_ne d "~" _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) p bp s t

/-- A `c43-r1-n…` entry is not a store label. -/
theorem lft_ne (d : Fin 4) (R : String) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) : sideSpell d ("c43-r1-n" ++ R) ≠ storeLabelU d p bp s t :=
  kept_ne d "c43-r1-n" R (by decide +kernel) (by decide +kernel) (by decide) (by decide) p bp s t

/-- A `c43-r1-FUP0…` entry is not a store label. -/
theorem fup_ne (d : Fin 4) (R : String) (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool)
    (s t : StateName) : sideSpell d ("c43-r1-FUP0" ++ R) ≠ storeLabelU d p bp s t := by
  intro h
  obtain ⟨R', hR'⟩ := side_fup d R
  obtain ⟨X, hX⟩ := storeLabelU_head8 d p bp s t
  have hl := congrArg String.toList h
  rw [hR', hX, String.toList_append] at hl
  exact prefix_contra hl (by decide) (by decide)

/-- A `c43-r1-BF0` spelling with a `qHeads` head is not a store label. -/
theorem head_ne (d : Fin 4) (qc : List Char) (hq : qc ∈ qHeads) (R : String)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool) (s t : StateName) :
    sideSpell d ("c43-r1-BF0" ++ String.ofList qc ++ R) ≠ storeLabelU d p bp s t := by
  intro h
  obtain ⟨-, hnB, hnF⟩ := qHeads_noByte qc hq
  obtain ⟨R', hR'⟩ := side_bf d (String.ofList qc) R hnB hnF
  have hl := congrArg String.toList h
  rw [hR', storeLabelU_toList] at hl
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
  rw [← List.append_assoc, show "c43-r1-".toList ++ "BF".toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] by decide] at hl
  obtain ⟨h1, h2⟩ := qHeads_sep qc hq
  exact prefix_contra (List.append_cancel_left (List.append_cancel_left hl)) h1 h2

/-! ## 6. The store shapes, computed -/

/-- `:north[north17[base,store[p,p:k` (after `c43-r1-BF0`, before `{0}`). -/
def headS (P0 : String) : String := String.ofList storeChars ++ (P0 ++ ("," ++ (P0 ++ ":k")))

/-- `,r,w,p:k` (between `{0}` and `{1}`). -/
def midS (P0 R W : String) : String := "," ++ (R ++ ("," ++ (W ++ ("," ++ (P0 ++ ":k")))))

/-- `,T]]]` (after `{1}`). -/
def endS (TL : String) : String := "," ++ (TL ++ "]]]")

/-- A store-shaped template, split at its placeholders. -/
theorem shape_split (p0 r w tl : List Char) (t : String) (ht : t.toList = shapeChars p0 r w tl) :
    t = ("c43-r1-BF0" ++ headS (String.ofList p0)) ++ ("{0}" ++
      (midS (String.ofList p0) (String.ofList r) (String.ofList w) ++
        ("{1}" ++ endS (String.ofList tl)))) := by
  apply String.toList_injective
  rw [ht]
  simp [shapeChars, bf0Chars, headS, midS, endS, String.toList_append]

/-- No `{`, `B`, `F` byte. -/
def NoB (x : String) : Prop := NoByte 123 x ∧ NoByte 66 x ∧ NoByte 70 x

instance (x : String) : Decidable (NoB x) := by
  unfold NoB; infer_instance

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

theorem noB_comma : NoB "," := by decide
theorem noB_colk : NoB ":k" := by decide
theorem noB_close : NoB "]]]" := by decide
theorem noB_store : NoB (String.ofList storeChars) := by decide +kernel

theorem noB_headS {P0 : String} (h : NoB P0) : NoB (headS P0) :=
  noB_store.append (h.append (noB_comma.append (h.append noB_colk)))

theorem noB_midS {P0 R W : String} (hP : NoB P0) (hR : NoB R) (hW : NoB W) :
    NoB (midS P0 R W) :=
  noB_comma.append (hR.append (noB_comma.append (hW.append (noB_comma.append
    (hP.append noB_colk)))))

theorem noB_endS {TL : String} (h : NoB TL) : NoB (endS TL) :=
  noB_comma.append (h.append noB_close)

theorem pos_midS (P0 R W X : String) : 0 < (midS P0 R W ++ X).utf8ByteSize := by
  unfold midS
  rw [String.append_assoc]
  exact pos_append_left _ (by decide)

theorem pos_endS (TL : String) : 0 < (endS TL).utf8ByteSize := by
  unfold endS
  exact pos_append_left _ (by decide)

theorem pos_headS (P0 X : String) : 0 < (headS P0 ++ X).utf8ByteSize := by
  unfold headS
  rw [String.append_assoc]
  exact pos_append_left _ (by decide +kernel)

/-- **The side-`d` spelling of a store-shaped template, exactly.** -/
theorem store_spell (d : Fin 4) (P0 R W TL x y : String) (hP : NoB P0) (hR : NoB R)
    (hW : NoB W) (hT : NoB TL) (hx : NoB x) (hy : NoB y) :
    sideSpell d (((("c43-r1-BF0" ++ headS P0) ++ ("{0}" ++ (midS P0 R W ++
        ("{1}" ++ endS TL)))).replace "{0}" x).replace "{1}" y) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++
        (headS P0 ++ (x ++ (midS P0 R W ++ (y ++ endS TL))))) := by
  have hH := noB_headS hP
  have hM := noB_midS hP hR hW
  have hE := noB_endS hT
  have hA1 : NoByte 123 ("c43-r1-BF0" ++ headS P0) := NoByte.append (by decide) hH.1
  rw [replace_one _ "{0}" _ x (by decide) (pos_append_left _ (by decide)) (pos_midS _ _ _ _)
    (noStartIn_of_noByte' 123 h0P0 hbP0 hA1)
    (noStartIn_append_left 123 h0P0 hbP0 hM.1
      (noStartIn_append' 123 h0P0 hbP0 (by decide +kernel) hE.1))]
  have e2 : ("c43-r1-BF0" ++ headS P0) ++ (x ++ (midS P0 R W ++ ("{1}" ++ endS TL))) =
      (("c43-r1-BF0" ++ headS P0) ++ x ++ midS P0 R W) ++ ("{1}" ++ endS TL) := by
    simp only [String.append_assoc]
  rw [e2, replace_one _ "{1}" _ y (by decide)
    (pos_append_left _ (pos_append_left _ (pos_append_left _ (by decide)))) (pos_endS _)
    (noStartIn_of_noByte' 123 h0P1 hbP1 (NoByte.append (NoByte.append hA1 hx.1) hM.1))
    (noStartIn_of_noByte' 123 h0P1 hbP1 hE.1)]
  unfold sideSpell
  have e3 : (("c43-r1-BF0" ++ headS P0) ++ x ++ midS P0 R W) ++ (y ++ endS TL) =
      "c43-r1-" ++ ("BF0" ++ (headS P0 ++ (x ++ (midS P0 R W ++ (y ++ endS TL))))) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  have hB : NoB (headS P0 ++ (x ++ (midS P0 R W ++ (y ++ endS TL)))) :=
    hH.append (hx.append (hM.append (hy.append hE)))
  rw [e3, replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_headS _ _)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB.2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hB.2.2

/-- **Fields.** A store-shaped spelling equal to a store label has the label's parity letter,
read field `0` and the label's tail. -/
theorem store_fields (d : Fin 4) (p0 r w tl : List Char) (x y : String)
    (hp0 : ',' ∉ p0) (hr : ',' ∉ r) (hw : ',' ∉ w) (hx : ',' ∉ x.toList)
    (hy : ',' ∉ y.toList)
    (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool) (s t : StateName)
    (h : "c43-r1-" ++ (("BF" ++ toString d.val) ++
        (headS (String.ofList p0) ++ (x ++ (midS (String.ofList p0) (String.ofList r)
          (String.ofList w) ++ (y ++ endS (String.ofList tl)))))) =
      storeLabelU d p bp s t) :
    p0 = p.text.toList ∧ r = ['0'] ∧ tl = (tailText p).toList := by
  have hl := congrArg String.toList h
  rw [storeLabelU_toList] at hl
  simp [headS, midS, endS, String.toList_append] at hl
  obtain ⟨h1, hl⟩ := sep_inj ',' _ _ _ _ hp0 (parity_comma p) hl
  obtain ⟨-, hl⟩ := sep_inj ',' (p0 ++ ':' :: 'k' :: x.toList) _
    (p.text.toList ++ ':' :: 'k' :: s.text.toList) _ (by simp [hp0, hx])
    (by simp [parity_comma, stateText_comma])
    (by simpa only [List.append_assoc, List.cons_append] using hl)
  obtain ⟨h3, hl⟩ := sep_inj ',' r _ ['0'] _ hr (by decide)
    (by simpa only [List.cons_append, List.nil_append] using hl)
  obtain ⟨-, hl⟩ := sep_inj ',' w _ (bitTextU bp).toList _ hw (bitTextU_comma bp) hl
  obtain ⟨-, hl⟩ := sep_inj ',' (p0 ++ ':' :: 'k' :: y.toList) _
    (p.text.toList ++ ':' :: 'k' :: t.text.toList) _ (by simp [hp0, hy])
    (by simp [parity_comma, stateText_comma])
    (by simpa only [List.append_assoc, List.cons_append] using hl)
  exact ⟨h1, h3, List.append_cancel_right hl⟩

/-! ## 7. The class of a matching store shape -/

/-- Parity letter `p`, read field `0` and the tail of `p` occur only at the store classes. -/
theorem storeShapes_class (odd : Bool) : ∀ sh ∈ storeShapes odd,
    ∀ p ∈ [Tile.Construction.Labels.SourceSpell.Parity.e,
        Tile.Construction.Labels.SourceSpell.Parity.o],
      sh.2.1 = p.text.toList → sh.2.2.1 = ['0'] → sh.2.2.2.2 = (tailText p).toList →
        sh.1 = storeClassU odd false ∨ sh.1 = storeClassU odd true := by
  cases odd <;> decide +kernel

/-! ## 8. Reading the structural dictionaries -/

/-- What `nativeSpell?` can return. -/
theorem nativeSpell_some (odd : Bool) (l : Label) (v : String) (h : nativeSpell? odd l = some v) :
    (∃ (ar : Nat) (km : Bool) (t : String),
      (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t) ∧
      ((ar = 0 ∧ v = t) ∨ (ar = 1 ∧ ∃ x : String, v = t.replace "{0}" x) ∨
        (ar = 2 ∧ ∃ x y : String, (km = false → x ∈ stationNames ∧ y ∈ stationNames) ∧
          v = (t.replace "{0}" x).replace "{1}" y))) ∨
    (∃ j : Nat, (if odd then oddPrivate else evenPrivate)[j]? = some v) := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P at h ⊢
  dsimp only at h
  split at h
  · rename_i ar km t ht
    left
    refine ⟨ar, km, t, ht, ?_⟩
    split at h
    · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, hx⟩ := h
      exact Or.inr (Or.inl ⟨rfl, x, (Option.some.inj hx).symm⟩)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, hv⟩ := h
      refine Or.inr (Or.inr ⟨rfl, x, y, fun hk => ?_, (Option.some.inj hv).symm⟩)
      subst hk
      simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
      exact ⟨Array.mem_of_getElem? hx, Array.mem_of_getElem? hy⟩
    · cases h
  · right
    split at h
    · exact ⟨_, h⟩
    · cases h

theorem stationNames_text {x : String} (h : x ∈ stationNames) :
    ∃ s : StateName, x = s.text := by
  unfold stationNames at h
  obtain ⟨s, -, hs⟩ := Array.mem_map.mp h
  exact ⟨s, hs.symm⟩

/-! ## 9. `SpellStoreClass` -/

/-- **`SpellStoreClass`, grammar form.** If the side-`d` spelling of a SELECT label of parity
`odd` is a store label, its class code is a store class of parity `odd`. -/
theorem spellStoreClassU (odd : Bool) (d : Fin 4) (l : Label)
    (p : Tile.Construction.Labels.SourceSpell.Parity)
    (bp : Bool) (s t : StateName) (h : spell d (odd, l) = storeLabelU d p bp s t) :
    ∃ bp', l.1 = storeClassU odd bp' := by
  unfold spell at h
  cases hv : nativeSpell? odd l with
  | none =>
    rw [hv, Option.getD_none] at h
    exact absurd h (invalid_ne d l.1 p bp s t)
  | some v =>
    rw [hv, Option.getD_some] at h
    rcases nativeSpell_some odd l v hv with ⟨ar, km, tm, htm, hcase⟩ | ⟨j, hj⟩
    · rcases template_lookup_cases odd l.1 ar km tm htm with
        ⟨qc, hq, R, rfl⟩ | ⟨sh, hsh, hc, har, hkm, hts⟩
      · have hn : NoByte 123 ("c43-r1-BF0" ++ String.ofList qc) :=
          NoByte.append (by decide) (qHeads_noByte qc hq).1
        have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
        have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
        have hkeep : ∃ R', v = "c43-r1-BF0" ++ String.ofList qc ++ R' := by
          rcases hcase with ⟨-, rfl⟩ | ⟨-, x, rfl⟩ | ⟨-, x, y, -, rfl⟩
          · exact ⟨R, rfl⟩
          · exact replace_keep _ R "{0}" x (by decide) n0
          · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
            rw [h1]
            exact replace_keep _ R1 "{1}" y (by decide) n1
        obtain ⟨R', rfl⟩ := hkeep
        exact absurd h (head_ne d qc hq R' p bp s t)
      · subst har
        subst hkm
        rcases hcase with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, x, y, hxy, rfl⟩
        · cases h0
        · cases h1
        · obtain ⟨hx, hy⟩ := hxy rfl
          obtain ⟨sx, rfl⟩ := stationNames_text hx
          obtain ⟨sy, rfl⟩ := stationNames_text hy
          obtain ⟨⟨P1, P2, P3, Pc⟩, ⟨R1, R2, R3, Rc⟩, ⟨W1, W2, W3, Wc⟩,
            ⟨T1, T2, T3⟩⟩ :=
            storeShapes_fields odd sh hsh
          rw [shape_split _ _ _ _ tm hts, store_spell d _ _ _ _ _ _ ⟨P1, P2, P3⟩
            ⟨R1, R2, R3⟩ ⟨W1, W2, W3⟩ ⟨T1, T2, T3⟩ (stateText_noByte sx)
            (stateText_noByte sy)] at h
          obtain ⟨e1, e2, e3⟩ := store_fields d _ _ _ _ _ _ Pc Rc Wc (stateText_comma sx)
            (stateText_comma sy) p bp s t h
          rcases storeShapes_class odd sh hsh p (by cases p <;> simp) e1 e2 e3 with h' | h'
          · exact ⟨false, hc ▸ h'⟩
          · exact ⟨true, hc ▸ h'⟩
    · rcases private_lookup_cases odd j v hj with
        ⟨qc, hq, R, rfl⟩ | ⟨R, rfl⟩ | ⟨R, rfl⟩
      · exact absurd h (head_ne d qc hq R p bp s t)
      · exact absurd h (fup_ne d R p bp s t)
      · exact absurd h (lft_ne d R p bp s t)

end Tile.Construction.Select.StoreSpelling

#print axioms Tile.Construction.Select.StoreSpelling.storeLabelU_toList
#print axioms Tile.Construction.Select.StoreSpelling.head_ne
#print axioms Tile.Construction.Select.StoreSpelling.store_spell
#print axioms Tile.Construction.Select.StoreSpelling.store_fields
#print axioms Tile.Construction.Select.StoreSpelling.spellStoreClassU
