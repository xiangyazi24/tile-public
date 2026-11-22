/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.StockSpell
public import Tile.Construction.Select.LaunchHeadSep
import all Tile.Construction.Labels.StringReplaceCertificate
import all Init.Core
import all Init.Data.List.Lemmas
import all Init.Data.Nat.Lemmas
import all Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import all Mathlib.Algebra.CharZero.Defs
import all Init.Prelude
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
# H1: even SELECT stock labels that spell alike have the same class and values

`Tile.Construction.Select.Fibres.SpellInjCanon k` (H1, the `h1` field of
`Tile.Construction.Select.Confine.Facts`, field 8 `take_last`): two labels of the even stock of side
`k` with the same spelling `Tile.Construction.Family.SelectSpelling.spell k (false, ·)` have the
same values and the same canonical class (`canon` merges the three duplicate templates `277 ~ 226`,
`284 ~ 233`, `285 ~ 234`).

`spellInjU` proves it for any two even labels whose template exists and whose spelling succeeds
(`Tile.Construction.Select.StockSpell.stock_valid` gives both for stock labels). The Round3 adapter
is `Tile.Construction.Select.SpellInjProved.h1`.

## The proof

* **The table** (`injTbl`, one `decide +kernel` check `tbl_ok`): each of the 288 even templates
  is `c43-r1-BF0 ++ P ++ {0} ++ mid ++ {1} ++ suf` (as many placeholders as its arity), with the
  pieces stored as characters.
* **Raw spelling** (`raw_form`): the placeholder substitutions are computed exactly
  (`replace_one`); the raw spelling is `c43-r1-BF0 ++ tailS E x y` for the names `x`, `y`.
* **Side spelling** (`spell_form`): `BF0` becomes `BF<k>` once and `FUP0` never occurs
  (`side_tail`). `NoOcc` is a weak `NoStartIn` for a template ending in `#FUP`
  (`replace_none_occ`).
* **Entry checks** (`entries_ok`): no `{`, `B` after the head, no `F` after the first
  placeholder, no `FUP0`, and a `,` or `]` after each placeholder.
* **Names**: station names by their structure (`stateText_noByte`, `stateText_comma`,
  `stateText_rbr`, `text_inj`, and `order_ok`: `stationPositiveQOrder` has no repetition, by the
  rule of the decimal spelling order, `decimalOrder_nodup`); key names by their rule
  (`keyNames_nodup`, `key_nameP`: the thirteen literal names by one byte check `keyLit_ok`,
  `dormant-q<n>` by `dq_inj`, `dq_nameP` and `n ≥ 1`).
* **Pairs** (`pairs_ok`, one `decide +kernel` check over all 288 × 288 pairs): equal entries have
  the same `canon`; different entries are told apart by their first literal `P`, their last
  literal, or (two arity-two entries with the same `P`) the literal between the placeholders.
  On the tails, a name contains neither `,` nor `]`, so the names are cut out (`sep_inj2`,
  `tail_inj`), and name injectivity gives the values.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open Tile.Construction.Labels.StringReplaceCertificate
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.StoreSpelling
open Tile.Construction.Prefix.Q6ECodebook (asciiDecode asciiDecode_toList)
open Tile.Construction.Select.Select (Label)
open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-! ## 1. No occurrence (weak form) -/

/-- No occurrence of `pat` lies inside `p` (starts near the end are not constrained). -/
def NoOcc (p pat : String) : Prop :=
  ∀ q, q < p.toByteArray.size → q + pat.toByteArray.size ≤ p.toByteArray.size →
    ∃ k, k < pat.toByteArray.size ∧ p.toByteArray[q + k]? ≠ pat.toByteArray[k]?

instance (p pat : String) : Decidable (NoOcc p pat) := by
  unfold NoOcc; infer_instance

theorem noOcc_of_noStartIn {p pat : String} (h : NoStartIn p pat) : NoOcc p pat := by
  intro q hq _
  obtain ⟨k, hk, -, hne⟩ := h q hq
  exact ⟨k, hk, hne⟩

/-- Two pieces admitting no start. -/
theorem noStartIn_append_both {p q pat : String} (hp : NoStartIn p pat) (hq : NoStartIn q pat) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF


theorem pos_append_right (a : String) {b : String} (h : 0 < b.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

/-! ## 2. The template table -/

/-- An even template `c43-r1-BF0 ++ P ++ {0} ++ mid ++ {1} ++ suf`, cut at its placeholders
(arity `ar`, key mode `km`). -/
structure TEntry where
  ar : ℕ
  km : Bool
  P : List Char
  mid : List Char
  suf : List Char
deriving DecidableEq

/-- The template text of an entry. -/
def TEntry.tmpl (E : TEntry) : String :=
  "c43-r1-BF0" ++ match E.ar with
    | 0 => String.ofList E.P
    | 1 => String.ofList E.P ++ ("{0}" ++ String.ofList E.suf)
    | _ => String.ofList E.P ++ ("{0}" ++ (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf)))

def injTbl : List TEntry := [
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'A',
      'L', 'I', 'G', 'N'], [], []⟩,
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'F',
      'U', 'P'], [], []⟩,
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'P',
      'A', 'C', 'E'], [], []⟩,
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'b',
      't', 'e', 'r', 'm'], [], []⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '3', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '6', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '6', '1', ']']⟩,
  ⟨1, false, [':', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e', ','], [], [']']⟩,
  ⟨1, true, [':', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ','], [], [']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'b', 'i', '[', 'e', ',', 'e', ':', 'k'], [], [']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'c', 'p', '[', 'e', ',', 'e', ':', 'k'], [], [']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':', 'k'], [],
      [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':', 'k'], [],
      [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '2', ']', ']', ']']⟩,
  ⟨1, false, [':', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ','], [], [']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '6', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩
]

/-- `,` or `]`: the characters that may follow a placeholder. -/
def isSep (c : Char) : Bool := c == ',' || c == ']'

/-- The list begins with `,` or `]`. -/
def sepHead : List Char → Bool
  | c :: _ => isSep c
  | [] => false

/-- The per-entry conditions. -/
def EntryOK (E : TEntry) : Prop :=
  E.ar ≤ 2 ∧ (E.ar ≤ 1 → E.mid = []) ∧ (E.ar = 0 → E.suf = []) ∧
  0 < (String.ofList E.P).utf8ByteSize ∧
  NoByte 123 (String.ofList E.P) ∧ NoByte 123 (String.ofList E.mid) ∧
  NoByte 123 (String.ofList E.suf) ∧
  NoByte 66 (String.ofList E.P) ∧ NoByte 66 (String.ofList E.mid) ∧
  NoByte 66 (String.ofList E.suf) ∧
  NoByte 70 (String.ofList E.mid) ∧ NoByte 70 (String.ofList E.suf) ∧
  (E.ar = 0 → NoOcc (String.ofList E.P) "FUP0") ∧
  (1 ≤ E.ar → NoStartIn (String.ofList E.P) "FUP0") ∧
  (1 ≤ E.ar → sepHead E.suf = true ∧ 0 < (String.ofList E.suf).utf8ByteSize) ∧
  (E.ar = 2 → sepHead E.mid = true) ∧
  (E.km = true → E.ar = 1 ∧ E.suf = [']'])

instance (E : TEntry) : Decidable (EntryOK E) := by
  unfold EntryOK; infer_instance

/-- `Tile.Construction.Select.Fibres.canon`, verbatim. -/
def canonU (c : ℕ) : ℕ :=
  if c = 277 then 226 else if c = 284 then 233 else if c = 285 then 234 else c

/-- The literal after the last placeholder (the whole tail at arity `0`). -/
def lastLit (E : TEntry) : List Char := if E.ar = 0 then E.P else E.suf

/-- Neither list is a prefix of the other. -/
def incompP (a b : List Char) : Bool := !a.isPrefixOf b && !b.isPrefixOf a

/-- Neither list is a suffix of the other. -/
def incompS (a b : List Char) : Bool := !a.isSuffixOf b && !b.isSuffixOf a

/-- Two different entries are told apart by their first literal, their last literal, or (two
arity-two entries with the same first literal) the literal between the placeholders. -/
def distinct (E E' : TEntry) : Bool :=
  incompP E.P E'.P || incompS (lastLit E) (lastLit E') ||
    (E.P == E'.P && E.ar == 2 && E'.ar == 2 && incompP E.mid.tail E'.mid.tail)

/-- The pair check: equal entries have the same canonical class; different entries are told
apart. -/
def pairOK (c : ℕ) (E : TEntry) (c' : ℕ) (E' : TEntry) : Bool :=
  if E = E' then canonU c == canonU c' else distinct E E'

theorem tbl_ok : injTbl.length = 288 ∧ evenTemplates.size = 288 ∧
    allIdx (fun i E => decide (evenTemplates[i]? = some (E.ar, E.km, E.tmpl))) 0 injTbl = true := by
  decide +kernel

theorem entries_ok : ∀ E ∈ injTbl, EntryOK E := by
  decide +kernel

theorem pairs_ok :
    allIdx (fun c E => allIdx (fun c' E' => pairOK c E c' E') 0 injTbl) 0 injTbl = true := by
  decide +kernel

/-! ## 3. The name tables -/

/-- The name table of a key mode. -/
def names : Bool → Array String
  | true => keyNames
  | false => stationNames

theorem names_eq (km : Bool) : names km = if km = true then keyNames else stationNames := by
  cases km <;> simp [names]

/-- The bytes of a string, as numbers. -/
def bytesN (x : String) : List ℕ := x.toByteArray.data.toList.map UInt8.toNat

/-- Strict lexicographic order. -/
def ltN : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && ltN as bs)

/-- A strictly increasing list. -/
def chainN : List (List ℕ) → Bool
  | a :: b :: rest => ltN a b && chainN (b :: rest)
  | _ => true

/-- The byte conditions of a key name: no `{`, `B`, `,`, `]`, and no `F` unless it is `FUP`. -/
def keyOK (bs : List ℕ) : Bool :=
  !bs.contains 123 && !bs.contains 66 && !bs.contains 44 && !bs.contains 93 &&
    (!bs.contains 70 || bs == [70, 85, 80])

/-- A list without repetitions, by a bit mask. -/
def nodupMask : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, m => !(m.testBit k) && nodupMask ks (m ||| 2 ^ k)

/-- The numbers of `decimalOrderFrom` from a positive number are positive. -/
theorem decimalOrderFrom_pos (N : ℕ) : ∀ (fuel n : ℕ), 1 ≤ n → ∀ m ∈ decimalOrderFrom N fuel n, 1 ≤
    m
  | 0, _, _, m, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, hn, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hn
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hm
        exact decimalOrderFrom_pos N fuel (10 * n + d) (by omega) m hd
    · simp at hm

theorem usedQOrder_pos (m : ℕ) (hm : m ∈ usedQOrder) : 1 ≤ m := by
  simp only [usedQOrder, decimalOrder, List.mem_filter, List.mem_flatMap] at hm
  obtain ⟨⟨d, -, hd⟩, -⟩ := hm
  exact decimalOrderFrom_pos 2903 4 (d + 1) (by omega) m hd

/-- `m / 10 ^ j = n`: every number listed from `n` has `n` as a decimal prefix. -/
theorem decimalOrderFrom_prefix (N : ℕ) :
    ∀ (fuel n m : ℕ), m ∈ decimalOrderFrom N fuel n → ∃ j, m / 10 ^ j = n
  | 0, _, _, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨0, by simp⟩
      · obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) m hm
        have hd10 : d < 10 := List.mem_range.mp hd
        refine ⟨j + 1, ?_⟩
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hj]
        omega
    · simp at hm

/-- A shorter decimal prefix is at most a tenth of a longer one. -/
theorem prefix_lt {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b) (h : j < j') :
    10 * b ≤ a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hb' : b = a / 10 ^ (t + 1) := by
    rw [← hb, ← ha, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have h10 : 10 ≤ 10 ^ (t + 1) :=
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : a / 10 ^ (t + 1) ≤ a / 10 := Nat.div_le_div_left h10 (by norm_num)
  omega

/-- Two decimal prefixes of the same number with the same number of digits are equal. -/
theorem prefix_unique {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b)
    (hab : a < 10 * b) (hba : b < 10 * a) : a = b := by
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · have := prefix_lt ha hb h
    omega
  · exact ha.symm.trans hb
  · have := prefix_lt hb ha h
    omega

theorem decimalOrderFrom_nodup (N : ℕ) :
    ∀ (fuel n : ℕ), 1 ≤ n → (decimalOrderFrom N fuel n).Nodup
  | 0, _, _ => by simp [decimalOrderFrom]
  | fuel + 1, n, hn => by
    simp only [decimalOrderFrom]
    split
    · refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp h
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) n hd
        have : n / 10 ^ j ≤ n := Nat.div_le_self n _
        omega
      · refine List.nodup_flatMap.mpr
          ⟨fun d _ => decimalOrderFrom_nodup N fuel (10 * n + d) (by omega), ?_⟩
        refine (show (List.range 10).Nodup from List.nodup_range).pairwise_of_forall_ne
          fun d hd d' hd' hne => ?_
        intro m h1 h2
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel _ m h1
        obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N fuel _ m h2
        have hd10 := List.mem_range.mp hd
        have hd'10 := List.mem_range.mp hd'
        have := prefix_unique hj hj' (by omega) (by omega)
        omega
    · simp

/-- The decimal spelling order has no repetition, by its rule. -/
theorem decimalOrder_nodup (N : ℕ) : (decimalOrder N).Nodup := by
  unfold decimalOrder
  refine List.nodup_flatMap.mpr ⟨fun d _ => decimalOrderFrom_nodup N 4 (d + 1) (by omega), ?_⟩
  refine (show (List.range 9).Nodup from List.nodup_range).pairwise_of_forall_ne
    fun d hd d' hd' hne => ?_
  intro m h1 h2
  obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N 4 _ m h1
  obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N 4 _ m h2
  have hd9 := List.mem_range.mp hd
  have hd'9 := List.mem_range.mp hd'
  have := prefix_unique hj hj' (by omega) (by omega)
  omega

theorem stationPositiveQOrder_nodup : stationPositiveQOrder.toList.Nodup := by
  have h : usedQOrder.Nodup := (decimalOrder_nodup 2903).filter _
  have he : stationPositiveQOrder.toList = usedQOrder.map (· - 1) := by
    simp [stationPositiveQOrder]
  rw [he]
  refine h.map_on fun x hx y hy hxy => ?_
  have := usedQOrder_pos x hx
  have := usedQOrder_pos y hy
  omega

theorem nodupMask_of_nodup : ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ k ∈ l, m.testBit k = false) →
    nodupMask l m = true
  | [], _, _, _ => rfl
  | k :: ks, m, hl, hm => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hl
    have hmk : m.testBit k = false := hm k (by simp)
    simp only [nodupMask, hmk, Bool.not_false, Bool.true_and]
    refine nodupMask_of_nodup ks _ hks fun j hj => ?_
    have hjk : k ≠ j := fun h => hk (h ▸ hj)
    have hmj : m.testBit j = false := hm j (by simp [hj])
    simp [Nat.testBit_or, hmj, Nat.testBit_two_pow, hjk]

/-- `stationPositiveQOrder` has no repetition: it is the decimal spelling order of the used state
numbers less one (`decimalOrder_nodup`). -/
theorem order_ok : nodupMask stationPositiveQOrder.toList 0 = true :=
  nodupMask_of_nodup _ 0 stationPositiveQOrder_nodup (fun k _ => by simp)


/-! ## 4. Names: separators, bytes, injectivity -/

/-- A character `z` with `isSep z` is `,` or `]`. -/
theorem isSep_cases {z : Char} (h : isSep z = true) : z = ',' ∨ z = ']' := by
  simpa [isSep] using h

/-- `]` is not a digit of a numeral. -/
theorem rbr_not_mem_toString (n : Nat) : ']' ∉ (toString n).toList := by
  intro hm
  have hd : (']').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no `]`. -/
theorem stateText_rbr (s : StateName) : ']' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using rbr_not_mem_toString n
  | sel | al | pa | out => decide

/-- Numerals are injective. -/
theorem toString_inj {n m : ℕ} (h : toString n = toString m) : n = m := by
  have h2 := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList] at h2
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h2
  simpa using this

/-- Station names are injective. -/
theorem text_inj (a b : StateName) (h : a.text = b.text) : a = b := by
  cases a with
  | q n =>
    cases b with
    | q m =>
      have h2 := congrArg String.toList h
      simp only [StateName.text, String.toList_append] at h2
      rw [toString_inj (String.toList_injective (List.append_cancel_left h2))]
    | _ => exact absurd h (stateName_text_ne_q n _ (by decide))
  | _ =>
    cases b with
    | q m => exact absurd h.symm (stateName_text_ne_q m _ (by decide))
    | _ => first | rfl | exact absurd h (by decide)

theorem nodupMask_spec : ∀ (l : List ℕ) (m : ℕ), nodupMask l m = true →
    l.Nodup ∧ ∀ k ∈ l, m.testBit k = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | k :: ks, m, h => by
    simp only [nodupMask, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := nodupMask_spec ks _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hk => ?_, h1⟩, ?_⟩
    · have := h2 k hk
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at this
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · have := h2 j hj
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem stationStateNames_nodup : stationStateNames.toList.Nodup := by
  have hq := (nodupMask_spec _ 0 order_ok).1
  unfold stationStateNames
  rw [Array.toList_append, Array.toList_map, List.nodup_append]
  refine ⟨by simp, hq.map (fun a b h => by simpa using h), ?_⟩
  intro a ha b hb hab
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hab

theorem station_inj (a b : ℕ) (ha : a < stationNames.size) (hb : b < stationNames.size)
    (h : stationNames[a] = stationNames[b]) : a = b := by
  simp only [stationNames, Array.getElem_map] at h
  have h2 := text_inj _ _ h
  have ha' : a < stationStateNames.toList.length := by simpa [stationNames] using ha
  have hb' : b < stationStateNames.toList.length := by simpa [stationNames] using hb
  rw [← Array.getElem_toList (h := by simpa using ha'),
    ← Array.getElem_toList (h := by simpa using hb')] at h2
  exact (stationStateNames_nodup.getElem_inj_iff).mp h2

theorem ltN_irrefl : ∀ a : List ℕ, ltN a a = false
  | [] => rfl
  | a :: as => by simp [ltN, ltN_irrefl as]

theorem ltN_trans : ∀ a b c : List ℕ, ltN a b = true → ltN b c = true → ltN a c = true
  | [], [], _, h, _ => by simp [ltN] at h
  | [], _ :: _, [], _, h => by simp [ltN] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [ltN] at h
  | _ :: _, _ :: _, [], _, h => by simp [ltN] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [ltN, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, ltN_trans as bs cs h1 h2⟩

theorem chainN_pairwise : ∀ l : List (List ℕ), chainN l = true →
    l.Pairwise (fun a b => ltN a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [chainN, Bool.and_eq_true] at h
    have ih := chainN_pairwise (b :: rest) h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact ltN_trans _ _ _ h.1 (List.rel_of_pairwise_cons ih hz)

/-! ### Key names, by their rule

`keyNames` is twelve fixed names, `dormant-q<n>` for the used state numbers `n` (`usedQOrder`, the
decimal spelling order) and `halt`. The thirteen literal names are checked by their bytes; the
numbered names by the rule: `dormant-q` followed by a decimal numeral, injective in `n`
(`toString_inj`), with `n ≥ 1`. -/

/-- The key names before the numbered ones. -/
def keyFixed : List String :=
  ["ALIGN", "FUP", "PACE", "bterm", "dormant-A", "dormant-H.al", "dormant-H.out", "dormant-H.pa",
    "dormant-H.sel", "dormant-P", "dormant-bad", "dormant-q0"]

/-- The key name of state number `n`. -/
def dq (n : ℕ) : String := "dormant-q" ++ toString n

theorem keyNames_toList : keyNames.toList = keyFixed ++ usedQOrder.map dq ++ ["halt"] := by
  have hdq : (fun n : ℕ => "dormant-q" ++ toString n) = dq := rfl
  have hfix : (["ALIGN", "FUP", "PACE", "bterm", "dormant-A", "dormant-H.al", "dormant-H.out",
      "dormant-H.pa", "dormant-H.sel", "dormant-P", "dormant-bad", "dormant-q0"] : List String) =
      keyFixed := rfl
  simp only [keyNames, List.toList_toArray, hdq, hfix]

/-- The byte conditions and the strict order of the thirteen literal key names. -/
theorem keyLit_ok : ((keyFixed ++ ["halt"]).map bytesN).all keyOK = true ∧
    chainN ((keyFixed ++ ["halt"]).map bytesN) = true := by
  decide +kernel

theorem bytesN_append (x y : String) : bytesN (x ++ y) = bytesN x ++ bytesN y := by
  simp only [bytesN, String.toByteArray_append, ByteArray.data_append, Array.toList_append,
      List.map_append]

theorem dq_inj {n m : ℕ} (h : dq n = dq m) : n = m := by
  have h2 := congrArg String.toList h
  simp only [dq, String.toList_append] at h2
  exact toString_inj (String.toList_injective (List.append_cancel_left h2))

theorem dq_zero : dq 0 = "dormant-q0" := by
  apply String.toList_injective
  rw [dq, String.toList_append, Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  first | decide | rfl

/-- A numbered key name begins with the bytes of `dormant-q`. -/
theorem dq_ne (n : ℕ) (L : String) (hL : (bytesN L).take 9 ≠ bytesN "dormant-q") : dq n ≠ L := by
  intro h
  apply hL
  rw [← h, dq, bytesN_append]
  have h9 : (bytesN "dormant-q").length = 9 := by decide +kernel
  rw [← h9, List.take_left]

/-- The used state numbers have no repetition (`order_ok`). -/
theorem usedQOrder_nodup : usedQOrder.Nodup := by
  have h : (usedQOrder.map (· - 1)).Nodup := (nodupMask_spec _ 0 order_ok).1
  exact h.of_map

theorem nodup_of_chainN (l : List String) (h : chainN (l.map bytesN) = true) : l.Nodup := by
  have hp := chainN_pairwise _ h
  have hn : (l.map bytesN).Nodup :=
    hp.imp (fun {x y} hxy he => by rw [he, ltN_irrefl] at hxy; cases hxy)
  exact hn.of_map

theorem keyNames_nodup : keyNames.toList.Nodup := by
  rw [keyNames_toList]
  have hLit := nodup_of_chainN _ keyLit_ok.2
  rw [List.nodup_append] at hLit
  obtain ⟨hF, -, hFh⟩ := hLit
  have hB : (usedQOrder.map dq).Nodup := usedQOrder_nodup.map (fun _ _ h => dq_inj h)
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hF, hB, ?_⟩, List.nodup_singleton _, ?_⟩
  · intro a ha b hb hab
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
    have hn0 : n ≠ 0 := by have := usedQOrder_pos n hn; omega
    have hq0 : dq n ≠ "dormant-q0" := fun h => hn0 (dq_inj (h.trans dq_zero.symm))
    simp only [keyFixed, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hq0 hab.symm
      | exact dq_ne n _ (by decide +kernel) hab.symm
  · intro a ha c hc hac
    rw [List.mem_singleton] at hc
    subst hc
    rcases List.mem_append.mp ha with ha | ha
    · exact hFh a ha "halt" (List.mem_singleton_self _) hac
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp ha
      exact dq_ne n "halt" (by decide +kernel) hac

theorem key_inj (a b : ℕ) (ha : a < keyNames.size) (hb : b < keyNames.size)
    (h : keyNames[a] = keyNames[b]) : a = b := by
  rw [← Array.getElem_toList (h := by simpa using ha),
    ← Array.getElem_toList (h := by simpa using hb)] at h
  exact (keyNames_nodup.getElem_inj_iff).mp h

/-- **Name injectivity.** -/
theorem names_inj (km : Bool) (a b : ℕ) (ha : a < (names km).size) (hb : b < (names km).size)
    (h : (names km)[a] = (names km)[b]) : a = b := by
  cases km
  · exact station_inj a b ha hb h
  · exact key_inj a b ha hb h

/-- What the spelling needs of a name. -/
structure NameP (km : Bool) (x : String) : Prop where
  b123 : NoByte 123 x
  b66 : NoByte 66 x
  b70 : km = false → NoByte 70 x
  fup : km = true → NoStartIn (x ++ "]") "FUP0"
  sep : ∀ z ∈ x.toList, isSep z = false

theorem nameP_empty (km : Bool) : NameP km "" :=
  ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, by simp⟩

/-- A byte absent from `bytesN x`. -/
theorem noByte_of_bytesN {b : UInt8} {x : String} (h : (bytesN x).contains b.toNat = false) :
    NoByte b x := by
  intro i hi he
  have hm : b.toNat ∈ bytesN x := by
    unfold bytesN
    refine List.mem_map.mpr ⟨b, ?_, rfl⟩
    rw [← he, ByteArray.getElem_eq_getElem_data]
    exact Array.getElem_mem_toList _
  simp [hm] at h

/-- The bytes of each character of a string are among its bytes. -/
theorem char_bytes {x : String} {z : Char} (hz : z ∈ x.toList) :
    ∀ b ∈ String.utf8EncodeChar z, b.toNat ∈ bytesN x := by
  intro b hb
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hz
  have hx : x.toByteArray = List.utf8Encode x.toList := by
    conv_lhs => rw [← String.ofList_toList (s := x)]
    exact String.toByteArray_ofList
  unfold bytesN
  rw [hx, hl, List.utf8Encode_append, List.utf8Encode_cons, List.utf8Encode_singleton]
  simp only [ByteArray.data_append, Array.toList_append, List.map_append, List.mem_append]
  refine Or.inr (Or.inl ?_)
  rw [List.toList_data_toByteArray]
  exact List.mem_map.mpr ⟨b, hb, rfl⟩

theorem sep_of_bytes {x : String} (h44 : (bytesN x).contains 44 = false)
    (h93 : (bytesN x).contains 93 = false) : ∀ z ∈ x.toList, isSep z = false := by
  intro z hz
  cases hs : isSep z with
  | false => rfl
  | true =>
    rcases isSep_cases hs with rfl | rfl
    · have h := char_bytes hz 44 (by decide)
      exact absurd (by simpa using h : 44 ∈ bytesN x) (by simpa using h44)
    · have h := char_bytes hz 93 (by decide)
      exact absurd (by simpa using h : 93 ∈ bytesN x) (by simpa using h93)

theorem station_nameP (a : ℕ) (ha : a < stationNames.size) : NameP false stationNames[a] := by
  have hb := stationName_noB a ha
  refine ⟨hb.1, hb.2.1, fun _ => hb.2.2, fun h => absurd h (by decide), ?_⟩
  simp only [stationNames, Array.getElem_map]
  intro z hz
  cases hs : isSep z with
  | false => rfl
  | true =>
    rcases isSep_cases hs with rfl | rfl
    · exact absurd hz (stateText_comma _)
    · exact absurd hz (stateText_rbr _)

/-- A key name with the byte conditions has what the spelling needs. -/
theorem lit_nameP (x : String) (hk : keyOK (bytesN x) = true) : NameP true x := by
  simp only [keyOK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨h123, h66⟩, h44⟩, h93⟩, h70⟩ := hk
  refine ⟨noByte_of_bytesN (b := 123) h123, noByte_of_bytesN (b := 66) h66,
    fun h => absurd h (by decide), fun _ => ?_, sep_of_bytes h44 h93⟩
  rcases h70 with h70 | h70
  · exact noStartIn_of_noByte' 70 h0FUP hbFUP
      ((noByte_of_bytesN (b := 70) h70).append (by decide))
  · have hx : x = "FUP" := by
      apply String.toByteArray_inj.mp
      apply ByteArray.ext
      apply Array.toList_inj.mp
      have hinj : Function.Injective UInt8.toNat := fun _ _ h => UInt8.toNat_inj.mp h
      apply List.map_injective_iff.mpr hinj
      change bytesN x = bytesN "FUP"
      rw [h70]
      decide
    rw [hx]
    decide

/-- A digit character is not a separator. -/
theorem sep_toString (n : ℕ) (z : Char) (hz : z ∈ (toString n).toList) : isSep z = false := by
  have hd : z.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
      (by simpa using hz)
  cases hs : isSep z with
  | false => rfl
  | true => rcases isSep_cases hs with rfl | rfl <;> exact absurd hd (by decide)

/-- A numbered key name has what the spelling needs: `dormant-q` and digits carry no `{`, `B`, `F`,
`,`, `]`. -/
theorem dq_nameP (n : ℕ) : NameP true (dq n) := by
  rw [show dq n = "dormant-q" ++ toString n from rfl]
  have h70 : NoByte 70 ("dormant-q" ++ toString n) :=
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)
  refine ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
    NoByte.append (by decide) (noByte_toString 66 (by decide) n), fun h => absurd h (by decide),
    fun _ => noStartIn_of_noByte' 70 h0FUP hbFUP (h70.append (by decide)), ?_⟩
  intro z hz
  rw [String.toList_append, List.mem_append] at hz
  rcases hz with hz | hz
  · exact (by decide : ∀ z ∈ "dormant-q".toList, isSep z = false) z hz
  · exact sep_toString n z hz

theorem key_nameP (a : ℕ) (ha : a < keyNames.size) : NameP true keyNames[a] := by
  have hm : keyNames[a] ∈ keyNames.toList := Array.getElem_mem_toList _
  rw [keyNames_toList, List.mem_append, List.mem_append, List.mem_map] at hm
  have hlit : ∀ x ∈ keyFixed ++ ["halt"], NameP true x := fun x hx =>
    lit_nameP x (List.all_eq_true.mp keyLit_ok.1 (bytesN x) (List.mem_map.mpr ⟨x, hx, rfl⟩))
  rcases hm with (hm | ⟨n, -, hn⟩) | hm
  · exact hlit _ (List.mem_append_left _ hm)
  · rw [← hn]
    exact dq_nameP n
  · exact hlit _ (List.mem_append_right _ hm)

theorem names_nameP (km : Bool) (a : ℕ) (ha : a < (names km).size) : NameP km (names km)[a] := by
  cases km
  · exact station_nameP a ha
  · exact key_nameP a ha

/-! ## 5. The spelling of a template label -/

theorem nativeSpell_cases (c : ℕ) (vs : List ℕ) (ar : ℕ) (km : Bool) (t v : String)
    (ht : evenTemplates[c]? = some (ar, km, t)) (hv : nativeSpell? false (c, vs) = some v) :
    (ar = 0 ∧ vs = [] ∧ v = t) ∨
    (ar = 1 ∧ ∃ a, ∃ ha : a < (names km).size, vs = [a] ∧ v = t.replace "{0}" (names km)[a]) ∨
    (ar = 2 ∧ ∃ a b, ∃ ha : a < (names km).size, ∃ hb : b < (names km).size, vs = [a, b] ∧
      v = (t.replace "{0}" (names km)[a]).replace "{1}" (names km)[b]) := by
  have ht' : (if false = true then oddTemplates else evenTemplates)[c]? = some (ar, km, t) := ht
  unfold nativeSpell? at hv
  generalize (if false = true then oddTemplates else evenTemplates) = T at ht' hv
  generalize (if false = true then oddPrivate else evenPrivate) = P at hv
  dsimp only at hv
  rw [ht'] at hv
  dsimp only at hv
  rw [names_eq]
  generalize (if km = true then keyNames else stationNames) = N at hv ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩ <;> rcases ar with _ | _ | _ | ar <;>
    simp at hv
  · exact Or.inl ⟨rfl, rfl, hv.symm⟩
  · obtain ⟨x, hx, hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨ha, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    exact Or.inr (Or.inl ⟨rfl, a, ha, rfl, (Option.some.inj hxv).symm⟩)
  · obtain ⟨x, hx, hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨y, hy, hyv⟩ := Option.bind_eq_some_iff.mp hxv
    obtain ⟨ha, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    obtain ⟨hb, rfl⟩ := Array.getElem?_eq_some_iff.mp hy
    exact Or.inr (Or.inr ⟨rfl, a, b, ha, hb, rfl, (Option.some.inj hyv).symm⟩)

/-- What a label fills a template with. -/
def Fills (E : TEntry) (vs : List ℕ) (x y : String) : Prop :=
  (E.ar = 0 ∧ vs = []) ∨
  (E.ar = 1 ∧ ∃ a, ∃ ha : a < (names E.km).size, vs = [a] ∧ x = (names E.km)[a]) ∨
  (E.ar = 2 ∧ ∃ a b, ∃ ha : a < (names E.km).size, ∃ hb : b < (names E.km).size,
    vs = [a, b] ∧ x = (names E.km)[a] ∧ y = (names E.km)[b])

/-- The tail of the raw spelling after `c43-r1-BF0`. -/
def tailS (E : TEntry) (x y : String) : String :=
  match E.ar with
  | 0 => String.ofList E.P
  | 1 => String.ofList E.P ++ (x ++ String.ofList E.suf)
  | _ => String.ofList E.P ++ (x ++ (String.ofList E.mid ++ (y ++ String.ofList E.suf)))

theorem raw_form (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : evenTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? false (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧ v = "c43-r1-BF0" ++ tailS E x y := by
  obtain ⟨har, -, -, -, hP123, hmid123, hsuf123, -, -, -, -, -, -, -, hsuf, -, -⟩ := hok
  rcases nativeSpell_cases c vs E.ar E.km E.tmpl v ht hv with
    ⟨h0, rfl, rfl⟩ | ⟨h1, a, ha, rfl, rfl⟩ | ⟨h2, a, b, ha, hb, rfl, rfl⟩
  · refine ⟨"", "", Or.inl ⟨h0, rfl⟩, nameP_empty _, nameP_empty _, ?_⟩
    simp only [TEntry.tmpl, tailS, h0]
  · refine ⟨_, "", Or.inr (Or.inl ⟨h1, a, ha, rfl, rfl⟩), names_nameP _ a ha, nameP_empty _, ?_⟩
    have ht1 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++ ("{0}" ++ String.ofList E.suf) := by
      simp only [TEntry.tmpl, h1, String.append_assoc]
    rw [ht1, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (hsuf (by omega)).2 (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123))
      (noStartIn_of_noByte' 123 h0P0 hbP0 hsuf123)]
    simp only [tailS, h1, String.append_assoc]
  · have hx := names_nameP _ a ha
    refine ⟨_, _, Or.inr (Or.inr ⟨h2, a, b, ha, hb, rfl, rfl, rfl⟩), hx, names_nameP _ b hb, ?_⟩
    have ht2 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++
        ("{0}" ++ (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) := by
      simp only [TEntry.tmpl, h2, String.append_assoc]
    have hB : NoStartIn (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf)) "{0}" :=
      noStartIn_append_both (noStartIn_of_noByte' 123 h0P0 hbP0 hmid123)
        (noStartIn_append' 123 h0P0 hbP0 (by decide) hsuf123)
    rw [ht2, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (pos_append_right _ (pos_append_left _ (by decide)))
      (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123)) hB]
    rw [show ("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++
        (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) =
        (("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++ String.ofList E.mid)) ++
          ("{1}" ++ String.ofList E.suf) by simp only [String.append_assoc]]
    rw [replace_one _ "{1}" _ _ (by decide) (pos_append_left _ (pos_append_left _ (by decide)))
      (hsuf (by omega)).2
      (noStartIn_of_noByte' 123 h0P1 hbP1
        ((NoByte.append (by decide) hP123).append (hx.b123.append hmid123)))
      (noStartIn_of_noByte' 123 h0P1 hbP1 hsuf123)]
    simp only [tailS, h2, String.append_assoc]

theorem tail_facts (E : TEntry) (hok : EntryOK E) (x y : String) (hx : NameP E.km x)
    (hy : NameP E.km y) :
    0 < (tailS E x y).utf8ByteSize ∧ NoByte 66 (tailS E x y) ∧ NoOcc (tailS E x y) "FUP0" := by
  obtain ⟨har, -, -, hP0, -, -, -, hP66, hmid66, hsuf66, hmid70, hsuf70, hocc, hstart, -, -,
    hkm⟩ := hok
  rcases h : E.ar with _ | _ | _ | n
  · simp only [tailS, h]
    exact ⟨hP0, hP66, hocc h⟩
  · simp only [tailS, h]
    refine ⟨pos_append_left _ hP0, hP66.append (hx.b66.append hsuf66), ?_⟩
    cases hk : E.km
    · exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
        ((hx.b70 hk).append hsuf70))
    · rw [(hkm hk).2]
      exact noOcc_of_noStartIn (noStartIn_append_both (hstart (by omega)) (hx.fup hk))
  · simp only [tailS, h]
    have hk : E.km = false := by
      cases hk : E.km
      · rfl
      · have := (hkm hk).1; omega
    refine ⟨pos_append_left _ hP0,
      hP66.append (hx.b66.append (hmid66.append (hy.b66.append hsuf66))), ?_⟩
    exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
      ((hx.b70 hk).append (hmid70.append ((hy.b70 hk).append hsuf70))))
  · omega

/-- **The side spelling of a template label.** -/
theorem spell_form (k : Fin 4) (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : evenTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? false (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧
      spell k (false, (c, vs)) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ tailS E x y) := by
  obtain ⟨x, y, hf, hx, hy, rfl⟩ := raw_form c vs v E hok ht hv
  refine ⟨x, y, hf, hx, hy, ?_⟩
  obtain ⟨h0, hB, hF⟩ := tail_facts E hok x y hx hy
  show sideSpell k ((nativeSpell? false (c, vs)).getD _) = _
  rw [hv, Option.getD_some]
  exact side_tail k _ h0 hB hF

/-! ## 6. Telling the tails apart -/

/-- `tailS` as characters. -/
def tailL (E : TEntry) (xs ys : List Char) : List Char :=
  match E.ar with
  | 0 => E.P
  | 1 => E.P ++ (xs ++ E.suf)
  | _ => E.P ++ (xs ++ (E.mid ++ (ys ++ E.suf)))

theorem tailS_toList (E : TEntry) (x y : String) :
    (tailS E x y).toList = tailL E x.toList y.toList := by
  rcases h : E.ar with _ | _ | _ | n <;> simp [tailS, tailL, h, String.toList_append]

theorem sep_inj2 : ∀ (a b c d : List Char) (s t : Char), (∀ z ∈ a, isSep z = false) →
    (∀ z ∈ c, isSep z = false) → isSep s = true → isSep t = true →
    a ++ s :: b = c ++ t :: d → a = c ∧ s = t ∧ b = d
  | [], b, [], d, s, t, _, _, _, _, h => by
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
  | [], b, z :: c, d, s, t, _, hc, hs, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [h.1] at hs
      exact absurd (hc z (List.mem_cons_self ..)) (by simp [hs])
  | z :: a, b, [], d, s, t, ha, _, _, ht, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [← h.1] at ht
      exact absurd (ha z (List.mem_cons_self ..)) (by simp [ht])
  | z :: a, b, w :: c, d, s, t, ha, hc, hs, ht, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := sep_inj2 a b c d s t (fun y hy => ha y (List.mem_cons_of_mem _ hy))
        (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hs ht h.2
      exact ⟨by rw [h.1, h1], h2, h3⟩

theorem sepHead_spec {l : List Char} (h : sepHead l = true) :
    ∃ s st, l = s :: st ∧ isSep s = true := by
  cases l with
  | nil => cases h
  | cons s st => exact ⟨s, st, rfl, h⟩

theorem suffix_contra {a b c d : List Char} (h : a ++ b = c ++ d) (h1 : ¬ b <:+ d)
    (h2 : ¬ d <:+ b) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · exact h2 ⟨a', rfl⟩
  · exact h1 ⟨c', rfl⟩

theorem tailL_pre (E : TEntry) (xs ys : List Char) : ∃ R, tailL E xs ys = E.P ++ R := by
  rcases h : E.ar with _ | _ | _ | n <;> simp only [tailL, h]
  · exact ⟨[], (List.append_nil _).symm⟩
  all_goals exact ⟨_, rfl⟩

theorem tailL_last (E : TEntry) (xs ys : List Char) : ∃ R, tailL E xs ys = R ++ lastLit E := by
  rcases h : E.ar with _ | _ | _ | n <;> simp only [tailL, lastLit, h] <;> simp
  · exact ⟨E.P ++ xs, by simp⟩
  · exact ⟨E.P ++ (xs ++ (E.mid ++ ys)), by simp⟩
  · exact ⟨E.P ++ (xs ++ (E.mid ++ ys)), by simp⟩

theorem incompP_spec {a b : List Char} (h : incompP a b = true) : ¬ a <+: b ∧ ¬ b <+: a := by
  simp only [incompP, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [List.isPrefixOf_iff_prefix.mpr hp] at h; cases h.1
  · rw [List.isPrefixOf_iff_prefix.mpr hp] at h; cases h.2

theorem incompS_spec {a b : List Char} (h : incompS a b = true) : ¬ a <:+ b ∧ ¬ b <:+ a := by
  simp only [incompS, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [List.isSuffixOf_iff_suffix.mpr hp] at h; cases h.1
  · rw [List.isSuffixOf_iff_suffix.mpr hp] at h; cases h.2

/-- **Tails of different entries differ; tails of one entry determine the names.** -/
theorem tail_inj (E E' : TEntry) (hok : EntryOK E) (hok' : EntryOK E')
    (hd : E = E' ∨ distinct E E' = true) (xs ys xs' ys' : List Char)
    (hxs : ∀ z ∈ xs, isSep z = false) (hys : ∀ z ∈ ys, isSep z = false)
    (hxs' : ∀ z ∈ xs', isSep z = false) (hys' : ∀ z ∈ ys', isSep z = false)
    (h : tailL E xs ys = tailL E' xs' ys') :
    E = E' ∧ (1 ≤ E.ar → xs = xs') ∧ (E.ar = 2 → ys = ys') := by
  obtain ⟨har, -, -, -, -, -, -, -, -, -, -, -, -, -, hsuf, hmid, -⟩ := hok
  obtain ⟨har', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmid', -⟩ := hok'
  rcases hd with rfl | hd
  · refine ⟨rfl, fun h1 => ?_, fun h2 => ?_⟩
    · obtain ⟨s, st, hs, hss⟩ := sepHead_spec (hsuf h1).1
      rcases hE : E.ar with _ | _ | _ | n
      · omega
      · simp only [tailL, hE, hs] at h
        exact (sep_inj2 _ _ _ _ s s hxs hxs' hss hss (List.append_cancel_left h)).1
      · obtain ⟨m, mt, hm, hms⟩ := sepHead_spec (hmid hE)
        simp only [tailL, hE, hm] at h
        exact (sep_inj2 _ _ _ _ m m hxs hxs' hms hms (List.append_cancel_left h)).1
      · omega
    · obtain ⟨s, st, hs, hss⟩ := sepHead_spec (hsuf (by omega)).1
      obtain ⟨m, mt, hm, hms⟩ := sepHead_spec (hmid h2)
      simp only [tailL, h2, hm, hs] at h
      have h3 := (sep_inj2 _ _ _ _ m m hxs hxs' hms hms (List.append_cancel_left h)).2.2
      exact (sep_inj2 _ _ _ _ s s hys hys' hss hss (List.append_cancel_left h3)).1
  · exfalso
    simp only [distinct, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with (hd | hd) | ⟨⟨⟨hP, h2⟩, h2'⟩, hd⟩
    · obtain ⟨R, hR⟩ := tailL_pre E xs ys
      obtain ⟨R', hR'⟩ := tailL_pre E' xs' ys'
      rw [hR, hR'] at h
      exact prefix_contra h (incompP_spec hd).1 (incompP_spec hd).2
    · obtain ⟨R, hR⟩ := tailL_last E xs ys
      obtain ⟨R', hR'⟩ := tailL_last E' xs' ys'
      rw [hR, hR'] at h
      exact suffix_contra h (incompS_spec hd).1 (incompS_spec hd).2
    · obtain ⟨m, mt, hm, hms⟩ := sepHead_spec (hmid h2)
      obtain ⟨m', mt', hm', hms'⟩ := sepHead_spec (hmid' h2')
      simp only [tailL, h2, h2', hm, hm', hP] at h
      have h3 := (sep_inj2 _ _ _ _ m m' hxs hxs' hms hms' (List.append_cancel_left h)).2.2
      rw [hm, hm'] at hd
      exact prefix_contra h3 (incompP_spec hd).1 (incompP_spec hd).2

/-! ## 7. Injectivity -/

theorem entry_of (c : ℕ) (e : ℕ × Bool × String) (he : evenTemplates[c]? = some e) :
    ∃ E, injTbl[c]? = some E ∧ evenTemplates[c]? = some (E.ar, E.km, E.tmpl) ∧ EntryOK E := by
  obtain ⟨hl, hs, hall⟩ := tbl_ok
  have hc : c < evenTemplates.size := by
    by_contra hn
    rw [Array.getElem?_eq_none (by omega)] at he
    cases he
  have hc' : c < injTbl.length := by omega
  refine ⟨injTbl[c], List.getElem?_eq_getElem hc', ?_, entries_ok _ (List.getElem_mem hc')⟩
  have := allIdx_get _ 0 injTbl c _ hall (List.getElem?_eq_getElem hc')
  simpa using this

theorem pair_of (c c' : ℕ) (E E' : TEntry) (h : injTbl[c]? = some E)
    (h' : injTbl[c']? = some E') : pairOK c E c' E' = true := by
  have h1 : allIdx (fun c' E' => pairOK c E c' E') 0 injTbl = true := by
    simpa using allIdx_get _ 0 injTbl c E pairs_ok h
  simpa using allIdx_get _ 0 injTbl c' E' h1 h'

/-- **H1 on valid even labels**: two even labels with templates and successful spellings that
spell alike on side `k` have the same canonical class and the same values. -/
theorem spellInjU (k : Fin 4) (l l' : Label)
    (hT : ∃ e, evenTemplates[l.1]? = some e) (hv : ∃ v, nativeSpell? false l = some v)
    (hT' : ∃ e, evenTemplates[l'.1]? = some e) (hv' : ∃ v, nativeSpell? false l' = some v)
    (h : spell k (false, l') = spell k (false, l)) :
    canonU l'.1 = canonU l.1 ∧ l'.2 = l.2 := by
  obtain ⟨c, vs⟩ := l
  obtain ⟨c', vs'⟩ := l'
  obtain ⟨e, he⟩ := hT
  obtain ⟨v, hv⟩ := hv
  obtain ⟨e', he'⟩ := hT'
  obtain ⟨v', hv'⟩ := hv'
  obtain ⟨E, hE, ht, hok⟩ := entry_of c e he
  obtain ⟨E', hE', ht', hok'⟩ := entry_of c' e' he'
  obtain ⟨x, y, hf, hx, hy, hs⟩ := spell_form k c vs v E hok ht hv
  obtain ⟨x', y', hf', hx', hy', hs'⟩ := spell_form k c' vs' v' E' hok' ht' hv'
  rw [hs, hs'] at h
  have htl : tailL E' x'.toList y'.toList = tailL E x.toList y.toList := by
    rw [← tailS_toList, ← tailS_toList]
    have := congrArg String.toList h
    simp only [String.toList_append] at this
    exact List.append_cancel_left (List.append_cancel_left this)
  have hp := pair_of c' c E' E hE' hE
  have hd : E' = E ∨ distinct E' E = true := by
    unfold pairOK at hp
    split at hp
    · exact Or.inl ‹_›
    · exact Or.inr hp
  obtain ⟨rfl, hxx, hyy⟩ := tail_inj E' E hok' hok hd x'.toList y'.toList x.toList y.toList
    hx'.sep hy'.sep hx.sep hy.sep htl
  refine ⟨by simpa [pairOK] using hp, ?_⟩
  dsimp only
  rcases hf' with ⟨h0, rfl⟩ | ⟨h1, a', ha', rfl, rfl⟩ | ⟨h2, a', b', ha', hb', rfl, rfl, rfl⟩ <;>
    rcases hf with ⟨h0', rfl⟩ | ⟨h1', a, ha, rfl, rfl⟩ | ⟨h2', a, b, ha, hb, rfl, rfl, rfl⟩ <;>
    first | omega | skip
  · rfl
  · rw [names_inj _ a' a ha' ha (String.toList_injective (hxx (by omega)))]
  · rw [names_inj _ a' a ha' ha (String.toList_injective (hxx (by omega))),
      names_inj _ b' b hb' hb (String.toList_injective (hyy h2))]

end Tile.Construction.Select.SpellInj

#print axioms Tile.Construction.Select.SpellInj.spellInjU
