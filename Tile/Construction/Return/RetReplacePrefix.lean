/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.StringReplaceCertificate
public import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
public import Init.Data.String.Lemmas.Splits
import all Init.Data.String.Lemmas.Splits
import all Aesop.Tree.UnsafeQueue
import all Mathlib.Computability.ContextFreeGrammar
import all Init.System.IO
import all Lean.Elab.DocString.Builtin
import all Batteries.Data.MLList.Basic
import all Std.Http.Test.Helpers
import all Std.Http.Protocol.H1
import all Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import all Tile.Construction.Labels.StringReplaceCertificate
import all Init.Prelude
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


set_option autoImplicit false

namespace Tile.Construction.Return.RetReplacePrefix

/-- No occurrence of `pat` can start at a byte of `p`: a byte mismatch
witness lies wholly inside `p`. -/
def NoStartIn (p pat : String) : Prop :=
  ∀ q, q < p.toByteArray.size → ∃ k, k < pat.toByteArray.size ∧
    q + k < p.toByteArray.size ∧ p.toByteArray[q + k]? ≠ pat.toByteArray[k]?

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open Tile.Construction.Labels.StringReplaceCertificate

/-! Search semantics: preserve a fixed stem after the leading match. -/

private theorem concat_slices (s : Slice) (a b c : s.Pos)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

-- This is the kept-prefix part of the pinned Hard.lean certificate argument,
-- stated locally because its helper there is private.
private theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy =
          (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, concat_slices]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, concat_slices]

private theorem hit_then_keep (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos mid bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs)
    (hm : IsLongestMatchAt pat pos mid) (hb : mid ≤ bound)
    (hn : ∀ q, mid ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = r ++ ((s.slice mid bound hb).copy ++ tail) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos =>
    exact False.elim ((Std.not_lt_of_ge mid.le_endPos) hm.lt)
  | @matched xs a b hab hv =>
    have he : b = mid := hab.eq hm
    subst b
    obtain ⟨tail, ht⟩ := keep_from pat r hp s mid bound xs hv hb hn
    refine ⟨tail, ?_⟩
    change r ++ output r xs = r ++ ((s.slice mid bound hb).copy ++ tail)
    rw [ht]
  | @mismatched xs a b hab hnom hv =>
    exact False.elim (hnom pos (Std.le_refl _) hab hm.matchesAt)

/-- Replace the leading needle, then retain a protected stem. The tail is
arbitrary and may itself contain any number of later replacement needles. -/
theorem replace_hit_keep (pat p tail r : String)
    (hp : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ rest, (pat ++ (p ++ tail)).replace pat r = r ++ (p ++ rest) := by
  let s := (pat ++ (p ++ tail)).toSlice
  have he : s.copy = pat ++ (p ++ tail) := String.copy_toSlice
  let mid := Slice.Pos.ofEqAppend he
  have he' : s.copy = (pat ++ p) ++ tail :=
    he.trans (String.append_assoc ..).symm
  let bound := Slice.Pos.ofEqAppend he'
  have hmb : mid ≤ bound := by
    change pat.utf8ByteSize ≤ (pat ++ p).utf8ByteSize
    simp
  have hfirst : (s.slice s.startPos mid (Slice.Pos.startPos_le _)).copy = pat := by
    rw [Slice.slice_startPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]
  have hm : IsLongestMatchAt pat s.startPos mid := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    simpa only [Slice.toByteArray_copy_slice] using
      congrArg String.toByteArray hfirst
  have hsegment : (s.slice mid bound hmb).copy = p := by
    have hh := concat_slices s s.startPos mid bound (Slice.Pos.startPos_le _) hmb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq] at hh
    exact (String.append_right_inj pat).mp hh
  have hno : ∀ q : s.Pos, mid ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q hlo hhi hmq
    have hlo' : pat.toByteArray.size ≤ q.offset.byteIdx := hlo
    have hhi' : q.offset.byteIdx < pat.toByteArray.size + p.toByteArray.size := by
      change q.offset.byteIdx < (pat ++ p).utf8ByteSize at hhi
      simpa using hhi
    have hrel : q.offset.byteIdx - pat.toByteArray.size < p.toByteArray.size := by
      omega
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hrel
    obtain ⟨hmatch_bound, hbytes⟩ :=
      (ForwardStringSearcher.matchesAt_iff_getElem hp).mp hmq
    have hz := hbytes k hk
    have key : s.copy.toByteArray =
        pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray) := by
      rw [he, String.toByteArray_append, String.toByteArray_append]
    have hind : q.offset.byteIdx + k - pat.toByteArray.size =
        (q.offset.byteIdx - pat.toByteArray.size) + k := by omega
    have hwhole_idx : q.offset.byteIdx + k < s.copy.toByteArray.size := by
      omega
    have hwhole : q.offset.byteIdx + k <
        (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray)).size := by
      rw [← key]
      exact hwhole_idx
    have hinner_bound : q.offset.byteIdx + k - pat.toByteArray.size <
        (p.toByteArray ++ tail.toByteArray).size := by
      simp only [ByteArray.size_append]
      omega
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk,
      getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    have hleft : q.offset.byteIdx + k - pat.toByteArray.size < p.toByteArray.size := by
      rw [hind]
      exact hqk
    have houter :
        getElem (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray))
            (q.offset.byteIdx + k) hwhole =
          getElem (p.toByteArray ++ tail.toByteArray)
            (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound := by
      exact ByteArray.getElem_append_right (by omega)
    have hinner :
        getElem (p.toByteArray ++ tail.toByteArray)
            (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound =
          getElem p.toByteArray (q.offset.byteIdx + k - pat.toByteArray.size) hleft :=
      ByteArray.getElem_append_left hleft
    have hidx : q.offset.byteIdx - pat.toByteArray.size + k =
        q.offset.byteIdx + k - pat.toByteArray.size := by omega
    have hfin :
        (⟨q.offset.byteIdx - pat.toByteArray.size + k, hqk⟩ :
          Fin p.toByteArray.size) =
        ⟨q.offset.byteIdx + k - pat.toByteArray.size, hleft⟩ :=
      Fin.ext hidx
    have hsame :
        p.toByteArray[q.offset.byteIdx - pat.toByteArray.size + k]'hqk =
          p.toByteArray[q.offset.byteIdx + k - pat.toByteArray.size]'hleft :=
      congrArg (fun i : Fin p.toByteArray.size => p.toByteArray[i.val]'i.isLt) hfin
    calc
      getElem p.toByteArray (q.offset.byteIdx - pat.toByteArray.size + k) hqk =
          getElem p.toByteArray (q.offset.byteIdx + k - pat.toByteArray.size) hleft :=
        hsame
      _ = getElem (p.toByteArray ++ tail.toByteArray)
          (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound := hinner.symm
      _ = getElem (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray))
          (q.offset.byteIdx + k) hwhole := houter.symm
  have hv :=
    (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ :=
    hit_then_keep pat r hp s s.startPos mid bound _ hv hm hmb hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hp _ hv, hr, hsegment]

#print axioms replace_hit_keep

end Tile.Construction.Return.RetReplacePrefix
