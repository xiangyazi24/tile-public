/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.OriginE
import all Tile.Construction.Family.OriginEProbeData
import all Init.SimpLemmas
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.Option.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Decode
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
import all Tile.Construction.Family.OriginELabelCert

@[expose] public section


/-!
# The ORIGIN codebook as character lists; the four ORIGIN frames do not collide

`Tile.Construction.Family.OriginE.frameLabel j` leaves a label unchanged at frame `0` and appends
`@F<j>` at frames `1 … 3`.  Two framed ORIGIN labels of different frames could only coincide if a
native label ended in `@F1`, `@F2` or `@F3`.

The kernel reads a `String` through its UTF-8 bytes, so every per-label String operation costs
an encode and a decode (about 80 ms per label here).  It compares a string literal with
`String.ofList l` structurally, however.  So:

* `charsTree`, `codebook_chars`: the codebook tree with each label replaced by its character
  list, and the kernel-only identity `nativeLabelsTree = tmap String.ofList charsTree`; both
  are defined in `Tile.Construction.Family.OriginELabelCert`, which uses them for the order check.
* `charsCheck_true`: every character list ends in `]` (checked on 16 subtrees);
* `labelAt_chars`: label `i` is `String.ofList` of its list;
* `frame_sep`: equal framed tagged labels of `]`-terminated labels have equal frames and labels.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Origin.LabelChars

open Lean Elab Command Meta
open Tile.Checker.IndexTree
open Tile.Construction.Family.OriginELabelBase (labelAt)
open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

-- The character-list codebook and its tree map live upstream, with the order check.
export Tile.Construction.Family.OriginELabelCert (charsTree codebook_chars tmap size_tmap get?_tmap)
open Tile.Construction.Family.OriginELabelCert (child sub sub_snoc)

/-! ## Tree tests -/

variable {α : Type}

/-- Every entry satisfies a Boolean test. -/
def tall (p : α → Bool) : T α → Bool
  | .leaf => true
  | .node _ l v r => tall p l && p v && tall p r

theorem tall_get? (p : α → Bool) : ∀ (t : T α), tall p t = true → ∀ i v, t.get? i = some v →
    p v = true
  | .leaf, _, _, _, h => by cases h
  | .node n l v r, h, i, w, hw => by
      simp only [tall, Bool.and_eq_true] at h
      simp only [T.get?] at hw
      split_ifs at hw
      · exact tall_get? p l h.1.1 i w hw
      · cases hw; exact h.1.2
      · exact tall_get? p r h.2 _ w hw

theorem get?_isSome {t : T α} (hwf : t.wfB = true) {i : Nat} (hi : i < t.size) :
    ∃ v, t.get? i = some v := by
  rw [T.get?_eq _ hwf]
  rw [T.size_eq_length _ hwf] at hi
  exact ⟨_, List.getElem?_eq_getElem hi⟩

/-! ## The codebook as character lists -/

/-- The last character is `]`. -/
def lastOk (l : List Char) : Bool := l.getLast? == some ']'

/-- The test `tall` applies at the root of a tree. -/
def rootOk (p : List Char → Bool) : T (List Char) → Bool
  | .leaf => true
  | .node _ _ v _ => p v

theorem tall_split (p : List Char → Bool) (t : T (List Char)) :
    tall p t = (tall p (child false t) && rootOk p t && tall p (child true t)) := by
  cases t with
  | leaf => rfl
  | node n l v r => simp only [tall, child, rootOk, Bool.false_eq_true, if_false, if_true]

/-! `tall lastOk charsTree` in one declaration peaks at about 9 GB, so it is checked on 16
subtrees and assembled, as the order check in `Tile.Construction.Family.OriginELabelCert`. -/
theorem last_r0000 : tall lastOk (sub [false, false, false, false] charsTree) = true := by
    decide +kernel
theorem last_r0001 : tall lastOk (sub [false, false, false, true] charsTree) = true := by
    decide +kernel
theorem last_r0010 : tall lastOk (sub [false, false, true, false] charsTree) = true := by
    decide +kernel
theorem last_r0011 : tall lastOk (sub [false, false, true, true] charsTree) = true := by
    decide +kernel
theorem last_r0100 : tall lastOk (sub [false, true, false, false] charsTree) = true := by
    decide +kernel
theorem last_r0101 : tall lastOk (sub [false, true, false, true] charsTree) = true := by
    decide +kernel
theorem last_r0110 : tall lastOk (sub [false, true, true, false] charsTree) = true := by
    decide +kernel
theorem last_r0111 : tall lastOk (sub [false, true, true, true] charsTree) = true := by
    decide +kernel
theorem last_r1000 : tall lastOk (sub [true, false, false, false] charsTree) = true := by
    decide +kernel
theorem last_r1001 : tall lastOk (sub [true, false, false, true] charsTree) = true := by
    decide +kernel
theorem last_r1010 : tall lastOk (sub [true, false, true, false] charsTree) = true := by
    decide +kernel
theorem last_r1011 : tall lastOk (sub [true, false, true, true] charsTree) = true := by
    decide +kernel
theorem last_r1100 : tall lastOk (sub [true, true, false, false] charsTree) = true := by
    decide +kernel
theorem last_r1101 : tall lastOk (sub [true, true, false, true] charsTree) = true := by
    decide +kernel
theorem last_r1110 : tall lastOk (sub [true, true, true, false] charsTree) = true := by
    decide +kernel
theorem last_r1111 : tall lastOk (sub [true, true, true, true] charsTree) = true := by
    decide +kernel
theorem lastRoot_r000 : rootOk lastOk (sub [false, false, false] charsTree) = true := by
    decide +kernel
theorem last_r000 : tall lastOk (sub [false, false, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0000, last_r0001, lastRoot_r000,
      Bool.and_self]
theorem lastRoot_r001 : rootOk lastOk (sub [false, false, true] charsTree) = true := by
    decide +kernel
theorem last_r001 : tall lastOk (sub [false, false, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0010, last_r0011, lastRoot_r001,
      Bool.and_self]
theorem lastRoot_r010 : rootOk lastOk (sub [false, true, false] charsTree) = true := by
    decide +kernel
theorem last_r010 : tall lastOk (sub [false, true, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0100, last_r0101, lastRoot_r010,
      Bool.and_self]
theorem lastRoot_r011 : rootOk lastOk (sub [false, true, true] charsTree) = true := by
    decide +kernel
theorem last_r011 : tall lastOk (sub [false, true, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0110, last_r0111, lastRoot_r011,
      Bool.and_self]
theorem lastRoot_r100 : rootOk lastOk (sub [true, false, false] charsTree) = true := by
    decide +kernel
theorem last_r100 : tall lastOk (sub [true, false, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1000, last_r1001, lastRoot_r100,
      Bool.and_self]
theorem lastRoot_r101 : rootOk lastOk (sub [true, false, true] charsTree) = true := by
    decide +kernel
theorem last_r101 : tall lastOk (sub [true, false, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1010, last_r1011, lastRoot_r101,
      Bool.and_self]
theorem lastRoot_r110 : rootOk lastOk (sub [true, true, false] charsTree) = true := by
    decide +kernel
theorem last_r110 : tall lastOk (sub [true, true, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1100, last_r1101, lastRoot_r110,
      Bool.and_self]
theorem lastRoot_r111 : rootOk lastOk (sub [true, true, true] charsTree) = true := by decide +kernel
theorem last_r111 : tall lastOk (sub [true, true, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r1110, last_r1111, lastRoot_r111,
      Bool.and_self]
theorem lastRoot_r00 : rootOk lastOk (sub [false, false] charsTree) = true := by decide +kernel
theorem last_r00 : tall lastOk (sub [false, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r000, last_r001, lastRoot_r00, Bool.and_self]
theorem lastRoot_r01 : rootOk lastOk (sub [false, true] charsTree) = true := by decide +kernel
theorem last_r01 : tall lastOk (sub [false, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r010, last_r011, lastRoot_r01, Bool.and_self]
theorem lastRoot_r10 : rootOk lastOk (sub [true, false] charsTree) = true := by decide +kernel
theorem last_r10 : tall lastOk (sub [true, false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r100, last_r101, lastRoot_r10, Bool.and_self]
theorem lastRoot_r11 : rootOk lastOk (sub [true, true] charsTree) = true := by decide +kernel
theorem last_r11 : tall lastOk (sub [true, true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r110, last_r111, lastRoot_r11, Bool.and_self]
theorem lastRoot_r0 : rootOk lastOk (sub [false] charsTree) = true := by decide +kernel
theorem last_r0 : tall lastOk (sub [false] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r00, last_r01, lastRoot_r0, Bool.and_self]
theorem lastRoot_r1 : rootOk lastOk (sub [true] charsTree) = true := by decide +kernel
theorem last_r1 : tall lastOk (sub [true] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r10, last_r11, lastRoot_r1, Bool.and_self]
theorem lastRoot_r : rootOk lastOk (sub [] charsTree) = true := by decide +kernel
theorem last_r : tall lastOk (sub [] charsTree) = true := by
  rw [tall_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, last_r0, last_r1, lastRoot_r, Bool.and_self]

/-- The tree checks: exact sizes, and every character list ends in `]`. -/
noncomputable def charsCheck : Bool :=
  charsTree.wfB && decide (charsTree.size = 17931) && tall lastOk charsTree

/-- The tree checks, assembled from the checks above. -/
theorem charsCheck_true : charsCheck = true := by
  have hl : tall lastOk charsTree = true := last_r
  simp [charsCheck, Tile.Construction.Family.OriginELabelCert.wf_true,
      Tile.Construction.Family.OriginELabelCert.size_true, hl]

/-- **Label `i` is `String.ofList` of its character list.** -/
theorem labelAt_chars (i : Nat) (hi : i < 17931) :
    ∃ l, charsTree.get? i = some l ∧ labelAt i = String.ofList l ∧ l.getLast? = some ']' := by
  have h := charsCheck_true
  simp only [charsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hwf, hsz⟩, hall⟩ := h
  obtain ⟨l, hl⟩ := get?_isSome hwf (by rw [hsz]; exact hi)
  refine ⟨l, hl, ?_, ?_⟩
  · unfold labelAt
    rw [codebook_chars, get?_tmap, hl]
    rfl
  · simpa [lastOk] using tall_get? _ charsTree hall i l hl

/-- The last character is `]`. -/
def LastC (s : String) : Prop := s.toList.getLast? = some ']'

/-- **Every codebook label ends in `]`.** -/
theorem codebook_lastC (i : Nat) (hi : i < 17931) : LastC (labelAt i) := by
  obtain ⟨l, -, he, hl⟩ := labelAt_chars i hi
  unfold LastC
  rw [he, String.toList_ofList]
  exact hl

/-! ## Frame separation -/

theorem suffix_last_eq (d : Fin 4) (hd : d.val ≠ 0) (y : String) :
    (y ++ "@F" ++ toString d.val).toList.getLast? = (toString d.val).toList.getLast? := by
  have hne : ∀ d : Fin 4, d.val ≠ 0 → (toString d.val).toList.getLast? ≠ none := by decide
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hne d hd)
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem suffix_last (d : Fin 4) (hd : d.val ≠ 0) (y : String) :
    (y ++ "@F" ++ toString d.val).toList.getLast? ≠ some ']' := by
  rw [suffix_last_eq d hd y]
  revert hd
  revert d
  decide

/-- A `]`-terminated label is not anything followed by a frame suffix. -/
theorem ne_suffix {x : String} (hx : LastC x) (y : String) (d : Fin 4) (hd : d.val ≠ 0) :
    x ≠ y ++ "@F" ++ toString d.val := by
  rintro rfl
  exact suffix_last d hd y hx

/-- **Frame separation.** -/
theorem frame_sep {x y : String} (hx : LastC x) (hy : LastC y) {j k : Fin 4}
    (h : Tile.Construction.Family.OriginE.frameLabel j (Tile.Construction.Family.OriginE.tag x) =
      Tile.Construction.Family.OriginE.frameLabel k (Tile.Construction.Family.OriginE.tag y)) : j =
          k ∧ x = y := by
  unfold Tile.Construction.Family.OriginE.frameLabel Tile.Construction.Family.OriginE.tag at h
  by_cases hj : j.val = 0 <;> by_cases hk : k.val = 0 <;> simp only [hj, hk, ↓reduceIte] at h
  · exact ⟨Fin.ext (hj.trans hk.symm), (String.append_right_inj _).mp h⟩
  · rw [String.append_assoc, String.append_assoc, String.append_right_inj,
      ← String.append_assoc] at h
    exact absurd h (ne_suffix hx y k hk)
  · rw [String.append_assoc, String.append_assoc, String.append_right_inj,
      ← String.append_assoc] at h
    exact absurd h.symm (ne_suffix hy x j hj)
  · have hb := congrArg (fun s : String => s.toList.getLast?) h
    simp only [suffix_last_eq j hj, suffix_last_eq k hk] at hb
    have key : ∀ j k : Fin 4, j.val ≠ 0 → k.val ≠ 0 →
        (toString j.val).toList.getLast? = (toString k.val).toList.getLast? → j = k := by
      decide
    have hjk : j = k := key j k hj hk hb
    subst hjk
    refine ⟨rfl, ?_⟩
    have h1 := (String.append_left_inj _).mp h
    have h2 := (String.append_left_inj _).mp h1
    exact (String.append_right_inj _).mp h2

end Tile.Construction.Origin.LabelChars

#print axioms Tile.Construction.Family.OriginELabelCert.codebook_chars
#print axioms Tile.Construction.Origin.LabelChars.charsCheck_true
#print axioms Tile.Construction.Origin.LabelChars.labelAt_chars
#print axioms Tile.Construction.Origin.LabelChars.codebook_lastC
#print axioms Tile.Construction.Origin.LabelChars.frame_sep
