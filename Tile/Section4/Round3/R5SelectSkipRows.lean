/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectTakeSites
public import Tile.Section4.Round3.R5NativeSelectClassifierCoverage
public import Tile.Section4.U4.StringReplaceCertificate
public import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
public import Init.Data.String.Lemmas.Splits
import all Batteries.Data.MLList.Basic
import all Std.Http.Test.Helpers
import all Std.Http.Protocol.H1
import all Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import all Aesop.Tree.UnsafeQueue
import all Mathlib.Computability.ContextFreeGrammar
import all Init.System.IO
import all Lean.Elab.DocString.Builtin
import all Init.Data.String.Lemmas.Splits
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Data.Repr
import all Init.Core
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap
import all Tile.Section4.U4.StringReplaceCertificate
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
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Data.Int.DivMod.Basic
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.String.Lemmas.Pattern.String.Basic
import all Init.Data.Vector.Basic
import all Init.Data.Array.DecidableEq
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# SELECT skip rows: non-selected flag sites carry pass tiles

This file lands steps 1-4 of the "minimal landing order" of an earlier analysis
(`an earlier draft-answers/the source analysis-cbbe6293.md`, native common-String SELECT skip bridge).

1. `pass_site_tile_of_not_selected` (the source analysis §2).  Along a declared run of a physical
   SELECT pass, the commit cell of every *non-selected* flag site holds exactly the
   read-`0`, write-`0` choice tile `D.tile (D.choiceKind false false) row` of an actual
   row `row ∈ D.rows`.  The proof recovers the written bit itself from
   `tableScan_get` and `written_site`; no take/skip kind separation is needed.
2. `RowNames` (the source analysis §3.1): both state indices of a row look up, in the generated
   station-name array, to the text of a source `StateName`.
3. `renderedCommit_store_spelling_of_rowNames` (the source analysis §3.2): under the two lookups,
   the source spelling of the commit store label is the grammar label `storeLabel`.
   The proof is symbolic in the two state names: the two placeholder substitutions and
   the two side substitutions are computed by search certificates whose only finite
   checks are on the four fixed store templates; the state-name part is handled by a
   byte-absence argument (`NoByte`) proved for every `StateName` by induction on the
   decimal digits.  No generated table is evaluated.
4. `renderedCommit_sourceWrite_of_rowNames` and `renderedCommit_isPass` (the source analysis §3.3):
   the rendered commit tile of a row with `RowNames` carries `SourceWrite`; for a
   read-`0` write-`0` actual row it lies in the installed physical SELECT stock and is a
   native-decoder pass tile.

Step 5 of the source analysis (`selectData_rowNames`, that every actual SELECT row satisfies
`RowNames`) is a generator ABI fact and is **not** proved here; `RowNames r` is an
explicit premise of steps 3-4.  The transport identifying the world commit tile with
`renderedCommit` (the source analysis step 6) is also out of scope.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables
(`FamilySelectSpelling.stationNames` is never evaluated).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectSkipRows

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.R5SelectSiteIndex
open Tile.Section4.Round3.R5SelectTakeSites

/-! ## Step 1: the commit tile at a non-selected flag site (the source analysis §2) -/


/-! ## Byte absence and literal substitution with symbolic arguments

`String.replace` is computed through the library search model
(`StringReplaceCertificate.replace_of_certificate`).  A pattern cannot match at a
position whose relevant byte is absent from the string, so the absence of one pattern
byte from the symbolic pieces decides every search step. -/

section Strings

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open Tile.Section4.U4.StringReplaceCertificate

/-- No byte of the array `A` equals `b`. -/
def NoByteBA (b : UInt8) (A : ByteArray) : Prop :=
  ∀ i (hi : i < A.size), A[i] ≠ b

instance (b : UInt8) (A : ByteArray) : Decidable (NoByteBA b A) :=
  inferInstanceAs (Decidable (∀ i (hi : i < A.size), A[i] ≠ b))

/-- No UTF-8 byte of the string `x` equals `b`. -/
def NoByte (b : UInt8) (x : String) : Prop := NoByteBA b x.toByteArray

instance (b : UInt8) (x : String) : Decidable (NoByte b x) :=
  inferInstanceAs (Decidable (NoByteBA b x.toByteArray))

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  unfold NoByte
  rw [String.toByteArray_append]
  exact NoByteBA.append hx hy

/-- A byte absent from the ten decimal digits is absent from every decimal numeral.
Induction on the digit list `Nat.toDigits_eq_if`; no bound on the number. -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  unfold NoByte
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by norm_num)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by norm_num)))

private theorem getElem_of_eq {A B : ByteArray} (h : A = B) (i : ℕ) (hi : i < A.size) :
    A[i] = B[i]'(h ▸ hi) := by
  subst h
  rfl

private theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Replacing a pattern one of whose bytes is absent from `x` leaves `x` unchanged. -/
theorem replace_of_noByte (x pat r : String) (hpat : pat ≠ "") (hx0 : 0 < x.utf8ByteSize)
    (k : ℕ) (hk : k < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[k] = b)
    (hx : NoByte b x) : x.replace pat r = x := by
  have hlt : x.toSlice.startPos < x.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx0
  have valid : IsValidSearchFrom pat x.toSlice.startPos
      [.rejected x.toSlice.startPos x.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ _ hmatch
      obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
      have hz := hbytes k hk
      have key : x.toSlice.copy.toByteArray = x.toByteArray := by rw [String.copy_toSlice]
      have hq : q.offset.byteIdx + k < x.toSlice.copy.toByteArray.size := by omega
      exact hx _ _ ((getElem_of_eq key _ hq).symm.trans (hz.symm.trans hb))
    · exact .endPos
  rw [replace_of_certificate x pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- One literal substitution between symbolic pieces: if the first pattern byte is
absent from the nonempty prefix `p` and the nonempty suffix `tail`, the only match is
the displayed one. -/
theorem replace_one_of_noByte (p pat tail r : String) (hpat : pat ≠ "")
    (hp0 : 0 < p.utf8ByteSize) (ht0 : 0 < tail.utf8ByteSize)
    (h0 : 0 < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[0] = b)
    (hp : NoByte b p) (ht : NoByte b tail) :
    (p ++ (pat ++ tail)).replace pat r = p ++ r ++ tail := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change p.utf8ByteSize ≤ (p ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < p.utf8ByteSize
    exact hp0
  have hpost : finish < s.endPos := by
    change (p ++ pat).utf8ByteSize < (p ++ (pat ++ tail)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (p ++ pat).toByteArray ++ tail.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmatch
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key0 _ hq')
    rw [ByteArray.getElem_append_left (by simpa using hqi)] at hz'
    exact hp _ _ (hz'.symm.trans hb)
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq _ hmatch
    have hqi : (p ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key1 _ hq')
    rw [ByteArray.getElem_append_right (by simpa using hqi)] at hz'
    exact ht _ _ (hz'.symm.trans hb)
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (p ++ (pat ++ tail)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq, String.append_assoc]

end Strings

/-! ## Steps 2-4: source spelling of a commit row with named states (the source analysis §3) -/

section Spelling

open Tile.Section4.U4
open Tile.Section4.U4.StringReplaceCertificate
open Tile.Section4.Round3.R5NativeSelectClassifier
open Tile.Section4.Round3.R5CommonSelectSourceDecoder

/-- **Step 2 (the source analysis §3.1).**  Both state indices of the row look up, in the
generated station-name array, to the text of a source CBP state name. -/
def RowNames (r : PassDriverSelect.Row) : Prop :=
  ∃ s t : StateName,
    FamilySelectSpelling.stationNames[r.s]? = some s.text ∧
    FamilySelectSpelling.stationNames[r.t]? = some t.text

/-- Every source state name avoids the bytes of `{`, `B` and `U` (the initial bytes of
the placeholders and of the side token `BF0`, and the second byte of `FUP0`). -/
theorem stateName_noByte (s : StateName) (b : UInt8) (hb : b = 123 ∨ b = 66 ∨ b = 85) :
    NoByte b s.text := by
  rcases hb with rfl | rfl | rfl <;> cases s <;>
    first
    | decide
    | exact NoByte.append (by decide)
        (noByte_toString _ (by intro k hk; interval_cases k <;> decide) _)

/-- The fixed source text before the `{0}` placeholder of a store template. -/
def storeHead (odd : Bool) : String :=
  if odd then ":north[north17[base,store[o,o:k" else ":north[north17[base,store[e,e:k"

/-- The fixed source text between the two placeholders of a store template. -/
def storeMid (odd bp : Bool) : String :=
  if odd then (if bp then ",0,1,o:k" else ",0,0,o:k")
  else (if bp then ",0,1,e:k" else ",0,0,e:k")

/-- The fixed source text after the `{1}` placeholder of a store template. -/
def storeEnd (odd : Bool) : String :=
  if odd then ",sa-sa2]]]" else ",sa-sb]]]"

private def firstBefore (odd : Bool) : String := "c43-r1-BF0" ++ storeHead odd

private def firstAfter (odd bp : Bool) : String :=
  if odd then
    if bp then ",0,1,o:k{1},sa-sa2]]]" else ",0,0,o:k{1},sa-sa2]]]"
  else
    if bp then ",0,1,e:k{1},sa-sb]]]" else ",0,0,e:k{1},sa-sb]]]"

/-- The first placeholder occurs once in each fixed store template; the replacement
string is arbitrary.  The certificate checks only the four fixed templates. -/
private theorem store_first (odd bp : Bool) (a : String) :
    (storeTemplate odd bp).replace "{0}" a =
      "c43-r1-BF0" ++ storeHead odd ++ a ++ (storeMid odd bp ++ ("{1}" ++ storeEnd odd)) := by
  let s := storeTemplate odd bp
  let p : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases odd <;> cases bp <;> decide)
  let q : s.toSlice.Pos := s.toSlice.pos ⟨44⟩ (by cases odd <;> cases bp <;> decide)
  have cert : OneMatchCert s "{0}" (firstBefore odd) (firstAfter odd bp) :=
    ⟨p, q, by cases odd <;> cases bp <;> decide,
      by cases odd <;> cases bp <;> decide,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel⟩
  rw [replace_of_oneMatch s "{0}" a (firstBefore odd) (firstAfter odd bp) (by decide) cert]
  have hA : firstAfter odd bp = storeMid odd bp ++ ("{1}" ++ storeEnd odd) := by
    cases odd <;> cases bp <;> decide +kernel
  rw [hA, firstBefore]

/-- The second placeholder, after a state name has been substituted for the first. -/
private theorem store_second (odd bp : Bool) (s t : StateName) :
    ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ (storeMid odd bp ++ ("{1}" ++ storeEnd odd))).replace
        "{1}" t.text =
      "c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd := by
  have h0 : 0 < ("c43-r1-BF0" : String).utf8ByteSize := by decide
  have h := replace_one_of_noByte ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp)
    "{1}" (storeEnd odd) t.text (by decide)
    (by simp only [String.utf8ByteSize_append]; omega)
    (by cases odd <;> decide) (by decide) 123 (by decide)
    (NoByte.append (NoByte.append (NoByte.append (by decide) (by cases odd <;> decide +kernel))
      (stateName_noByte s 123 (Or.inl rfl))) (by cases odd <;> cases bp <;> decide +kernel))
    (by cases odd <;> decide +kernel)
  simp only [String.append_assoc] at h ⊢
  exact h

/-- The two side substitutions of `FamilySelectSpelling.sideSpell` on a filled store
label: one `BF0` occurrence, no `FUP0` occurrence (no `U` byte). -/
private theorem store_side (d : Fin 4) (odd bp : Bool) (s t : StateName) :
    FamilySelectSpelling.sideSpell d
        ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) := by
  unfold FamilySelectSpelling.sideSpell
  have hsplit : "c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++
      storeEnd odd = "c43-r1-" ++ ("BF0" ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" from by decide]
    simp only [String.append_assoc]
  have hB (x : String) (hx : x = storeHead odd ∨ x = storeMid odd bp ∨ x = storeEnd odd)
      (b : UInt8) (hb : b = 66 ∨ b = 85) : NoByte b x := by
    rcases hx with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
      cases odd <;> cases bp <;> decide +kernel
  have hrest (b : UInt8) (hb : b = 66 ∨ b = 85) :
      NoByte b (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) := by
    have hs := stateName_noByte s b (by rcases hb with h | h <;> simp [h])
    have ht := stateName_noByte t b (by rcases hb with h | h <;> simp [h])
    exact NoByte.append (NoByte.append (NoByte.append (NoByte.append
      (hB _ (Or.inl rfl) b hb) hs) (hB _ (Or.inr (Or.inl rfl)) b hb)) ht)
      (hB _ (Or.inr (Or.inr rfl)) b hb)
  have hne : 0 < (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd).utf8ByteSize := by
    have : 0 < (storeEnd odd).utf8ByteSize := by cases odd <;> decide
    simp only [String.utf8ByteSize_append]
    omega
  rw [hsplit, replace_one_of_noByte "c43-r1-" "BF0" _ _ (by decide) (by decide) hne
    (by decide) 66 (by decide) (by decide) (hrest 66 (Or.inl rfl))]
  have hc0 : 0 < ("c43-r1-" : String).utf8ByteSize := by decide
  apply replace_of_noByte _ "FUP0" _ (by decide)
    (by simp only [String.utf8ByteSize_append]; omega) 1 (by decide) 85 (by decide)
  refine NoByte.append (NoByte.append (by decide) (NoByte.append (by decide) ?_))
    (hrest 85 (Or.inr rfl))
  exact noByte_toString _ (by intro k hk; interval_cases k <;> decide) _

/-- The side-substituted filled template is the grammar store label. -/
private theorem store_final (d : Fin 4) (odd bp : Bool) (s t : StateName) :
    "c43-r1-" ++ ("BF" ++ toString d.val) ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) =
      storeLabel d (if odd then .o else .e) bp s t := by
  unfold storeLabel
  rw [wrap_eq]
  apply String.toList_injective
  cases odd <;> cases bp <;>
    simp [storeHead, storeMid, storeEnd, SourceSpell.lab, stateSpell, bitText,
      SourceSpell.Parity.text, String.intercalate_cons_cons, String.intercalate_singleton,
      String.toList_append, List.append_assoc]

/-- **Step 3 (the source analysis §3.2).**  If both state indices of a row look up to source
state names, the source spelling of its commit store label (any side, parity and
written bit) is the grammar label `storeLabel`.  The two lookups are the only facts
used about the generated station-name array. -/
theorem renderedCommit_store_spelling_of_rowNames (d : Fin 4) (odd bp : Bool)
    (r : PassDriverSelect.Row) {s t : StateName}
    (hs : FamilySelectSpelling.stationNames[r.s]? = some s.text)
    (ht : FamilySelectSpelling.stationNames[r.t]? = some t.text) :
    FamilySelectSpelling.spell d (odd, (storeClass odd bp, [r.s, r.t])) =
      storeLabel d (if odd then .o else .e) bp s t := by
  have hn : FamilySelectSpelling.nativeSpell? odd (storeClass odd bp, [r.s, r.t]) =
      some (((storeTemplate odd bp).replace "{0}" s.text).replace "{1}" t.text) :=
    (nativeSpell_store odd bp r.s r.t _).mpr ⟨_, hs, _, ht, rfl⟩
  unfold FamilySelectSpelling.spell
  rw [hn, Option.getD_some, store_first, store_second, store_side, store_final]

/-- **Step 4a (the source analysis §3.3).**  The rendered commit tile of a row with named states
carries the source write label of its written bit on its upward face. -/
theorem renderedCommit_sourceWrite_of_rowNames (d : Fin 4) (odd bp : Bool)
    (r : PassDriverSelect.Row) (hname : RowNames r) :
    SourceWrite d bp (renderedCommit d odd bp r) := by
  obtain ⟨s, t, hs, ht⟩ := hname
  refine ⟨if odd then .o else .e, s, t, ?_⟩
  rw [renderedCommit_up, renderedCommit_store_spelling_of_rowNames d odd bp r hs ht]

/-- **Step 4b (the source analysis §3.3).**  A read-`0`, write-`0` actual SELECT row with named
states renders to a tile of the installed physical SELECT stock that the native
decoder classifies as a pass, at every station index `k`. -/
theorem renderedCommit_isPass (d : Fin 4) (odd : Bool) (k : ℕ) (r : PassDriverSelect.Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = false)
    (hname : RowNames r) :
    renderedCommit d odd false r ∈ (FamilySelect.physicalFamily d).stock ∧
      R5CommonSelectSourceDecoder.IsPass d k (renderedCommit d odd false r) :=
  ⟨renderedCommit_mem_physical d odd false r hr hread hwrite,
    renderedCommit_sourceWrite_of_rowNames d odd false r hname⟩

/-- A read-zero, write-one actual SELECT row with named source states
renders to an installed physical tile classified by the native decoder
as a take, uniformly in the geometric station index. -/
theorem renderedCommit_isTake (d : Fin 4) (odd : Bool) (k : ℕ)
    (r : PassDriverSelect.Row)
    (hr : r ∈ (selectData d odd).rows)
    (hread : r.b = false) (hwrite : r.bp = true)
    (hname : RowNames r) :
    renderedCommit d odd true r ∈
        (FamilySelect.physicalFamily d).stock ∧
      R5CommonSelectSourceDecoder.IsTake d k
        (renderedCommit d odd true r) :=
  ⟨renderedCommit_mem_physical d odd true r hr hread hwrite,
    renderedCommit_sourceWrite_of_rowNames d odd true r hname⟩

end Spelling

end Tile.Section4.Round3.R5SelectSkipRows

#print axioms Tile.Section4.Round3.R5SelectSkipRows.replace_of_noByte
#print axioms Tile.Section4.Round3.R5SelectSkipRows.replace_one_of_noByte
#print axioms Tile.Section4.Round3.R5SelectSkipRows.stateName_noByte
#print axioms Tile.Section4.Round3.R5SelectSkipRows.renderedCommit_store_spelling_of_rowNames
#print axioms Tile.Section4.Round3.R5SelectSkipRows.renderedCommit_sourceWrite_of_rowNames
#print axioms Tile.Section4.Round3.R5SelectSkipRows.renderedCommit_isPass
#print axioms Tile.Section4.Round3.R5SelectSkipRows.renderedCommit_isTake
