/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5Q6Lo3ForeignBoundary
public import Tile.Section4.U4.StringReplaceCertificate
public import Tile.Section4.U4.R5P5StringReplacePrefix
public import Tile.Section4.U4.ReturnLabelShape
public import Tile.Section4.U4.R5Q6Lo3ForeignFrames
import all Tile.Section4.U4.StringReplaceCertificate
import all Tile.Section4.Round3.PassDriverReturnGenerated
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
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.String.Lemmas.Splits
import all Init.Data.Order.Factories
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.WF
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Init.Data.Order.PackageFactories
import all Init.Data.String.Lemmas.Pattern.String.Basic
import all Init.Data.Vector.Basic
import all Init.Omega.Constraint
import all Init.Data.Option.Basic
import all Init.Data.String.Lemmas.Pattern.Basic
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Init.Data.Int.Basic
import all Init.Data.UInt.BasicAux
import all Init.Data.Iterators.Consumers.Monadic.Collect
import all Init.Omega.Coeffs
import all Init.Data.Fin.Basic
import all Init.Util
import all Init.GetElem
import all Init.Data.Iterators.Consumers.Collect

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Tile.Section4.U4.R5Q6Lo3ForeignResidual
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3 Q6StructuralState Q6StructuralReader Q6StructuralSpelling
open R5Inventory R5Q6Lo3ForeignFrames R5Q6Lo3ForeignBoundary

/-! RET side maps are justified by byte-level source-label substitution
certificates. The substitution certificate is independent of physical stock. -/

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open StringReplaceCertificate

/-- The repair spelling after erasing the source driver prefix. -/
def retStrippedText (l : Fin 290) : String :=
  if l.val = 0 then "c43-r1-win-climb[in]"
  else "c43-r1-" ++ String.ofList ((ReturnStructural.sourceName l).toList.drop 11)

section
-- Default resource options for these declarations (scripts/boundary-check.py policy).

/-- `stripDriver` on a return label, read off the source grammar
(`ReturnLabelShape.stripDriver_eq`): no label is spelled. -/
private theorem ret_strip_text (l : Fin 290) :
    ReturnStructural.stripDriver (ReturnStructural.sourceName l) = retStrippedText l := by
  unfold ReturnStructural.sourceName retStrippedText
  exact ReturnLabelShape.stripDriver_eq l

private def retPrefix (l : Fin 290) : String := String.ofList ((retStrippedText l).toList.take 8)
private def retTail (l : Fin 290) : String := String.ofList ((retStrippedText l).toList.drop 8)

/-- Eight source prefix bytes suffice to separate every RET side label. The prefix is
`c43-r1-` and the first letter of the source stem (`ReturnLabelShape.stripDriver_take8`), so
the remaining checks are on four 8-character literals. -/
private theorem ret_prefix_cert (l : Fin 290) :
    retStrippedText l = retPrefix l ++ retTail l ∧
    (retPrefix l).toList.length = 8 ∧
    (retPrefix l).toList[7]? ≠ some 'n' ∧
    ∀ i : Fin (retPrefix l).toByteArray.size,
      (retPrefix l).toByteArray[i.val] ≠ ("#side0").toByteArray[0] := by
  refine ⟨?_, ?_⟩
  · unfold retPrefix retTail
    apply String.toList_injective
    rw [String.toList_append, String.toList_ofList, String.toList_ofList, List.take_append_drop]
  · have hmem : (ReturnStructural.stripDriver (ReturnStructural.sourceName l)).toList.take 8 ∈ _ :=
      ReturnLabelShape.stripDriver_take8 l
    rw [ret_strip_text] at hmem
    have key : ∀ t ∈ [String.toList "c43-r1-w", String.toList "c43-r1-r",
        String.toList "c43-r1-s", String.toList "c43-r1-R"],
        (String.ofList t).toList.length = 8 ∧ (String.ofList t).toList[7]? ≠ some 'n' ∧
        ∀ i : Fin (String.ofList t).toByteArray.size,
          (String.ofList t).toByteArray[i.val] ≠ ("#side0").toByteArray[0] := by
      decide +kernel
    exact key _ hmem

end

/-- Adjacent source slices concatenate exactly. -/
private theorem slice_concat (s : String.Slice) (a b c : s.Pos)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (String.Slice.Pos.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, String.Slice.toByteArray_copy_slice]
  symm
  apply ByteArray.extract_eq_extract_append_extract
  · exact hab
  · exact hbc

/-- Replacing a matched literal by itself reconstructs every search interval. -/
private theorem output_same (pat : String) (hp : pat ≠ "")
    (source : String.Slice) (pos : source.Pos) (steps : List (SearchStep source))
    (hv : IsValidSearchFrom pat pos steps) :
    output pat steps = (source.slice pos source.endPos pos.le_endPos).copy := by
  induction hv with
  | endPos => simp [output]
  | @matched steps a b hm hv ih =>
    have hpat : pat = (source.slice a b hm.le).copy := by
      apply String.toByteArray_inj.mp
      rw [String.Slice.toByteArray_copy_slice]
      exact ((ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hm).symm
    simp only [output, List.map_cons, List.foldr_cons, chunk] at ih ⊢
    rw [ih, hpat, slice_concat]
  | @mismatched steps a b hab hn hv ih =>
    simp only [output, List.map_cons, List.foldr_cons, chunk] at ih ⊢
    rw [ih, ← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), slice_concat]

/-- The source replacement operation is the identity when its two tokens
coincide. The proof uses the string search model, not iterator evaluation. -/
theorem replace_same (source pat : String) (hp : pat ≠ "") :
    source.replace pat pat = source := by
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList source.toSlice
  rw [replace_of_certificate source pat pat hp _ hv,
    output_same pat hp source.toSlice source.toSlice.startPos _ hv]
  simp

/-- If the initial search interval is a match, replacement begins with the
replacement text, regardless of subsequent matches. -/
private theorem output_leading_prefix (pat replacement : String) (hp : pat ≠ "")
    (source : String.Slice) (pos q : source.Pos) (steps : List (SearchStep source))
    (hq : IsLongestMatchAt pat pos q) (hv : IsValidSearchFrom pat pos steps) :
    ∃ tail, output replacement steps = replacement ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos => exact False.elim (Std.not_lt_of_ge q.le_endPos hq.lt)
  | @matched steps a b hm hv =>
    exact ⟨output replacement steps, by simp [output, chunk]⟩
  | mismatched hab hn hv =>
    exact False.elim (hn _ (Std.le_refl _) hab hq.matchesAt)

/-- Replacing a nonempty initial token preserves its replacement as a prefix. -/
theorem replace_initial_prefix (pat tail replacement : String) (hp : pat ≠ "") :
    ∃ rest, (pat ++ tail).replace pat replacement = replacement ++ rest := by
  let source := (pat ++ tail).toSlice
  have he : source.copy = pat ++ tail := String.copy_toSlice
  let q := String.Slice.Pos.ofEqAppend he
  have hq : IsLongestMatchAt pat source.startPos q := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    have hc := congrArg String.toByteArray
      (String.Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq
    simpa only [← String.Slice.slice_startPos, String.Slice.toByteArray_copy_slice,
      String.Slice.offset_startPos, String.Pos.Raw.byteIdx_zero] using hc
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList source
  rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
  exact output_leading_prefix pat replacement hp source source.startPos q _ hq hv

/-- Side-zero FAN spelling performs two identity substitutions. -/
theorem fan_side_zero (a : String) : FanString.sideSpell 0 a = a := by
  change (a.replace "FAN0" "FAN0").replace "BF0" "BF0" = a
  rw [replace_same _ "FAN0" (by decide), replace_same _ "BF0" (by decide)]

/-! A short source prefix is enough for every FAN constructor. Keeping the
suffix abstract avoids reducing the generated state and transition spellings. -/
private def FanPre (p a : String) : Prop := ∃ rest, a = p ++ rest

private theorem FanPre.lit {p a : String} (h : p.toList <+: a.toList) : FanPre p a := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

private theorem FanPre.append {p a : String} (h : FanPre p a) (tail : String) :
    FanPre p (a ++ tail) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ tail, String.append_assoc ..⟩

/-! Each branch below reveals just the outer spelling constructor. Associativity
exposes a closed literal head; the rest, including arbitrary states, stays opaque. -/
private theorem fan_spell_pre (g : FanStructuralCore.Label) :
    FanPre "c43-r1-FAN0" (FanStructuralSpelling.spell g) ∨
    FanPre "c43-r1-BF0" (FanStructuralSpelling.spell g) := by
  cases g with
  | north g =>
    left
    cases g <;>
      (dsimp only [FanStructuralSpelling.spell,
        FanStructuralSpelling.northPortSpell, FanStructuralSpelling.northBase]
       simp only [String.append_assoc]
       exact FanPre.append (FanPre.lit (by decide)) _)
  | guide p s g =>
    left
    cases g <;>
      (dsimp only [FanStructuralSpelling.spell, FanStructuralSpelling.guidePortSpell]
       simp only [String.append_assoc]
       exact FanPre.append (FanPre.lit (by decide)) _)
  | excursion p s b g =>
    left
    cases g <;>
      (dsimp only [FanStructuralSpelling.spell, FanStructuralSpelling.excursionPortSpell]
       simp only [String.append_assoc]
       exact FanPre.append (FanPre.lit (by decide)) _)
  | resetStart p k =>
    left
    dsimp only [FanStructuralSpelling.spell]
    simp only [String.append_assoc]
    exact FanPre.append (FanPre.lit (by decide)) _
  | west p g =>
    left
    cases g <;>
      (dsimp only [FanStructuralSpelling.spell, FanStructuralCore.westPortSpell]
       simp only [String.append_assoc]
       exact FanPre.append (FanPre.lit (by decide)) _)
  | route p g =>
    left
    cases g <;>
      (dsimp only [FanStructuralSpelling.spell, FanStructuralSpelling.routePortSpell]
       simp only [String.append_assoc]
       exact FanPre.append (FanPre.lit (by decide)) _)
  | gateWire p k =>
    left
    dsimp only [FanStructuralSpelling.spell, FanStructuralCore.gateWireSpell]
    simp only [String.append_assoc]
    exact FanPre.append (FanPre.lit (by decide)) _
  | bfLaunch p =>
    right
    dsimp only [FanStructuralSpelling.spell]
    simp only [String.append_assoc]
    exact FanPre.append (FanPre.lit (by decide)) _
  | bfReaderStart p =>
    right
    dsimp only [FanStructuralSpelling.spell]
    simp only [String.append_assoc]
    exact FanPre.append (FanPre.lit (by decide)) _

#print axioms replace_initial_prefix
#print axioms replace_same
#print axioms ret_strip_text
end Tile.Section4.U4.R5Q6Lo3ForeignResidual
