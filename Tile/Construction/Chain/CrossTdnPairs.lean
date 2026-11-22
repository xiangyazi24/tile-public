/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Templates
public import Tile.Construction.Native.RegionShallow
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import Tile.Construction.Chain.Data
import Tile.Geometry.Segments
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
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
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.EuclideanDomain.Int
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Divisibility.Basic
import all Init.SizeOf
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Ord.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Mathlib.Algebra.EuclideanDomain.Defs
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Init.Omega.Coeffs
import all Mathlib.Data.Int.Order.Basic

@[expose] public section


/-!
# Conditional finite TDN/chain pair classification

This classifies the pairs of chain template cells and TDN piece cells under the
cooriented, same-face final-pass equations.  Both sides are polylines through their turning
points, so `finitePairsOK_true` is a test on pairs of segment boxes, read off the corners.
It does not normalize an arbitrary sender block or prove a global `crossCells` exclusion.
The phase tag is retained:
`SegWest` has positive physical slot, while `Station` need only have slot
at most the word length.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossTdnPairs

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Passes.Tdn.KTables
open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)
open Tile.Construction.Native.RegionShallow (allK)

inductive Phase where
  | station | pre | segment (east : Bool) | head
  deriving DecidableEq

/-- Classification of every finite local pair satisfying the cooriented
final-pass y/z equality and x residue. -/
def pairOK (K : CKind) (t : ℤ × ℤ × ℤ × ℕ)
    (phase : Phase) (c : Cell) : Bool :=
  !decide (t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
    t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) ||
  match K, phase with
  | .P, .station => decide (t.1 = c.1)
  | .P, .segment false => decide (c.1 - t.1 = 32)
  | .F, .head => decide (t.1 - c.1 = 32)
  | .M, .head => decide (t.1 - c.1 = 32)
  | _, _ => false

/-- The twelve exact generated source tables, including both parities and
both station bits, satisfy the pair classification. -/
def finitePairsOK : Bool :=
  allK.all fun K => (chainTmpl K).all fun t =>
    [false, true].all fun p =>
      ([false, true].all fun b =>
        (stationCells p b).all fun c => pairOK K t .station c) &&
      (prefixCells p).all (pairOK K t .pre) &&
      ([false, true].all fun east =>
        (segCells p east).all fun c => pairOK K t (.segment east) c) &&
      (headCells p).all (pairOK K t .head)

/-! ### The check on the corners

Both sides are polylines: the chain template of kind `K` through
`Tile.Construction.Chain.Chain.chainTurns K` (`Tile.Construction.Chain.Chain.cellsK_covers`), the
TDN pieces through `Rule.stationTurns`, `Rule.prefixTurns`, `Rule.segTurns`, `Rule.headTurns`
(`Tile.Construction.Passes.Tdn.KTables.*_covers`).  For a chain box and a TDN box, either the
`y`/`z` equations and `t.y ≤ 8` have no solution on the two boxes, or every multiple of `32` in the
box range of `c.x - t.x` is the offset the phase allows.  The kernel checks this on the box pairs
(`boxesOK_all`), with no cell of either side listed. -/

/-- The offset `c.x - t.x` a phase allows for a chain cell of kind `K`. -/
private def allowedOff : CKind → Phase → Option ℤ
  | .P, .station => some 0
  | .P, .segment false => some 32
  | .F, .head => some (-32)
  | .M, .head => some (-32)
  | _, _ => none

/-- `d` is the allowed offset. -/
private def OffOK : Option ℤ → ℤ → Prop
  | some v, d => d = v
  | none, _ => False

private theorem pairOK_of {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} {phase : Phase} {c : Cell}
    (h : (t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧ t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) →
      OffOK (allowedOff K phase) (c.1 - t.1)) :
    pairOK K t phase c = true := by
  unfold pairOK
  by_cases hc : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧ t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0
  · have h' := h hc
    rw [decide_eq_true hc, Bool.not_true, Bool.false_or]
    cases K <;> cases phase <;> (try (rename_i e; cases e)) <;>
      simp only [allowedOff, OffOK] at h' <;> simp only [decide_eq_true_eq] <;> omega
  · rw [decide_eq_false hc, Bool.not_false, Bool.true_or]

/-- No multiple of `32` in `[a, b]`. -/
private def noMult (a b : ℤ) : Bool := decide (b < a ∨ b - b % 32 < a)

/-- Every multiple of `32` in `[lo, hi]` is the allowed offset. -/
private def offBoxOK : Option ℤ → ℤ → ℤ → Bool
  | some v, lo, hi => noMult lo (min hi (v - 1)) && noMult (max lo (v + 1)) hi
  | none, lo, hi => noMult lo hi

private theorem noMult_sound {a b m : ℤ} (h : noMult a b = true) (h1 : a ≤ m) (h2 : m ≤ b)
    (h3 : m % 32 = 0) : False := by
  unfold noMult at h
  rw [decide_eq_true_eq] at h
  omega

private theorem offBoxOK_sound {v : Option ℤ} {lo hi d : ℤ} (h : offBoxOK v lo hi = true)
    (h1 : lo ≤ d) (h2 : d ≤ hi) (h3 : d % 32 = 0) : OffOK v d := by
  cases v with
  | none => exact noMult_sound h h1 h2 h3
  | some v =>
    have h' := Bool.and_eq_true_iff.mp h
    show d = v
    rcases lt_trichotomy d v with hl | he | hg
    · exact (noMult_sound h'.1 h1 (by omega) h3).elim
    · exact he
    · exact (noMult_sound h'.2 (by omega) h2 h3).elim

/-- The `y`/`z` equations and `t.y ≤ 8` have no solution on the boxes `bt`, `bc`. -/
private def Apart (bt bc : Cell × Cell) : Prop :=
  min (max bt.1.2.1 bt.2.2.1) 8 < min bc.1.2.1 bc.2.2.1 - 17 ∨
    max bc.1.2.1 bc.2.2.1 - 17 < min bt.1.2.1 bt.2.2.1 ∨
    max bt.1.2.2 bt.2.2.2 < min bc.1.2.2 bc.2.2.2 + 7 ∨
    max bc.1.2.2 bc.2.2.2 + 7 < min bt.1.2.2 bt.2.2.2

private instance (bt bc : Cell × Cell) : Decidable (Apart bt bc) := by
  unfold Apart
  infer_instance

/-- The pair test of a chain box `bt` and a TDN box `bc`. -/
private def pairBoxOK (v : Option ℤ) (bt bc : Cell × Cell) : Bool :=
  decide (Apart bt bc) ||
    offBoxOK v (min bc.1.1 bc.2.1 - max bt.1.1 bt.2.1) (max bc.1.1 bc.2.1 - min bt.1.1 bt.2.1)

private theorem pairOK_of_box {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} {phase : Phase} {c : Cell}
    {bt bc : Cell × Cell} (ht : Tile.Geometry.Segments.InBox bt.1 bt.2 (t.1, t.2.1, t.2.2.1))
    (hc : Tile.Geometry.Segments.InBox bc.1 bc.2 c)
    (h : pairBoxOK (allowedOff K phase) bt bc = true) :
    pairOK K t phase c = true := by
  apply pairOK_of
  intro hg
  obtain ⟨h1, h2, h3, h4⟩ := hg
  unfold Tile.Geometry.Segments.InBox at ht hc
  dsimp only at ht
  unfold pairBoxOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [decide_eq_true_eq] at h
    unfold Apart at h
    exfalso
    omega
  · exact offBoxOK_sound h (by omega) (by omega) h4

/-- The box-pair test for every box of the chain template of kind `K`. -/
private def boxesOK (K : CKind) : Bool :=
  (Tile.Geometry.Segments.pieceBoxes (Tile.Construction.Chain.Chain.chainTurns K)).all fun bt =>
    ([false, true].all fun p => [false, true].all fun b =>
      (Tile.Geometry.Segments.pieceBoxes
          (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.stationTurns p b)).all
        (pairBoxOK (allowedOff K .station) bt)) &&
    (Tile.Geometry.Segments.pieceBoxes
        Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.prefixTurns).all
      (pairBoxOK (allowedOff K .pre) bt) &&
    ([false, true].all fun east =>
      (Tile.Geometry.Segments.pieceBoxes (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.segTurns
          east)).all
        (pairBoxOK (allowedOff K (.segment east)) bt)) &&
    (Tile.Geometry.Segments.pieceBoxes
        Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.headTurns).all
      (pairBoxOK (allowedOff K .head) bt)

/-- One kernel check per kind, on the corners. -/
private theorem boxesOK_all (K : CKind) : boxesOK K = true := by
  cases K <;> decide +kernel

theorem finitePairsOK_true : finitePairsOK = true := by
  unfold finitePairsOK
  refine List.all_eq_true.mpr fun K _ => List.all_eq_true.mpr fun t ht => ?_
  have htc : (t.1, t.2.1, t.2.2.1) ∈ Tile.Construction.Chain.Chain.cellsK K :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
  obtain ⟨bt, hbt, htin⟩ := Tile.Construction.Chain.Chain.cellsK_covers K _ htc
  have hB := List.all_eq_true.mp (boxesOK_all K) bt hbt
  simp only [Bool.and_eq_true, List.all_eq_true] at hB
  obtain ⟨⟨⟨hS, hP⟩, hG⟩, hH⟩ := hB
  have key : ∀ {phase : Phase} {turns L : List Cell},
      Tile.Geometry.Segments.Covers L (Tile.Geometry.Segments.pieceBoxes turns) →
      (∀ bc ∈ Tile.Geometry.Segments.pieceBoxes turns,
        pairBoxOK (allowedOff K phase) bt bc = true) →
      ∀ c ∈ L, pairOK K t phase c = true := by
    intro phase turns L hL hb c hc
    obtain ⟨bc, hbc, hcin⟩ := hL c hc
    exact pairOK_of_box htin hcin (hb bc hbc)
  refine List.all_eq_true.mpr fun p hp => ?_
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨fun b hb => key (stationCells_covers p b) (hS p hp b hb), key (prefixCells_covers p) hP⟩,
    fun east he => key (segCells_covers p east) (hG east he)⟩, key (headCells_covers p) hH⟩

/-- Membership in one of the exact source lists at a fixed parity. The bit
arguments are used only in the source phases where they select a list. -/
def SourcePiece (p b : Bool) : Phase → Cell → Prop
  | .station, c => c ∈ stationCells p b
  | .pre, c => c ∈ prefixCells p
  | .segment east, c => c ∈ segCells p east
  | .head, c => c ∈ headCells p

private theorem bool_mem (b : Bool) : b ∈ [false, true] := by
  cases b <;> simp

private theorem finitePairsOK_row (K : CKind) (t : ℤ × ℤ × ℤ × ℕ)
    (hK : K ∈ allK) (ht : t ∈ chainTmpl K) (p : Bool) :
    (([false, true].all fun b =>
        (stationCells p b).all fun c => pairOK K t .station c) &&
      (prefixCells p).all (pairOK K t .pre) &&
      ([false, true].all fun east =>
        (segCells p east).all fun c => pairOK K t (.segment east) c) &&
      (headCells p).all (pairOK K t .head)) = true := by
  have h := finitePairsOK_true
  simp only [finitePairsOK, List.all_eq_true] at h
  exact h K hK t ht p (bool_mem p)

/-- The finite certificate applies to every actual literal source cell, not
only to the aggregate Boolean checked above. -/
theorem pairOK_source (K : CKind) (t : ℤ × ℤ × ℤ × ℕ)
    (p b : Bool) (phase : Phase) (c : Cell)
    (hK : K ∈ allK) (ht : t ∈ chainTmpl K)
    (hc : SourcePiece p b phase c) : pairOK K t phase c = true := by
  have h := finitePairsOK_row K t hK ht p
  cases phase with
  | station =>
      have hABC := (Bool.and_eq_true_iff.mp h).1
      have hAB := (Bool.and_eq_true_iff.mp hABC).1
      have hA := (Bool.and_eq_true_iff.mp hAB).1
      have hb := List.all_eq_true.mp hA b (bool_mem b)
      exact List.all_eq_true.mp hb c hc
  | pre =>
      have hABC := (Bool.and_eq_true_iff.mp h).1
      have hAB := (Bool.and_eq_true_iff.mp hABC).1
      have hB := (Bool.and_eq_true_iff.mp hAB).2
      exact List.all_eq_true.mp hB c hc
  | segment east =>
      have hABC := (Bool.and_eq_true_iff.mp h).1
      have hC := (Bool.and_eq_true_iff.mp hABC).2
      have he := List.all_eq_true.mp hC east (bool_mem east)
      exact List.all_eq_true.mp he c hc
  | head =>
      have hD := (Bool.and_eq_true_iff.mp h).2
      exact List.all_eq_true.mp hD c hc

/-- A matching station literal must be a P cell with equal local x. -/
theorem station_match_forces_P
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p b : Bool) (c : Cell) (hc : c ∈ stationCells p b)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    K = .P ∧ t.1 = c.1 := by
  have h := pairOK_source K t p b .station c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- No prefix literal matches the cooriented shallow final-pass equation. -/
theorem prefix_match_impossible
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p : Bool) (c : Cell) (hc : c ∈ prefixCells p)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    False := by
  have h := pairOK_source K t p false .pre c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- A matching segment literal is west, against P, with x residue +32. -/
theorem segment_match_forces_P_west
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p east : Bool) (c : Cell) (hc : c ∈ segCells p east)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    east = false ∧ K = .P ∧ c.1 - t.1 = 32 := by
  have h := pairOK_source K t p false (.segment east) c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases east <;> cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- A matching head literal is F or M, with x residue -32. -/
theorem head_match_forces_F_or_M
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p : Bool) (c : Cell) (hc : c ∈ headCells p)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    (K = .F ∨ K = .M) ∧ t.1 - c.1 = 32 := by
  have h := pairOK_source K t p false .head c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

end Tile.Construction.Chain.CrossTdnPairs

#print axioms Tile.Construction.Chain.CrossTdnPairs.finitePairsOK_true
#print axioms Tile.Construction.Chain.CrossTdnPairs.pairOK_source
#print axioms Tile.Construction.Chain.CrossTdnPairs.station_match_forces_P
#print axioms Tile.Construction.Chain.CrossTdnPairs.prefix_match_impossible
#print axioms Tile.Construction.Chain.CrossTdnPairs.segment_match_forces_P_west
#print axioms Tile.Construction.Chain.CrossTdnPairs.head_match_forces_F_or_M
