/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossTdnPhase
public import Tile.Section4.Round3.P7RegionShallow
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGenEven.Templates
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

This checks the literal chain and TDN piece-cell tables under the cooriented,
same-face final-pass equations. It does not normalize an arbitrary sender
block or prove a global `crossCells` exclusion. The phase tag is retained:
`SegWest` has positive physical slot, while `Station` need only have slot
at most the word length.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossTdnPairs

open Tile.Section4.Round3
open Tile.Section4.Round3.Q6serGen (CKind chainTmpl)
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.PassDriverTDNPieceGenerated (Cell)
open Tile.Section4.Round3.P7RegionShallow (allK)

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

theorem finitePairsOK_true : finitePairsOK = true := by decide +kernel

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
    (P7RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- No prefix literal matches the cooriented shallow final-pass equation. -/
theorem prefix_match_impossible
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p : Bool) (c : Cell) (hc : c ∈ prefixCells p)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    False := by
  have h := pairOK_source K t p false .pre c
    (P7RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- A matching segment literal is west, against P, with x residue +32. -/
theorem segment_match_forces_P_west
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p east : Bool) (c : Cell) (hc : c ∈ segCells p east)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    east = false ∧ K = .P ∧ c.1 - t.1 = 32 := by
  have h := pairOK_source K t p false (.segment east) c
    (P7RegionShallow.mem_allK K) ht hc
  cases east <;> cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- A matching head literal is F or M, with x residue -32. -/
theorem head_match_forces_F_or_M
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p : Bool) (c : Cell) (hc : c ∈ headCells p)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    (K = .F ∨ K = .M) ∧ t.1 - c.1 = 32 := by
  have h := pairOK_source K t p false .head c
    (P7RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

end Tile.Section4.Round3.R5ChainCrossTdnPairs

#print axioms Tile.Section4.Round3.R5ChainCrossTdnPairs.finitePairsOK_true
#print axioms Tile.Section4.Round3.R5ChainCrossTdnPairs.pairOK_source
#print axioms Tile.Section4.Round3.R5ChainCrossTdnPairs.station_match_forces_P
#print axioms Tile.Section4.Round3.R5ChainCrossTdnPairs.prefix_match_impossible
#print axioms Tile.Section4.Round3.R5ChainCrossTdnPairs.segment_match_forces_P_west
#print axioms Tile.Section4.Round3.R5ChainCrossTdnPairs.head_match_forces_F_or_M
