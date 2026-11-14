/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.MacroSeedR5Branch
public import Tile.Section4.Round3.MacroSeedR5Census
public import Tile.Section4.Round3.R5SeedLaneVacant
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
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
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Init.Data.Bool
import all Init.Prelude
import all Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import all Init.Data.Fin.Lemmas
import all Init.Data.Fin.Basic
import all Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import all Init.GetElem
import all Mathlib.Algebra.Notation.Pi.Defs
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Data.Int.SuccPred
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Int.Init
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# P13: the seed layout and the neighbour residue from the column templates

The emitted macroseed (`MacroSeedR5Census.seedRel`, with the branch templates
`MacroSeedR5Branch.branchTemplates` on the residue origin `resOrigin n =
(-(32L+17), H+97, 0)`, i.e. `(px, c+yd-17, 0)` in the signed seed frame) is shown to
satisfy the two layout premises its consumers state:

* `seedLayout_of_cells`: A6's `RetentionR5SeedLayout.SeedLayout` (every seed cell in one
  of the eight `seedBoxes`);
* `neighbourResidue_of_cells`: A5's `R5SeedLaneVacant.NeighbourResidue` for the words
  `fun s => words (sideIdx s)`.

Both from one per-cell fact in the side-0 frame (`SideOK`): `x ∈ [-32L-58, 0]`,
`y ∈ [0, H+122]`, `z ∈ [-32, 18]`; at `y ≤ H` the cell is on the trunk/lane axis
(`x = 0`, `z ≤ -14`); at `y ≥ H` either the depth `y - H` is `< 113` or the cell is a
`ResCell` of the word.  The residue half is one kernel check on the eight templates
(`branch_resCell`): an entry at `e.y ≥ 16` (depth `e.y + 97 ≥ 113`) is, at depth
`e.y + 97`, in `resCol b first` at its own column, or in the next column's `resCol _
false` for either bit (non-last column), or in `resEnd` (last column).  The depth offset
`97` is `H + 97 - H`: `resOrigin` sits at `y = H + 97`, since
`laneY n = c - a - 55 = H + 58` (`a = 17 hz + 57`, `H = 17 hz + 170`) is `39` rows below
it.

Side convention: `seedRel` turns branch `k` by `rho k` (counter-clockwise), so it
points into the neighbour `rho k (0,1,0)`; A5's side `s` is the neighbour
`dirOf s = rot1^s (0,1,0)` (clockwise) with frame `rotSide s = rho (sideIdx s)`,
`sideIdx s = -s`.

`hword` (a valid key leaving the seed on side `s` carries `ws s`): with the census the
seed block decodes to `t₀`, so `ParentCompatible` forces the key's parent tile to be
`t₀`, and `KeyValid` makes the key's word `codec.offered (y₀, s) t₀`.  So
`seedNeighbourLanesOpen_of_decoded` consumes `SeedLanesVacantOn` for
`ws s := (codec.offered (y₀, s) t₀).1` with no further premise, and the emitter's
obligation is only that branch `sideIdx s` is built on that word (`hwords`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MacroSeedR5Lane

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Tile3)
open Tile.Section4.Round3.SeedColumns (Entry Templates seedManifest mem_seedManifest cellPos)
open Tile.Section4.Round3.MacroSeedR5Branch
open Tile.Section4.Round3.MacroSeedR5Census (rho laneX laneY lanePath trunk seedRel)
open Tile.Section4.Round3.R5SeedLaneVacant (resCol resEnd ResCell NeighbourResidue)
open Tile.Section4.Round3.RetentionR5SeedLayout (SeedLayout seedBoxes InBox)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_ dirOf)
open Tile.Section4.Round3.RetentionR5Home (Lz vec)
open Tile.Section4.Round3.R5ServiceInstallLayout (rotSide)
open Tile.Section4.Round3.ScaleR5 (Pt)

/-! ## 1. The template check -/

/-- The residue test of one template entry, as a `Bool`. -/
def resOK (b f l : Bool) (e : Entry) : Bool :=
  decide (e.y < 16) || (resCol b f).contains (e.x, e.y + 97, e.z) ||
    (l && resEnd.contains (e.x - 32, e.y + 97, e.z)) ||
    (!l && (resCol false false).contains (e.x - 32, e.y + 97, e.z) &&
      (resCol true false).contains (e.x - 32, e.y + 97, e.z))

theorem resOK_all : ∀ b f l : Bool, (branchTemplates b f l).all (resOK b f l) = true := by
  decide +kernel

/-- **The residue cells of every branch template**, at depth `e.y + 97 ≥ 113`. -/
theorem branch_resCell (b f l : Bool) (e : Entry) (he : e ∈ branchTemplates b f l)
    (hy : 16 ≤ e.y) :
    (e.x, e.y + 97, e.z) ∈ resCol b f ∨
      (l = true ∧ (e.x - 32, e.y + 97, e.z) ∈ resEnd) ∨
      (l = false ∧ ∀ b' : Bool, (e.x - 32, e.y + 97, e.z) ∈ resCol b' false) := by
  have h := List.all_eq_true.mp (resOK_all b f l) e he
  have hy' : decide (e.y < 16) = false := by simp; omega
  simp only [resOK, hy', Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at h
  rcases h with (h | ⟨hl, h⟩) | ⟨⟨hl, h0⟩, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hl, h⟩)
  · refine Or.inr (Or.inr ⟨hl, fun b' => ?_⟩)
    cases b' <;> assumption

/-! ## 2. The side-0 frame -/

/-- The residue origin `(px, c + yd - 17, 0) = (-(32L+17), H+97, 0)`. -/
def resOrigin (n : ℕ) : Position 3 :=
  MacroSeedR5Census.pos (-(32 * Lz n + 17)) (ReprR5.halfScale n + 97) 0

/-- The emitted relative cells: `SEEDC` and `seedRel` on the branch templates. -/
def seedCells (n : ℕ) (words : Fin 4 → List Bool) : List (Position 3) :=
  PassDriverRaceGenerated.cellPos PassDriverRace.centreCell ::
    seedRel n branchTemplates (fun _ => resOrigin n) words

/-- The per-cell fact in the side-0 frame. -/
def SideOK (n : ℕ) (w : List Bool) (x y z : ℤ) : Prop :=
  -(32 * Lz n) - 58 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ ReprR5.halfScale n + 122 ∧ -32 ≤ z ∧ z ≤ 18 ∧
    (y ≤ ReprR5.halfScale n → x = 0 ∧ z ≤ -14) ∧
    (ReprR5.halfScale n ≤ y →
      y - ReprR5.halfScale n < 113 ∨ ResCell w (x + 32 * Lz n + 17) (y - ReprR5.halfScale n) z)

theorem laneY_eq (n : ℕ) : laneY n = ReprR5.halfScale n + 58 := by
  have hH := RetentionR5Home.halfScale_eq n
  have hc := RetentionR5Home.scale_eq n
  have ha : (ScaleR5.radiusR5 n : ℤ) = 17 * RetentionR5Home.hz n + 57 := by
    have := (ScaleR5.scaleR5_closed_form n).1
    unfold RetentionR5Home.hz; omega
  unfold laneY; omega

theorem laneX_eq (n : ℕ) : laneX n = -(32 * Lz n) - 58 := by
  unfold laneX Lz; ring

theorem half_ge (n : ℕ) : 32 * Lz n + 671 ≤ ReprR5.halfScale n :=
  RetentionR5SeedLayout.half_ge_width n

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

/-- The axis cells `(0, y, z)` with `0 ≤ y ≤ H`, `-32 ≤ z ≤ -14`. -/
theorem sideOK_axis (n : ℕ) (w : List Bool) {y z : ℤ} (hy0 : 0 ≤ y)
    (hy : y ≤ ReprR5.halfScale n) (hz0 : -32 ≤ z) (hz : z ≤ -14) : SideOK n w 0 y z := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  refine ⟨by omega, le_rfl, hy0, by omega, hz0, by omega, fun _ => ⟨rfl, hz⟩, fun h => ?_⟩
  left; omega

/-- The lane cells. -/
theorem sideOK_lane (n : ℕ) (w : List Bool) {q : Position 3} (hq : q ∈ lanePath n) :
    SideOK n w (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hY := laneY_eq n
  have hX := laneX_eq n
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' : (j : ℤ) < laneY n := by
        have := List.mem_range.mp hj; omega
      simp only [MacroSeedR5Census.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by omega, le_rfl, by omega, by omega, le_rfl, by omega,
        fun _ => ⟨rfl, by omega⟩, fun _ => Or.inl (by omega)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' : (j : ℤ) < -laneX n := by
        have := List.mem_range.mp hj; omega
      simp only [MacroSeedR5Census.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by omega, by omega, by omega, by omega, le_rfl, by omega,
        fun h => absurd h (by omega), fun _ => Or.inl (by omega)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj' := List.mem_range.mp hj
    simp only [MacroSeedR5Census.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun h => absurd h (by omega), fun _ => Or.inl (by omega)⟩

/-- The residue cells. -/
theorem sideOK_residue (n : ℕ) {w : List Bool} (hlen : w.length = ScaleR5.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ (seedManifest branchTemplates (resOrigin n) w).map (·.position)) :
    SideOK n w (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  have hb := branchTemplates_bounds _ _ _ e he
  have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
  have hx : (SeedColumns.colCell (resOrigin n) i e).position 0 =
      -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) := by
    simp [SeedColumns.colCell, cellPos, resOrigin, SeedColumns.pos, MacroSeedR5Census.pos]
  have hy : (SeedColumns.colCell (resOrigin n) i e).position 1 =
      ReprR5.halfScale n + 97 + e.y := by
    simp [SeedColumns.colCell, cellPos, resOrigin, SeedColumns.pos, MacroSeedR5Census.pos]
  have hz : (SeedColumns.colCell (resOrigin n) i e).position 2 = e.z := by
    simp [SeedColumns.colCell, cellPos, resOrigin, SeedColumns.pos, MacroSeedR5Census.pos]
  rw [hx, hy, hz]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    fun h => absurd h (by omega), fun _ => ?_⟩
  by_cases hd : e.y < 16
  · left; omega
  right
  have hdep : ReprR5.halfScale n + 97 + e.y - ReprR5.halfScale n = e.y + 97 := by ring
  have hu : -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) + 32 * Lz n + 17 = 32 * (i : ℤ) + e.x := by
    ring
  rw [hdep, hu]
  have hget : w.getD i false = w[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have he' : e ∈ branchTemplates w[i] (decide (i = 0)) (i + 1 == w.length) := by
    have : SeedColumns.colTemplate branchTemplates w i =
        branchTemplates w[i] (decide (i = 0)) (i + 1 == w.length) := by
      unfold SeedColumns.colTemplate
      rw [hget]
      congr 1
    rw [← this]; exact he
  rcases branch_resCell _ _ _ e he' (by omega) with h | ⟨hl, h⟩ | ⟨hl, h⟩
  · left
    refine ⟨i, hi, ?_⟩
    have : 32 * (i : ℤ) + e.x - 32 * (i : ℤ) = e.x := by ring
    rw [this]; exact h
  · right
    have hil : i + 1 = w.length := by simpa using hl
    have : 32 * (i : ℤ) + e.x - 32 * (w.length : ℤ) = e.x - 32 := by
      rw [← hil]; push_cast; ring
    rw [this]; exact h
  · left
    have hil : i + 1 < w.length := by
      have : i + 1 ≠ w.length := by simpa using hl
      omega
    refine ⟨i + 1, hil, ?_⟩
    have h1 : decide (i + 1 = 0) = false := by simp
    have : 32 * (i : ℤ) + e.x - 32 * ((i + 1 : ℕ) : ℤ) = e.x - 32 := by push_cast; ring
    rw [this, h1]; exact h _

/-- **Every emitted cell is a turned side-0 cell satisfying `SideOK`.** -/
theorem seedCells_sideOK (n : ℕ) {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ seedCells n words) :
    ∃ k : Fin 4, ∃ q : Position 3, r = rho k q ∧ SideOK n (words k) (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hrho0 : ∀ q : Position 3, rho 0 q = q := by
    intro q; funext i; fin_cases i <;> rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨0, _, (hrho0 _).symm, ?_⟩
    show SideOK n (words 0) 0 0 (-14)
    exact sideOK_axis n _ le_rfl (by omega) (by norm_num) (by norm_num)
  unfold seedRel at hr
  rcases List.mem_append.mp hr with ht | hr
  · unfold trunk at ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have hj' := List.mem_range.mp hj
    refine ⟨0, _, (hrho0 _).symm, ?_⟩
    simp only [MacroSeedR5Census.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact sideOK_axis n _ le_rfl (by omega) (by omega) (by omega)
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    refine ⟨k, q, rfl, ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact sideOK_lane n _ hq
    · exact sideOK_residue n (hlen k) hq

/-! ## 3. The layout and the neighbour residue -/

variable {SL : Type} [DecidableEq SL]

/-- **The emitted-cell hypothesis**: every occupied seed cell is the placement
`at_ n p₀` of an emitted relative cell. -/
def SeedCellsAt (n : ℕ) (p₀ : Position 3) (U : System 3 SL) (words : Fin 4 → List Bool) :
    Prop :=
  ∀ p : Position 3, U.seedState.1 p ≠ none →
    ∃ r ∈ seedCells n words, p = at_ n p₀ (r 0, r 1, r 2)

/-- **A6's `SeedLayout` for the emitted macroseed**, for every `n`. -/
theorem seedLayout_of_cells {n : ℕ} {p₀ : Position 3} {U : System 3 SL}
    {words : Fin 4 → List Bool} (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    (h : SeedCellsAt n p₀ U words) : SeedLayout n p₀ U := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := h p hp
  obtain ⟨k, q, rfl, hx0, hx1, hy0, hy1, hz0, hz1, hax, -⟩ := seedCells_sideOK n hlen hr
  have hw := half_ge n
  rcases lt_trichotomy (q 1) (ReprR5.halfScale n) with hq | hq | hq
  · obtain ⟨hx, hz⟩ := hax hq.le
    fin_cases k <;> first
      | exact ⟨_, List.getElem_mem (show 0 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 1 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 2 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 3 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 4 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 5 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 6 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 7 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
  · obtain ⟨hx, hz⟩ := hax hq.le
    fin_cases k <;> first
      | exact ⟨_, List.getElem_mem (show 0 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 1 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 2 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 3 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 4 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 5 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 6 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 7 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
  · fin_cases k <;> first
      | exact ⟨_, List.getElem_mem (show 0 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 1 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 2 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 3 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 4 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 5 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 6 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩
      | exact ⟨_, List.getElem_mem (show 7 < (seedBoxes n).length by simp [seedBoxes]), _,
          by simp [seedBoxes, InBox, rho, MacroSeedR5Census.pos]; omega, rfl⟩

/-- A5's side `s` (neighbour `dirOf s`, frame `rotSide s`) is `seedRel`'s branch
`sideIdx s = -s`. -/
def sideIdx : Side → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1

/-- The placement difference: a cell placed in the neighbour block `p₀ + d` at `w` is
the cell placed in `p₀` at `w + c·d`. -/
theorem at_neighbour_eq {n : ℕ} {p₀ q : Position 3} {w r : Pt}
    (h : at_ n q w = at_ n p₀ r) (i : Fin 3) :
    vec r i = vec w i + 2 * ReprR5.halfScale n * (q i - p₀ i) := by
  have hi := congrFun h i
  have hc := RetentionR5Commit.scale_eq_two_half n
  have hs : scaleInt (ReprR5.blockScale n) = (ScaleR5.scaleR5 n : ℤ) := rfl
  simp only [at_, hs, hc] at hi
  linear_combination -hi

/-- **A5's `NeighbourResidue` for the emitted macroseed**, for every `n` and every word
family of length `L`. -/
theorem neighbourResidue_of_cells {n : ℕ} {p₀ : Position 3} {U : System 3 SL}
    {words : Fin 4 → List Bool} (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    (h : SeedCellsAt n p₀ U words) :
    NeighbourResidue n p₀ U (fun s => words (sideIdx s)) := by
  intro s t hcube hne
  obtain ⟨r, hr, heq⟩ := h _ hne
  obtain ⟨k, q, rfl, hx0, hx1, hy0, hy1, hz0, hz1, -, hres⟩ := seedCells_sideOK n hlen hr
  have hw := half_ge n
  have hL := Lz_nonneg n
  have e0 := at_neighbour_eq heq.symm 0
  have e1 := at_neighbour_eq heq.symm 1
  have e2 := at_neighbour_eq heq.symm 2
  obtain ⟨t1, t2, t3⟩ := t
  simp only [InCube] at hcube
  fin_cases s <;> fin_cases k <;>
    simp [vec, dirOf, rotSide, rho, MacroSeedR5Census.pos, sideIdx, Pi.add_apply] at e0 e1 e2 hres ⊢ <;>
    first
    | (exfalso; omega)
    | (have ht1 : t1 = q 0 := by omega
       have ht2 : t2 + ReprR5.halfScale n = q 1 - ReprR5.halfScale n := by omega
       have ht3 : t3 = q 2 := by omega
       refine ⟨by omega, by omega, by omega, ?_⟩
       rw [ht1, ht2, ht3]
       exact (le_or_gt (ReprR5.halfScale n) (q 1)).elim hres (fun h => absurd h (by omega)))

/-! ## 4. The word premise and the emitted program -/

open Tile.Section4.Round3.R5ServiceInstallLayout (slice Payload)
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5LaneR5
open Tile.Section4.Round3.R5SeedLaneVacant (SeedLanesVacantOn)
open Tile.Section4.Round3.R5Witness (R5CodeData)

/-- `placeR5` in `at_` form. -/
theorem placeR5_eq_at (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    MacroSeedR5Decode.placeR5 n y₀ r = at_ n (slice.embed y₀) (r 0, r 1, r 2) := by
  rw [RetentionR5SeedLayout.at_eq_origin_add]
  unfold MacroSeedR5Decode.placeR5
  congr 2
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

open Tile.Section4.Rebuild Tile.Section4.Round3.R5Witness in
/-- **The emitted program places exactly the emitted cells**: with the program's seed
list the `SEEDC` placement followed by placements of `seedRel` cells on the branch
templates and `resOrigin`, `SeedCellsAt` holds for the per-code simulator. -/
theorem seedCellsAt_emitted (D : R5CodeData platform index code hcode)
    (words : Fin 4 → List Bool) {y₀ : Position 2}
    {seedc : SeedPlacementCode} {rest : List SeedPlacementCode}
    (hprog : D.program.seed = seedc :: rest)
    (hseedc : seedc.position 3 = MacroSeedR5Decode.placeR5 D.n y₀
      (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell))
    (hrest : ∀ e ∈ rest, ∃ r ∈ seedRel D.n branchTemplates (fun _ => resOrigin D.n) words,
      e.position 3 = MacroSeedR5Decode.placeR5 D.n y₀ r) :
    SeedCellsAt D.n (slice.embed y₀) D.simulator words := by
  intro p hp
  have hsim : D.simulator.seedState.1 = D.program.decodeSeed index := rfl
  rw [hsim] at hp
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨entry, hmem, hpos, -⟩ := ProgramData.decodeSeed_eq_some hτ
  rw [hprog, List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · exact ⟨_, List.mem_cons_self .., by rw [← hpos, hseedc, placeR5_eq_at]⟩
  · obtain ⟨r, hr, hre⟩ := hrest entry hmem
    exact ⟨r, List.mem_cons_of_mem _ hr, by rw [← hpos, hre, placeR5_eq_at]⟩

end Tile.Section4.Round3.MacroSeedR5Lane

#print axioms Tile.Section4.Round3.MacroSeedR5Lane.branch_resCell
#print axioms Tile.Section4.Round3.MacroSeedR5Lane.seedCells_sideOK
#print axioms Tile.Section4.Round3.MacroSeedR5Lane.seedLayout_of_cells
#print axioms Tile.Section4.Round3.MacroSeedR5Lane.neighbourResidue_of_cells
#print axioms Tile.Section4.Round3.MacroSeedR5Lane.seedCellsAt_emitted
