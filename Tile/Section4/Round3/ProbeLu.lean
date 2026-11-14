/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.R5Q6NativeSpell
public import Tile.Section4.U4.Z10BStructuralProbe
public import Tile.Section4.U4.R5Platform
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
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
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Z10BLabelData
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
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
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
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeLu

attribute [local irreducible] Tile.Section4.U4.R5Platform.platform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Section4.U4

noncomputable section

/-- Only the generation-parity conventions are converted. -/
def sourceParity : Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

/-- The existing ordinary source LU, with its unchanged String spelling. -/
def sourceLu (p : Bool) (s : Q6StructuralProbeState.State)
    (b : Bool) : PhysicalTile 3 String :=
  Q6StructuralProbeReader.physicalSpell
    (Q6StructuralProbeReader.rawTile p s b .lu)

/-- Index zero is the actual reader-prefix head, not a stock-row number. -/
def luIndex (p : Bool) (s : Q6StructuralProbeState.State)
    (b : Bool) : Q6StructuralProbeFamily.StationIndex :=
  ⟨(p, s, b), ⟨0, by
    simp only [Q6StructuralProbeStation.stationPiece,
      Q6StructuralProbeStation.nativePiece,
      Q6StructuralProbeReader.readerPiece,
      List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    omega⟩⟩

/-- Exact source occurrence, uniform in all semantic countdown states. -/
theorem stationTile_luIndex (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    Q6StructuralProbeFamily.stationTile (luIndex p s b) =
      Q6StructuralProbeReader.rawTile p s b .lu := by
  rfl

/-- The ordinary LU cannot trigger the source terminal-fork repair:
    its xm face is blank. -/
theorem sourceLu_terminal_false (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    Q6InventoryRepair.terminalFork (sourceLu p s b) = false := by
  rfl

/-- The actual source repair fixes this constructor. -/
theorem sourceLu_repair (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    Z10BStructuralProbe.repair (sourceLu p s b) = sourceLu p s b := by
  simp only [Z10BStructuralProbe.repair, sourceLu_terminal_false,
    Bool.false_eq_true, ite_false]

/-- The actual repaired family generator at the exhibited occurrence. -/
theorem station_gen_luIndex (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    Z10BStructuralProbe.stationFamily.gen (luIndex p s b) =
      sourceLu p s b := by
  change Z10BStructuralProbe.repair
      (Q6StructuralProbeReader.physicalSpell
        (Q6StructuralProbeFamily.stationTile (luIndex p s b))) = _
  rw [stationTile_luIndex]
  exact sourceLu_repair p s b

/-- Source-family membership uses the occurrence, not a stock scan. -/
theorem sourceLu_mem_station (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    sourceLu p s b ∈ Z10BStructuralProbe.stationFamily.stock := by
  exact Family.mem_stock.mpr
    ⟨luIndex p s b, station_gen_luIndex p s b⟩

/-- The physical lower port is retained exactly, including its source name. -/
theorem sourceLu_zm (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    sourceLu p s b zm = some
      (Q6StructuralProbeReader.labelSpell (.north (.lo p s 3))) := by
  rfl

/-- Vertical direction is fixed by each of the four physical frames.
    This checks frame geometry only, not states or stock. -/
theorem framed_sourceLu_zm (frame : Fin 4) (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    FrozenFrames.tile frame (sourceLu p s b) zm = some
      (FrozenFrames.label frame
        (Q6StructuralProbeReader.labelSpell (.north (.lo p s 3)))) := by
  fin_cases frame <;> rfl

/-- The source-primary base really contains this repaired PROBE occurrence. -/
theorem sourceLu_mem_base (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    sourceLu p s b ∈ Z10BStructural.base.stock := by
  apply (Z10BStructural.mem_base_stock _).2
  apply Or.inr
  apply Or.inr
  apply (Z10BStructuralCore.mem_core_stock _).2
  exact Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (sourceLu_mem_station p s b)))))

/-- Framing follows the actual z10b catalog entry. -/
theorem framed_sourceLu_mem_old_stock (frame : Fin 4) (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    FrozenFrames.tile frame (sourceLu p s b) ∈
      R5Inventory.r5Inventory.stock := by
  rw [Inventory.mem_stock]
  refine ⟨R5Inventory.Fam.z10b frame, ?_⟩
  change FrozenFrames.tile frame (sourceLu p s b) ∈
    (FrozenFrames.family frame Z10BStructural.base).stock
  exact FrozenFrames.mem_stock_image (sourceLu_mem_base p s b)

/-- The installed six-key deletion cannot remove an LU with nonblank zm. -/
theorem framed_sourceLu_not_delete6 (frame : Fin 4) (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    ¬ P5ForkReplacementDesign.Delete6
      (FrozenFrames.tile frame (sourceLu p s b)) := by
  rintro ⟨side, par, _, he⟩
  have hz := congrFun he zm
  rw [framed_sourceLu_zm, P5ForkReplacementDesign.oldKey,
    R5Q6NativeSpell.oldFork_zm_none] at hz
  cases hz

/-- Uniform semantic LU membership in the unchanged, repaired platform. -/
theorem framed_sourceLu_installed (frame : Fin 4) (p : Bool)
    (s : Q6StructuralProbeState.State) (b : Bool) :
    FrozenFrames.tile frame (sourceLu p s b) ∈
      R5Platform.platform.tileSet := by
  with_reducible exact (R5Platform.mem_platform_of_mem_old_stock _
    (framed_sourceLu_mem_old_stock frame p s b)
    (framed_sourceLu_not_delete6 frame p s b))

/-! The numeric bridge below is for pInitial, not every numeric PState. -/

/-- Exact original numeric renderer -> ordinary source constructor.
    Only the two named initial-LU rows and their six faces are reduced.
    There is no inventory enumeration and no state-family scan. -/
theorem initial_lu_spell (p : Q6serGen.Parity) (b : Bool) :
    GlueLift.liftTile Z10BString.labelName
        (PassDriverProbe.luTile p Q6serGen.pInitial) =
      sourceLu (sourceParity p) .head b := by
  cases p <;> funext d
  all_goals
    rcases d with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;> rfl

/-- Read the original numeric template head directly. No generated
    stationOK certificate or whole-state enumeration is invoked. -/
theorem original_localMoves_head (p : Q6serGen.Parity) (b : Bool) :
    (PassDriverProbe.localMoves p Q6serGen.pInitial b).head? =
      some (pos (-1) 1 1, PassDriverProbe.luTile p Q6serGen.pInitial) := by
  cases p <;> cases b <;> rfl

/-- The exhibited ordinary move actually occurs in original localMoves. -/
theorem initial_lu_mem_localMoves (p : Q6serGen.Parity) (b : Bool) :
    (pos (-1) 1 1, PassDriverProbe.luTile p Q6serGen.pInitial) ∈
      PassDriverProbe.localMoves p Q6serGen.pInitial b := by
  have head_mem {α : Type} (xs : List α) (x : α)
      (h : xs.head? = some x) : x ∈ xs := by
    cases xs with
    | nil => cases h
    | cons y ys =>
        have hy : y = x := Option.some.inj h
        subst y
        exact List.mem_cons_self
  exact head_mem _ _ (original_localMoves_head p b)

#print axioms stationTile_luIndex
#print axioms framed_sourceLu_installed
#print axioms initial_lu_spell
#print axioms original_localMoves_head
end
end Tile.Section4.Round3.ProbeLu
