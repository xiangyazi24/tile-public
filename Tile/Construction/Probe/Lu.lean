/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Prefix.NativeSpell
public import Tile.Construction.FrameZero.Probe
public import Tile.Construction.Platform.TileNumbering
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.FrameZero.LabelData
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

namespace Tile.Construction.Probe.Lu

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

noncomputable section

/-- Only the generation-parity conventions are converted. -/
def sourceParity : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

/-- The existing ordinary source LU, with its unchanged String spelling. -/
def sourceLu (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (b : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Prefix.ProbeReader.physicalSpell
    (Tile.Construction.Prefix.ProbeReader.rawTile p s b .lu)

/-- Index zero is the actual reader-prefix head, not a stock-row number. -/
def luIndex (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (b : Bool) : Tile.Construction.Prefix.ProbeFamily.StationIndex :=
  ⟨(p, s, b), ⟨0, by
    simp only [Tile.Construction.Prefix.ProbeStation.stationPiece,
      Tile.Construction.Prefix.ProbeStation.nativePiece,
      Tile.Construction.Prefix.ProbeReader.readerPiece,
      List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    omega⟩⟩

/-- Exact source occurrence, uniform in all semantic countdown states. -/
theorem stationTile_luIndex (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Prefix.ProbeFamily.stationTile (luIndex p s b) =
      Tile.Construction.Prefix.ProbeReader.rawTile p s b .lu := by
  rfl

/-- The ordinary LU cannot trigger the source terminal-fork repair:
    its xm face is blank. -/
theorem sourceLu_terminal_false (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (sourceLu p s b) = false := by
  rfl

/-- The actual source repair fixes this constructor. -/
theorem sourceLu_repair (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.FrameZero.Probe.repair (sourceLu p s b) = sourceLu p s b := by
  simp only [Tile.Construction.FrameZero.Probe.repair, sourceLu_terminal_false,
    Bool.false_eq_true, ite_false]

/-- The actual repaired family generator at the exhibited occurrence. -/
theorem station_gen_luIndex (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.FrameZero.Probe.stationFamily.gen (luIndex p s b) =
      sourceLu p s b := by
  change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationTile (luIndex p s b))) = _
  rw [stationTile_luIndex]
  exact sourceLu_repair p s b

/-- Source-family membership uses the occurrence, not a stock scan. -/
theorem sourceLu_mem_station (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    sourceLu p s b ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock := by
  exact Tile.Construction.Family.Family.mem_stock.mpr
    ⟨luIndex p s b, station_gen_luIndex p s b⟩

/-- The physical lower port is retained exactly, including its source name. -/
theorem sourceLu_zm (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    sourceLu p s b zm = some
      (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo p s 3))) := by
  rfl

/-- Vertical direction is fixed by each of the four physical frames.
    This checks frame geometry only, not states or stock. -/
theorem framed_sourceLu_zm (frame : Fin 4) (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b) zm = some
      (Tile.Construction.Frames.Frozen.label frame
        (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo p s 3)))) := by
  fin_cases frame <;> rfl

/-- The source-primary base really contains this repaired PROBE occurrence. -/
theorem sourceLu_mem_base (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    sourceLu p s b ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock _).2
  apply Or.inr
  apply Or.inr
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).2
  exact Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (sourceLu_mem_station p s b)))))

/-- Framing follows the actual z10b catalog entry. -/
theorem framed_sourceLu_mem_old_stock (frame : Fin 4) (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b) ∈
      Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rw [Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.z10b frame, ?_⟩
  change Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b) ∈
    (Tile.Construction.Frames.Frozen.family frame
        Tile.Construction.FrameZero.Z10BStructural.base).stock
  exact Tile.Construction.Frames.Frozen.mem_stock_image (sourceLu_mem_base p s b)

/-- The installed six-key deletion cannot remove an LU with nonblank zm. -/
theorem framed_sourceLu_not_delete6 (frame : Fin 4) (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b)) := by
  rintro ⟨side, par, _, he⟩
  have hz := congrFun he zm
  rw [framed_sourceLu_zm, Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldKey,
    Tile.Construction.Prefix.NativeSpell.oldFork_zm_none] at hz
  cases hz

/-! The numeric bridge below is for pInitial, not every numeric PState. -/

/-- Exact original numeric renderer -> ordinary source constructor.
    Only the two named initial-LU rows and their six faces are reduced.
    There is no inventory enumeration and no state-family scan. -/
theorem initial_lu_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (b : Bool) :
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Probe.Probe.luTile p Tile.Construction.Prefix.Q6serGen.pInitial) =
      sourceLu (sourceParity p) .head b := by
  cases p <;> funext d
  all_goals
    rcases d with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;> rfl

#print axioms stationTile_luIndex
#print axioms initial_lu_spell
end
end Tile.Construction.Probe.Lu
