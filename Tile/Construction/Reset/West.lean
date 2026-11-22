/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.ResetData
public import Tile.Construction.Prefix.NativeSpell
public import Tile.Construction.FrameZero.Base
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
import all Mathlib.Data.Fintype.Defs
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
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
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

namespace Tile.Construction.Reset.West

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section
attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

/-- Only the actual generation-parity conversion. -/
def parityBit : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetWest_length (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetWest p).length = 30 := by
  cases p <;> rfl

/-- An occurrence in the ORIGINAL numeric piece; no new row table. -/
def westEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    Tile.Construction.Chain.Chain.Entry :=
  (Tile.Construction.Prefix.Q6serGen.resetWest p)[i.val]'(by
    rw [resetWest_length]
    exact i.isLt)

/-- The same occurrence index in the existing source path. -/
def westIndex (i : Fin 30) :
    Fin (Tile.Construction.Prefix.ProbeResetLN.points .west).length :=
  ⟨i.val, by
    simpa only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.points, List.length_map, List.length_range]
      using i.isLt⟩

def westRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .serial (parityBit p) .west (westIndex i)

/-- Decode and spell using the original numeric renderer. -/
noncomputable def renderEntry (e : Tile.Construction.Chain.Chain.Entry) : PhysicalMove 3 String :=
  ((Tile.Construction.Chain.Chain.dec e).1,
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Chain.Chain.dec e).2)

noncomputable abbrev rawWest (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    PhysicalTile 3 String :=
  (renderEntry (westEntry p i)).2

/-- Source geometry in the actual numeric column frame, translated by +31. -/
def sourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    PhysicalMove 3 String :=
  let q := (Tile.Construction.Prefix.ProbeResetLN.points .west)[(westIndex i).val]'
    (westIndex i).isLt
  (Position.translate (pos 31 0 0) (Tile.Construction.Chain.Chain.cellPos q),
    Tile.Construction.Prefix.ProbeResetLN.faces (westRole p i))

/-- Ordered enumeration of THIS thirty-entry piece only. -/
theorem resetWest_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetWest p = (List.finRange 30).map (westEntry p) := by
  cases p <;> rfl

theorem west_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    (renderEntry (westEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

/--
Exact six-face numeric-to-source identity. Only the fixed resetWest piece
is split: 30 occurrences, 2 parities, 6 faces. Neither stock membership
nor an automaton's state space is enumerated.
-/
theorem numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    rawWest p i = Tile.Construction.Prefix.ProbeResetLN.faces (westRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Whole-piece ordered correspondence, positions AND full physical tiles. -/
theorem numeric_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetWest p).map renderEntry =
      (List.finRange 30).map (sourceMove p) := by
  rw [resetWest_entries, List.map_map]
  apply congrArg (fun f : Fin 30 → PhysicalMove 3 String =>
    (List.finRange 30).map f)
  funext i
  exact Prod.ext (west_position p i) (numeric_spell p i)

/-! The requested Q6SER WorkingReset target is a different physical family. -/

#print axioms numeric_spell
#print axioms numeric_source_list

end
end Tile.Construction.Reset.West
