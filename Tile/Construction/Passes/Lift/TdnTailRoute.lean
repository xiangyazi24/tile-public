/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.RouteJ
public import Tile.Construction.Passes.Tdn.KCells
public import Mathlib.Tactic.Ring
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Tile.Checker.FiniteSeedCertificate
public import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Prelude
import all Init.Data.Int.Basic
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
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.Data.Cast
import all Mathlib.Data.Fin.VecNotation
import all Init.Data.Fin.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core

@[expose] public section


/-!
# Ordered source blocks of the TDN route

The four old table blocks carry labels indexed by pass and parity.  Their
positions agree with the structural producer's tail, lower/west segment,
and head.  These local geometry identities feed the arbitrary-length
route recursion, without enumerating a stock or a control-state space.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailRoute


/-- The legacy prefix includes precisely the typed tail and its fork. -/
theorem prefix_cells (p : Bool) :
    Tile.Construction.Passes.Tdn.RouteJ.TR.map (fun m =>
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.prefixCells p := by
  cases p <;> decide

/-- A legacy return segment is the typed lower path followed by the west
chain and fork, in the same order. -/
theorem segment_cells (p first : Bool) :
    (Tile.Construction.Passes.Tdn.RouteJ.LoR first ++ Tile.Construction.Passes.Tdn.RouteJ.WR).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.segCells p first := by
  cases p <;> cases first <;> decide

/-- Both head lists include the final gate but exclude the next LU. -/
theorem head_cells (p : Bool) :
    Tile.Construction.Passes.Tdn.RouteJ.HR.map (fun m =>
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.headCells p := by
  cases p <;> decide

end Tile.Construction.Passes.Lift.TdnTailRoute

#print axioms Tile.Construction.Passes.Lift.TdnTailRoute.prefix_cells
#print axioms Tile.Construction.Passes.Lift.TdnTailRoute.segment_cells
#print axioms Tile.Construction.Passes.Lift.TdnTailRoute.head_cells
