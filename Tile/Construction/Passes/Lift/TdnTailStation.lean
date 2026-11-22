/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.StructJ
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
import all Init.Data.List.Attach
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.Fin.VecNotation
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Init.Data.List.FinRange
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.List.Monad
import all Init.GetElem

@[expose] public section


/-!
# Ordered station geometry for the actual TDN tail

The old tail carrier takes positions from the generated TDN tables, whereas
`LegDU` runs the structural TDN driver.  Only their ordered positions must
agree: the paint will obtain its tiles from the structural family directly.
The four local geometry cases here are independent of the pass number and
of all stock labels.  No run or schedule equality is assumed.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailStation


/-- The structural station follows precisely the old table's ordered cells.
The two Boolean parameters choose local geometry, not a stock or control
state census.  This is the local bridge for an arbitrary-word pass. -/
theorem station_cells (p b : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.stationCells p b := by
  cases p <;> cases b <;> decide +kernel

end Tile.Construction.Passes.Lift.TdnTailStation

#print axioms Tile.Construction.Passes.Lift.TdnTailStation.station_cells
