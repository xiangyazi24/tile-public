/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupRouteShift
public import Tile.Section4.Round3.PassDriverFupGen
public import Tile.Section4.Round3.PassDriverFupReturnCheckE
public import Tile.Section4.Round3.PassDriverFupReturnCheckO
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Data.Bool
import all Init.Data.Repr
import all Init.Prelude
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
import all Init.Data.Array.Basic
import all Init.Data.Cast
import all Init.Data.Array.DecidableEq
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core

@[expose] public section


/-!
# FUP head-to-next-launch checks (BOARD P11)

The whole-inventory route check of every pass's full head followed by the
next pass's first launch (`PassDriverFupSeamTables.nextLU`), with the head's
parent `(-1,8,5)` as blocker, for the eight states with a next pass and both
parities.  This is where the corrected generator (`relabel_route` now sets the
last head tile's `zp` to the next pass's launch label, as `lift.keyed_route`
does) is used: the last head tile's `zp` face has exactly the next launch
tile as receiver.  Pass `0` is proved from the generator
(`PassDriverFupGen.handoff_route0`: the head's walk, and the receiver of its last face from
the pass relabelling and the pinned numbering; no receiver bucket is read); the passes
`1..7` are pass `0` with their rows shifted (`PassDriverFupRouteShift`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupHandoffCheck

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteTables
open Tile.Section4.Round3.PassDriverFupSeamTables
open Tile.Section4.Round3.PassDriverFupRouteShift

private theorem handoffFacts : ∀ p : Bool, PassDriverFupGen.handoffB p = true := by
  decide +kernel

private theorem head0 (p : Bool) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable 0 p) = true := by
  cases p
  · exact PassDriverFupReturnCheckE.head_e 0
  · exact PassDriverFupReturnCheckO.head_o 0

/-- **The head hands off to the next pass's launch**, every state with a next
pass, both parities. -/
theorem handoff_check (j : Fin 9) (p : Bool) (hj : j.val < 8) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable j p ++ [nextLU j p]) = true := by
  rw [headTable_shift, nextLU_shift j p hj]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_head j p hj)
    (PassDriverFupGen.handoff_route0 p (handoffFacts p) (head0 p))

end Tile.Section4.Round3.PassDriverFupHandoffCheck
