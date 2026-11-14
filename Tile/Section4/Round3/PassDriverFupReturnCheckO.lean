/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupRouteShift
public import Tile.Section4.Round3.PassDriverFupGen
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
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
import all Init.Data.Bool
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
# FUP return-route checks, parity `o` (BOARD P11)

The whole-inventory route check `rawRouteCheck` of every return piece at
parity `o`, all nine states (`PassDriverFupRouteTables`, the source analysis geometry):
the prefix with blockers `(31,1,0)`, `(31,8,6)`; every segment (east and
west) with parent `(31,8,5)` and blocker `(-1,8,4)` (final) or `(-1,8,6)`
(nonfinal); the head with parent `(-1,8,5)`, up to and including its last
tile.  Pass `0` is proved from the generator (`PassDriverFupGen`: the typed
route blocks of `R5Lift1RouteJ`, their face law, and the pinned numbering; no receiver
bucket is read); every other pass is pass `0` with its rows shifted
(`PassDriverFupRouteShift`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupReturnCheckO

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteTables
open Tile.Section4.Round3.PassDriverFupRouteShift

private theorem segWalk_o_ff : PassDriverFupGen.segWalkB true false false = true := by
  decide +kernel

private theorem segWalk_o_ft : PassDriverFupGen.segWalkB true false true = true := by
  decide +kernel

private theorem segWalk_o_tf : PassDriverFupGen.segWalkB true true false = true := by
  decide +kernel

private theorem segWalk_o_tt : PassDriverFupGen.segWalkB true true true = true := by
  decide +kernel

private theorem segWalk_o (east final : Bool) : PassDriverFupGen.segWalkB true east final = true := by
  cases east <;> cases final
  exacts [segWalk_o_ff, segWalk_o_ft, segWalk_o_tf, segWalk_o_tt]

private theorem prefixWalk_o : PassDriverFupGen.prefixWalkB true = true := by
  decide +kernel

private theorem headWalk_o : PassDriverFupGen.headWalkB true = true := by
  decide +kernel

theorem seg_o (j : Fin 9) (east final : Bool) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable j true east ++ [segExit j true final]) = true := by
  rw [segTable_shift, segExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_seg j true east final)
    (PassDriverFupGen.seg_route0 true east final (segWalk_o east final))

theorem prefix_o (j : Fin 9) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j true ++ [prefixExit j true]) = true := by
  rw [prefixTable_shift, prefixExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_prefix j true)
    (PassDriverFupGen.prefix_route0 true prefixWalk_o)

theorem head_o (j : Fin 9) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable j true) = true := by
  rw [headTable_shift]
  exact rawRouteCheck_shift _ _ _ (shiftOK_headBody j true)
    (PassDriverFupGen.head_route0 true headWalk_o)

end Tile.Section4.Round3.PassDriverFupReturnCheckO
