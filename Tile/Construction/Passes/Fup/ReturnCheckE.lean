/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.RouteShift
public import Tile.Construction.Passes.Fup.TemplateTables
public import Tile.Construction.Passes.Fup.IdentityWalk
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Passes.Fup.IdentityWalk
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
# FUP return-route checks, parity `e` (BOARD P11)

The whole-inventory route check `rawRouteCheck` of every return piece at
parity `e`, all nine states (`Tile.Construction.Passes.Fup.RouteTables`, the source analysis
geometry): the prefix with blockers `(31,1,0)`, `(31,8,6)`; every segment (east and
west) with parent `(31,8,5)` and blocker `(-1,8,4)` (final) or `(-1,8,6)`
(nonfinal); the head with parent `(-1,8,5)`, up to and including its last
tile.  Pass `0` is proved from the generator (`Tile.Construction.Passes.Fup.TemplateTables`: the
typed route blocks of `Tile.Construction.Passes.Lift.Lift1RouteJ`, their face law, and the pinned
numbering; no receiver bucket is read; the walks are evaluated at the identity transition,
`Tile.Construction.Passes.Fup.IdentityWalk`, without the transition table); every other pass is pass
`0` with its rows shifted
(`Tile.Construction.Passes.Fup.RouteShift`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ReturnCheckE

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.RouteShift

private theorem idSegWalk_e_ff : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk false false
    false = true := by
  decide +kernel

private theorem segWalk_e_ff : Tile.Construction.Passes.Fup.TemplateTables.segWalkB false false
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_e_ff

private theorem idSegWalk_e_ft : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk false false
    true = true := by
  decide +kernel

private theorem segWalk_e_ft : Tile.Construction.Passes.Fup.TemplateTables.segWalkB false false
    true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_e_ft

private theorem idSegWalk_e_tf : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk false true
    false = true := by
  decide +kernel

private theorem segWalk_e_tf : Tile.Construction.Passes.Fup.TemplateTables.segWalkB false true
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_e_tf

private theorem idSegWalk_e_tt : Tile.Construction.Passes.Fup.IdentityWalk.idSegWalk false true
    true = true := by
  decide +kernel

private theorem segWalk_e_tt : Tile.Construction.Passes.Fup.TemplateTables.segWalkB false true
    true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.segWalkB_eq]
  exact idSegWalk_e_tt

private theorem segWalk_e (east final : Bool) : Tile.Construction.Passes.Fup.TemplateTables.segWalkB
    false east final = true := by
  cases east <;> cases final
  exacts [segWalk_e_ff, segWalk_e_ft, segWalk_e_tf, segWalk_e_tt]

private theorem idPrefixWalk_e : Tile.Construction.Passes.Fup.IdentityWalk.idPrefixWalk false =
    true := by
  decide +kernel

private theorem prefixWalk_e : Tile.Construction.Passes.Fup.TemplateTables.prefixWalkB false =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.prefixWalkB_eq]
  exact idPrefixWalk_e

private theorem idHeadWalk_e : Tile.Construction.Passes.Fup.IdentityWalk.idHeadWalk false =
    true := by
  decide +kernel

private theorem headWalk_e : Tile.Construction.Passes.Fup.TemplateTables.headWalkB false =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.headWalkB_eq]
  exact idHeadWalk_e

theorem seg_e (j : Fin 9) (east final : Bool) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable j false east ++ [segExit j false final]) = true := by
  rw [segTable_shift, segExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_seg j false east final)
    (Tile.Construction.Passes.Fup.TemplateTables.seg_route0 false east final (segWalk_e east final))

theorem prefix_e (j : Fin 9) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j false ++ [prefixExit j false]) = true := by
  rw [prefixTable_shift, prefixExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_prefix j false)
    (Tile.Construction.Passes.Fup.TemplateTables.prefix_route0 false prefixWalk_e)

theorem head_e (j : Fin 9) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable j false) = true := by
  rw [headTable_shift]
  exact rawRouteCheck_shift _ _ _ (shiftOK_headBody j false)
    (Tile.Construction.Passes.Fup.TemplateTables.head_route0 false headWalk_e)

end Tile.Construction.Passes.Fup.ReturnCheckE
