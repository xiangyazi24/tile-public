/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.WorkingReset
public import Tile.Construction.Prefix.OddFamily

@[expose] public section


/-!
# Odd Q6SER reset-entry exclusions

The final station's RouteOK obligation in `Tile.Construction.Prefix.PrefixReader` needs its
working-reset head to be the unique receiver of the public reset-entry
wire. `WorkingReset` settles reset and periodic return. This module excludes
the actual odd BACKWRITE component by its three source label forms, then
extends the concrete joint fibre. Other odd-stock components remain separate.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ResetReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Index
open Tile.Construction.Prefix.PrefixStructuralReader (Label GuidePort)
open Tile.Construction.Prefix.Backwrite
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Prefix.WorkingReset (resetEntry headTile)
open Tile.Construction.Prefix.Return (ym)

/-! ## Tail-station marker summand

The marker is the source `marker` term added by `odd.inventory` precisely
when the current state has tail class. The index retains that condition;
no unreachable arbitrary successor-state stock is substituted for it.
-/

/-! ## Directional fork exclusion

The actual station fork intentionally publishes reset entry on `yp` when
its successor is done. Only `ym`, the receiving face in the reset-head
clause, is excluded here. The source fork and its output remain unchanged.
-/

/-! ## Patched station guides

Each actual station contributes the 63 source guide roles after
`firstGuideTile` applies its tail/trigger entrance repair. The source
conditionals are retained, including the BACKWRITE-resume branch.
-/

abbrev GuideRole := (Tile.Construction.Prefix.State.State × Bool) × Fin 63

/-- The source guide role after the station's exact entrance repair. -/
def patchedGuideRoleTile (r : GuideRole) : PhysicalTile 3 Label :=
  let q := Tile.Construction.Prefix.Guide.thisPoint r.2
  Tile.Construction.Prefix.Station.firstGuideTile true r.1.1 r.1.2
    (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2)
    (Tile.Construction.Prefix.Guide.guideTile true
      (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).2 r.2)

/-! ## Odd tail double-store summand

The odd source installs `doublePiece` only in tail-classified stations.
Its 30 roles are the repaired odd route, distinct from the even 28-cell
source. The construction below preserves both that index and tail condition.
-/

/-! ## Odd reader roles

These are the eight source reader roles, with odd parity fixed. Tail
wrapping is applied exactly as in `readerTile`: the LU `zm` input is
excluded from wrapping. No even entry-route claim is needed here.
-/

/-! ## Odd patched LO singleton

The odd LO tail has one role per state/input. Its source position is passed
through northShift before nativeLoTile applies the tail/trigger patch.
North labels, wrapping, and the three patch-label classes are separated below.
-/

/-- The actual odd singleton LO tile after its source position shift and
station patch, with no replacement of the source conditionals. -/
def oddLoRoleTile (sb : Tile.Construction.Prefix.State.State × Bool) : PhysicalTile 3 Label :=
  let next := (Tile.Construction.Prefix.Transition.step sb.1 sb.2).2
  let y := Tile.Construction.Prefix.Store.sourceStoreY
      (Tile.Construction.Prefix.Transition.step sb.1 sb.2).1
  Tile.Construction.Prefix.Station.nativeLoTile true sb.1 sb.2
    (Tile.Construction.Prefix.StationShift.northShift y (Tile.Checker.TreeStock.pos 7 1 0))
    (Tile.Construction.Prefix.Store.tile2 Tile.Checker.TreeStock.xm (.north (.lo true next 0))
      Tile.Checker.TreeStock.zp (.north (.lo true next 3)))

/-! ## Actual shifted odd returns

Normal roles are source return-path indices; bridge roles additionally carry
the exact crossesDown=true condition that inserts them. Both are passed
through nativeReturnTile at their actual shifted positions. Store roles
are not part of this construction.
-/

abbrev ReturnPathRole := (sb : Tile.Construction.Prefix.State.State × Bool) ×
  Fin (Tile.Construction.Prefix.NativeReturn.returnPoints true
    (Tile.Construction.Prefix.Transition.step sb.1 sb.2).1).length
abbrev ReturnBridgeRole := { r : ReturnPathRole //
  Tile.Construction.Prefix.StationShift.crossesDown true
    (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).1 r.2 = true }
abbrev ShiftedReturnRole := ReturnPathRole ⊕ ReturnBridgeRole

def returnRoleInput : ShiftedReturnRole → Tile.Construction.Prefix.State.State × Bool
  | .inl r => r.1
  | .inr r => r.val.1

/-- Exact translated-path or conditionally inserted bridge source cell. -/
def shiftedReturnRoleCell : ShiftedReturnRole → Position 3 × PhysicalTile 3 Label
  | .inl r =>
      let w := (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).1
      let q := Tile.Construction.Prefix.NativeReturn.returnPoint true w r.2
      (Tile.Construction.Prefix.StationShift.northShift (Tile.Construction.Prefix.Store.sourceStoreY
          w)
        (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2),
       Tile.Construction.Prefix.StationShift.shiftedReturnTile true r.1.1 r.1.2 r.2)
  | .inr r => Tile.Construction.Prefix.StationShift.returnBridge true r.val.1.1 r.val.1.2

/-- Every role is present in shiftedReturnPiece; bridge roles retain the
source predicate instead of installing an unconditional extra bridge. -/
theorem shiftedReturnRole_mem (r : ShiftedReturnRole) :
    shiftedReturnRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedReturnPiece true
      (returnRoleInput r).1 (returnRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨r.2, by exact List.mem_finRange r.2, ?_⟩
      change shiftedReturnRoleCell (.inl r) ∈ _
      split_ifs <;> simp [shiftedReturnRoleCell, returnRoleInput]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨r.val.2, by exact List.mem_finRange r.val.2, ?_⟩
      simp only [returnRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr rfl

/-- The source role after its actual tail return patch. -/
def shiftedReturnRoleTile (r : ShiftedReturnRole) : PhysicalTile 3 Label :=
  Tile.Construction.Prefix.Station.nativeReturnTile true (returnRoleInput r).1 (returnRoleInput r).2
    (shiftedReturnRoleCell r).1 (shiftedReturnRoleCell r).2

/-! ## Actual shifted odd stores

The source grammar has four initial roles, a dependent north-run, and six
odd terminal roles. A separate bridge role carries exactly the source
position predicate. The shift and tail patch are applied without changing
those constructors. Reverse coverage is a separate theorem layer.
-/

set_option backward.isDefEq.respectTransparency false in
inductive StoreInitialRole where
  | start | second | bridgeStart | northCorner
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive StoreTerminalRole where
  | topDrop | lowerTurn | eastZero | eastOne | eastDrop | returnPort
  deriving DecidableEq, Fintype

def storeTerminalIndex : StoreTerminalRole → Fin 6
  | .topDrop => 0 | .lowerTurn => 1 | .eastZero => 2
  | .eastOne => 3 | .eastDrop => 4 | .returnPort => 5

abbrev StoreAtom (sb : Tile.Construction.Prefix.State.State × Bool) := StoreInitialRole ⊕
  (Fin (Tile.Construction.Prefix.Store.northRunCount sb.2
    (Tile.Construction.Prefix.Transition.step sb.1 sb.2).1) ⊕ StoreTerminalRole)
abbrev StorePathRole := (sb : Tile.Construction.Prefix.State.State × Bool) × StoreAtom sb

/-- The four source initial cells, retaining their original constructors. -/
def storeInitialCell (sb : Tile.Construction.Prefix.State.State × Bool) :
    StoreInitialRole → Position 3 × PhysicalTile 3 Label
  | .start => (Tile.Checker.TreeStock.pos 0 (Tile.Construction.Prefix.Store.sourceStartY sb.2) 0,
      Tile.Construction.Prefix.Store.startTile true sb.1 sb.2)
  | .second => (Tile.Checker.TreeStock.pos (-1) (Tile.Construction.Prefix.Store.sourceStartY sb.2)
                  0,
      Tile.Construction.Prefix.Store.startSecondTile true sb.1 sb.2)
  | .bridgeStart => (Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
      (Tile.Construction.Prefix.Store.sourceStartY sb.2) 1,
          Tile.Construction.Prefix.Store.bridgeStartTile true sb.1 sb.2)
  | .northCorner => (Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
      (Tile.Construction.Prefix.Store.sourceStartY sb.2) 2,
          Tile.Construction.Prefix.Store.northCornerTile true sb.1 sb.2)

/-- A terminal role selects one of the six source terminal constructors. -/
def storeTerminalCell (sb : Tile.Construction.Prefix.State.State × Bool) (r : StoreTerminalRole) :
    Position 3 × PhysicalTile 3 Label :=
  (Tile.Construction.Prefix.Store.oddTerminal true sb.1 sb.2)[(storeTerminalIndex r).val]'(by
    simpa [Tile.Construction.Prefix.Store.oddTerminal] using (storeTerminalIndex r).isLt)

/-- The raw source store cell selected by its semantic constructor. -/
def rawStoreRoleCell (r : StorePathRole) : Position 3 × PhysicalTile 3 Label :=
  match r.2 with
  | .inl a => storeInitialCell r.1 a
  | .inr (.inl i) =>
      (Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
        (Tile.Construction.Prefix.Store.sourceStartY r.1.2 + 1 + (i.val : Int)) 2,
       Tile.Construction.Prefix.Store.northRunTile true r.1.1 r.1.2 i)
  | .inr (.inr a) => storeTerminalCell r.1 a

/-- Each constructor is a real rawStorePiece role, before any shift. -/
theorem rawStoreRole_mem (r : StorePathRole) :
    rawStoreRoleCell r ∈ Tile.Construction.Prefix.Store.rawStorePiece true r.1.1 r.1.2 := by
  obtain ⟨sb,a⟩ := r
  cases a with
  | inl a =>
      cases a <;> simp [Tile.Construction.Prefix.Store.rawStorePiece, rawStoreRoleCell,
          storeInitialCell]
  | inr a =>
      cases a with
      | inl i =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, by simp, rfl⟩
      | inr a =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_right
          exact List.getElem_mem (storeTerminalIndex a).isLt

abbrev StoreBridgeRole := { r : StorePathRole //
  (rawStoreRoleCell r).1 = Tile.Checker.TreeStock.pos (Tile.Construction.Prefix.Store.storeX true)
    (Tile.Construction.Prefix.Store.sourceStoreY (Tile.Construction.Prefix.Transition.step r.1.1
        r.1.2).1) 2 }
abbrev ShiftedStoreRole := StorePathRole ⊕ StoreBridgeRole

def storeRoleInput : ShiftedStoreRole → Tile.Construction.Prefix.State.State × Bool
  | .inl r => r.1
  | .inr r => r.val.1

/-- The exact shifted cell or source-enabled store bridge. -/
def shiftedStoreRoleCell : ShiftedStoreRole → Position 3 × PhysicalTile 3 Label
  | .inl r =>
      let y := Tile.Construction.Prefix.Store.sourceStoreY
          (Tile.Construction.Prefix.Transition.step r.1.1 r.1.2).1
      (Tile.Construction.Prefix.StationShift.northShift y (rawStoreRoleCell r).1,
       Tile.Construction.Prefix.StationShift.shiftedStoreTile true r.1.1 r.1.2
         (rawStoreRoleCell r).1 (rawStoreRoleCell r).2)
  | .inr r => Tile.Construction.Prefix.StationShift.storeBridge true r.val.1.1 r.val.1.2

/-- Source membership preserves the store bridge insertion predicate. -/
theorem shiftedStoreRole_mem (r : ShiftedStoreRole) :
    shiftedStoreRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedStorePiece true
      (storeRoleInput r).1 (storeRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r, rawStoreRole_mem r, ?_⟩
      cases hc : rawStoreRoleCell r with
      | mk q t =>
          dsimp only
          split_ifs <;> simp [shiftedStoreRoleCell, storeRoleInput, hc]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r.val, rawStoreRole_mem r.val, ?_⟩
      simp only [storeRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl rfl

end Tile.Construction.Prefix.ResetReceivers

#print axioms Tile.Construction.Prefix.ResetReceivers.shiftedReturnRole_mem

#print axioms Tile.Construction.Prefix.ResetReceivers.rawStoreRole_mem

#print axioms Tile.Construction.Prefix.ResetReceivers.shiftedStoreRole_mem
