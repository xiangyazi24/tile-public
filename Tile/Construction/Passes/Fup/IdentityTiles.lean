/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.TypedFamily
import all Tile.Construction.Passes.Fup.TypedFamily

@[expose] public section

/-!
# The FUP pass-`0` labels at the identity transition

A FUP station is the LIFT_1 station of the copy driver's state `idS`, an identity transition: on
either read bit it stays in `idS` and writes the bit it read
(`Tile.Construction.Passes.Lift.CopyFamily.identity_step`, `identity_written`).  The pass-`0` labels
`stL`, `rtL` are `Tile.Construction.Passes.Lift.Lift1J.tag` in the context `(p, idS, b)`, which
looks the successor state up in the LIFT_1 transition table.  Here the successor is named by the
identity law instead: `stationLab p b` and `routeLab p` are `tag'` with successor `idS`, and the
tile pieces built from them (`idStationTiles`, `idRouteTiles`) are the pieces of
`Tile.Construction.Passes.Fup.TypedFamily` read without the transition table.  `stL_eq`, `rtL_eq`,
`stationTiles_eq` and `routeTiles_eq` identify them with the installed labels and pieces, from the
identity law alone.

Every station label carries the state `idS` (`stationLab_state`, `routeLab_state`): a
transition-private label is `prv p idS b l`, and a state-scoped label is scoped by `idS`.
-/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lft1Control (step written)
open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)
open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

/-- The identity transition stays in `idS` on either read bit. -/
theorem step_idS (b : Bool) : step idS b = idS :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_step b

/-- The identity transition writes the bit it reads. -/
theorem written_idS (b : Bool) : written idS b = b :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_written b

/-- A station label of the context `(p, idS, b)`, its successor state named by the identity law. -/
def stationLab (p : Parity) (b : Bool) (l : LL) : FLab := .inl (tag' p idS b idS l)

/-- A route label of parity `p` (the route's `reset-start` is the station's `reset`). -/
def routeLab (p : Parity) (l : LR) : FLab :=
  if l = .resetStart then .inl (tag' p idS false idS .reset) else .inr (tagR p .D l)

theorem stL_eq (p : Parity) (b : Bool) : stL p b = stationLab p b := by
  funext l
  change Sum.inl (tag' p idS b (step idS b) l) = Sum.inl (tag' p idS b idS l)
  rw [step_idS]

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

/-- Station `b` of parity `p` (positions dropped), labelled by `stationLab`. -/
def idStationTiles (p : Parity) (b : Bool) : List (PhysicalTile 3 FLab) :=
  (stationL p b b).map fun m => relabel (stationLab p b) m.2

/-- The distinct route tiles of parity `p`, labelled by `routeLab`. -/
def idRouteTiles (p : Parity) : List (PhysicalTile 3 FLab) :=
  (TR ++ LoR true ++ WR ++ LoR false ++ HR).map fun m => relabel (routeLab p) m.2

theorem stationTiles_eq (p : Parity) (b : Bool) : stationTiles p b = idStationTiles p b := by
  unfold stationTiles idStationTiles
  rw [stL_eq]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

/-! ## Every label carries the state `idS` -/

/-- A label whose state is `idS`: a transition-private label `prv p idS b l`, or a state-scoped
label. -/
def IdState : FLab → Prop
  | .inl (.prv _ s _ _) => s = idS
  | _ => True

theorem stationLab_state (p : Parity) (b : Bool) (l : LL) : IdState (stationLab p b l) := by
  cases l <;> first | exact True.intro | exact Eq.refl idS

theorem routeLab_state (p : Parity) (l : LR) : IdState (routeLab p l) := by
  unfold routeLab
  split
  · exact True.intro
  · exact True.intro

end Tile.Construction.Passes.Fup.IdentityTiles
