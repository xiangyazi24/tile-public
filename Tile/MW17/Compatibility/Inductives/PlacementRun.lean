/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun
import Tile.MW17.Compatibility.InductiveSchemas

set_option autoImplicit false

/-! Literal 7b72466 recursive Prop family; dependencies remain gated. -/
namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

inductive mw17Literal_PlacementRun (S : System d Label) :
    S.State → List S.Placement → S.State → Prop
  | nil (state : S.State) : mw17Literal_PlacementRun S state [] state
  | cons {before finish : S.State} {placement : S.Placement}
      {rest : List S.Placement}
      (enabled : S.CanAttach before placement.position placement.tile)
      (tail : mw17Literal_PlacementRun S
        (S.attachState before placement.position placement.tile enabled)
        rest finish) :
      mw17Literal_PlacementRun S before (placement :: rest) finish

end
end Tile.ATAM.System

namespace MW17.Compatibility.Inductives.PlacementRun
universe receipt_u0
open MW17.Compatibility
run_cmd assertLiteralInductiveMetadata ``Tile.ATAM.System.mw17Literal_PlacementRun
            ``Tile.ATAM.System.PlacementRun [`nil, `cons]

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.System.PlacementRun.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.System.mw17Literal_PlacementRun.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_PlacementRun with Tile.ATAM.System.PlacementRun) :=
            rfl

theorem literal_nil_type :
    (literal_const_type% @Tile.ATAM.System.PlacementRun.nil.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.System.mw17Literal_PlacementRun.nil.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_PlacementRun with Tile.ATAM.System.PlacementRun) :=
            rfl

theorem literal_cons_type :
    (literal_const_type% @Tile.ATAM.System.PlacementRun.cons.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.System.mw17Literal_PlacementRun.cons.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_PlacementRun with Tile.ATAM.System.PlacementRun) :=
            rfl

theorem literal_recursor_type :
    (literal_const_type% @Tile.ATAM.System.PlacementRun.rec.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.System.mw17Literal_PlacementRun.rec.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_PlacementRun with Tile.ATAM.System.PlacementRun) :=
            rfl

theorem literal_iff {d : ℕ} {Label : Type receipt_u0} [DecidableEq Label]
    (S : Tile.ATAM.System d Label) (before : S.State)
    (placements : List S.Placement) (after : S.State) :
    Tile.ATAM.System.mw17Literal_PlacementRun S before placements after ↔
      Tile.ATAM.System.PlacementRun S before placements after := by
  constructor
  · intro h
    induction h with
    | nil state => exact .nil state
    | @cons before finish placement rest enabled tail ih => exact .cons enabled ih
  · intro h
    induction h with
    | nil state => exact .nil state
    | @cons before finish placement rest enabled tail ih => exact .cons enabled ih

end MW17.Compatibility.Inductives.PlacementRun

#print axioms MW17.Compatibility.Inductives.PlacementRun.literal_carrier_type
#print axioms MW17.Compatibility.Inductives.PlacementRun.literal_nil_type
#print axioms MW17.Compatibility.Inductives.PlacementRun.literal_cons_type
#print axioms MW17.Compatibility.Inductives.PlacementRun.literal_recursor_type
#print axioms MW17.Compatibility.Inductives.PlacementRun.literal_iff
