/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Replay
import Tile.MW17.Compatibility.InductiveSchemas

set_option autoImplicit false

/-! Literal 7b72466 recursive Prop family; dependencies remain gated. -/
namespace Tile.ATAM
section

inductive mw17Literal_PositiveLabeledPath {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) :
    (Geometry.Position d × TileType d PortState) →
      List (Geometry.Position d × TileType d PortState) → Prop
  | nil (parent) : mw17Literal_PositiveLabeledPath law parent []
  | cons {parent child rest} :
      PositiveRouteStep law parent child →
      mw17Literal_PositiveLabeledPath law child rest →
          mw17Literal_PositiveLabeledPath law parent (child :: rest)

end
end Tile.ATAM

namespace MW17.Compatibility.Inductives.PositiveLabeledPath
universe receipt_u0
open MW17.Compatibility
run_cmd assertLiteralInductiveMetadata ``Tile.ATAM.mw17Literal_PositiveLabeledPath
            ``Tile.ATAM.PositiveLabeledPath [`nil, `cons]

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.PositiveLabeledPath.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_PositiveLabeledPath.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_PositiveLabeledPath with Tile.ATAM.PositiveLabeledPath) :=
            rfl

theorem literal_nil_type :
    (literal_const_type% @Tile.ATAM.PositiveLabeledPath.nil.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_PositiveLabeledPath.nil.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_PositiveLabeledPath with Tile.ATAM.PositiveLabeledPath) :=
            rfl

theorem literal_cons_type :
    (literal_const_type% @Tile.ATAM.PositiveLabeledPath.cons.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_PositiveLabeledPath.cons.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_PositiveLabeledPath with Tile.ATAM.PositiveLabeledPath) :=
            rfl

theorem literal_recursor_type :
    (literal_const_type% @Tile.ATAM.PositiveLabeledPath.rec.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_PositiveLabeledPath.rec.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_PositiveLabeledPath with Tile.ATAM.PositiveLabeledPath) :=
            rfl

theorem literal_iff {d : ℕ} {PortState : Type receipt_u0}
    (law : Tile.Model.InteractionLaw PortState)
    (parent : Tile.Geometry.Position d × Tile.ATAM.TileType d PortState)
    (rest : List (Tile.Geometry.Position d × Tile.ATAM.TileType d PortState)) :
    Tile.ATAM.mw17Literal_PositiveLabeledPath law parent rest ↔
      Tile.ATAM.PositiveLabeledPath law parent rest := by
  constructor
  · intro h
    induction h with
    | nil parent => exact .nil parent
    | @cons parent child rest step tail ih => exact .cons step ih
  · intro h
    induction h with
    | nil parent => exact .nil parent
    | @cons parent child rest step tail ih => exact .cons step ih

end MW17.Compatibility.Inductives.PositiveLabeledPath

#print axioms MW17.Compatibility.Inductives.PositiveLabeledPath.literal_carrier_type
#print axioms MW17.Compatibility.Inductives.PositiveLabeledPath.literal_nil_type
#print axioms MW17.Compatibility.Inductives.PositiveLabeledPath.literal_cons_type
#print axioms MW17.Compatibility.Inductives.PositiveLabeledPath.literal_recursor_type
#print axioms MW17.Compatibility.Inductives.PositiveLabeledPath.literal_iff
