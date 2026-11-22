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

inductive mw17Literal_ThresholdLabeledPath {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState) :
    (Geometry.Position d × TileType d PortState) →
      List (Geometry.Position d × TileType d PortState) → Prop
  | nil (parent) : mw17Literal_ThresholdLabeledPath temperature law parent []
  | cons {parent child rest} :
      ThresholdRouteStep temperature law parent child →
        mw17Literal_ThresholdLabeledPath temperature law child rest →
          mw17Literal_ThresholdLabeledPath temperature law parent (child :: rest)

end
end Tile.ATAM

namespace MW17.Compatibility.Inductives.ThresholdLabeledPath
universe receipt_u0
open MW17.Compatibility
run_cmd assertLiteralInductiveMetadata ``Tile.ATAM.mw17Literal_ThresholdLabeledPath
            ``Tile.ATAM.ThresholdLabeledPath [`nil, `cons]

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.ThresholdLabeledPath.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_ThresholdLabeledPath.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_ThresholdLabeledPath with Tile.ATAM.ThresholdLabeledPath) :=
            rfl

theorem literal_nil_type :
    (literal_const_type% @Tile.ATAM.ThresholdLabeledPath.nil.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_ThresholdLabeledPath.nil.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_ThresholdLabeledPath with Tile.ATAM.ThresholdLabeledPath) :=
            rfl

theorem literal_cons_type :
    (literal_const_type% @Tile.ATAM.ThresholdLabeledPath.cons.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_ThresholdLabeledPath.cons.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_ThresholdLabeledPath with Tile.ATAM.ThresholdLabeledPath) :=
            rfl

theorem literal_recursor_type :
    (literal_const_type% @Tile.ATAM.ThresholdLabeledPath.rec.{receipt_u0}) =
      (literal_inductive_type% @Tile.ATAM.mw17Literal_ThresholdLabeledPath.rec.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_ThresholdLabeledPath with Tile.ATAM.ThresholdLabeledPath) :=
            rfl

theorem literal_iff {d : ℕ} {PortState : Type receipt_u0}
    (temperature : ℕ) (law : Tile.Model.InteractionLaw PortState)
    (parent : Tile.Geometry.Position d × Tile.ATAM.TileType d PortState)
    (rest : List (Tile.Geometry.Position d × Tile.ATAM.TileType d PortState)) :
    Tile.ATAM.mw17Literal_ThresholdLabeledPath temperature law parent rest ↔
      Tile.ATAM.ThresholdLabeledPath temperature law parent rest := by
  constructor
  · intro h
    induction h with
    | nil parent => exact .nil parent
    | @cons parent child rest step tail ih => exact .cons step ih
  · intro h
    induction h with
    | nil parent => exact .nil parent
    | @cons parent child rest step tail ih => exact .cons step ih

end MW17.Compatibility.Inductives.ThresholdLabeledPath

#print axioms MW17.Compatibility.Inductives.ThresholdLabeledPath.literal_carrier_type
#print axioms MW17.Compatibility.Inductives.ThresholdLabeledPath.literal_nil_type
#print axioms MW17.Compatibility.Inductives.ThresholdLabeledPath.literal_cons_type
#print axioms MW17.Compatibility.Inductives.ThresholdLabeledPath.literal_recursor_type
#print axioms MW17.Compatibility.Inductives.ThresholdLabeledPath.literal_iff
