/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Schema
import Tile.MW17.Compatibility.AxisSign
import Tile.Geometry.Direction

set_option autoImplicit false

/-! Literal 7b72466 Direction header/fields: d : Nat; axis : Fin d;
sign : AxisSign; no parents/defaults. AxisSign's literal enum gate is accepted. -/
namespace MW17.Compatibility

run_cmd assertLiteralRecordSchema ``Tile.Geometry.Direction 0 [.default] [`axis, `sign] [[], []]

theorem direction_carrier_type :
    (literal_const_type% @Tile.Geometry.Direction) = ((d : ℕ) → Type) := rfl

theorem direction_constructor_type :
    (literal_const_type% @Tile.Geometry.Direction.mk) =
      ({d : ℕ} → Fin d → Tile.Geometry.AxisSign → Tile.Geometry.Direction d) := rfl

theorem direction_axis_type :
    (literal_const_type% @Tile.Geometry.Direction.axis) =
      ({d : ℕ} → Tile.Geometry.Direction d → Fin d) := rfl

theorem direction_sign_type :
    (literal_const_type% @Tile.Geometry.Direction.sign) =
      ({d : ℕ} → Tile.Geometry.Direction d → Tile.Geometry.AxisSign) := rfl

theorem direction_axis_beta {d : ℕ} (axis : Fin d) (sign : Tile.Geometry.AxisSign) :
    (Tile.Geometry.Direction.mk axis sign).axis = axis := rfl

theorem direction_sign_beta {d : ℕ} (axis : Fin d) (sign : Tile.Geometry.AxisSign) :
    (Tile.Geometry.Direction.mk axis sign).sign = sign := rfl

theorem direction_eta {d : ℕ} (e : Tile.Geometry.Direction d) :
    Tile.Geometry.Direction.mk e.axis e.sign = e := by cases e; rfl
end MW17.Compatibility

#print axioms MW17.Compatibility.direction_carrier_type
#print axioms MW17.Compatibility.direction_constructor_type
#print axioms MW17.Compatibility.direction_axis_type
#print axioms MW17.Compatibility.direction_sign_type
#print axioms MW17.Compatibility.direction_axis_beta
#print axioms MW17.Compatibility.direction_sign_beta
#print axioms MW17.Compatibility.direction_eta
