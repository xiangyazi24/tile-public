/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Direction
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal 7b explicit finite-enumeration instances. The local registration
only permits comparison of the original default priority, then leaves scope.
Fresh bodies may not refer to their own native instance. -/
namespace MW17.Compatibility.Instances
open Lean Elab Command Meta

def assertFinitenessInstance (native fresh : Name) (binders : List BinderInfo) :
    CommandElabM Unit := do
  let state := instanceExtension.getState (← getEnv)
  let some n := state.instanceNames.find? native | throwError "native instance is not registered"
  let some f := state.instanceNames.find? fresh | throwError "literal instance is not registered"
  unless n.priority == 1000 && f.priority == n.priority do
    throwError "literal/native default instance priority differs"
  let .global := n.attrKind | throwError "native instance is not global"
  let .local := f.attrKind | throwError "comparison instance escaped local scope"
  let .defnInfo ni ← getConstInfo native | throwError "expected native instance definition"
  let .defnInfo fi ← getConstInfo fresh | throwError "expected literal instance definition"
  unless ni.levelParams.isEmpty && fi.levelParams.isEmpty && ni.safety == .safe &&
      fi.safety == .safe do
    throwError "instance universe arity or safety differs"
  let rec spine : Expr → List BinderInfo
    | .forallE _ _ b bi => bi :: spine b
    | _ => []
  unless spine ni.type == binders && spine fi.type == binders do
    throwError "instance binder inventory differs"
  if (fi.value.find? (·.isConstOf native)).isSome then
    throwError "literal instance captured its native instance"
  logInfo m!"LITERAL_INSTANCE_METADATA {native}: priority={n.priority}; no native-own capture"
end MW17.Compatibility.Instances

namespace Tile.Geometry.AxisSign
section
local instance mw17Literal_instFintype : Fintype AxisSign where
  elems := {negative, positive}
  complete s := by cases s <;> simp

run_cmd _root_.MW17.Compatibility.Instances.assertFinitenessInstance
            ``Tile.Geometry.AxisSign.instFintype ``Tile.Geometry.AxisSign.mw17Literal_instFintype []

theorem mw17Literal_instFintype_type :
    (literal_const_type% @Tile.Geometry.AxisSign.instFintype) =
      (literal_const_type% @mw17Literal_instFintype) := rfl

theorem mw17Literal_instFintype_value :
    @Tile.Geometry.AxisSign.instFintype = @mw17Literal_instFintype := rfl
end
end Tile.Geometry.AxisSign

namespace Tile.Geometry.Direction
section
local instance mw17Literal_instFintype {d : ℕ} : Fintype (Direction d) :=
  Fintype.ofEquiv (Fin d × AxisSign) equivProd.symm

run_cmd _root_.MW17.Compatibility.Instances.assertFinitenessInstance
            ``Tile.Geometry.Direction.instFintype ``Tile.Geometry.Direction.mw17Literal_instFintype
            [.implicit]

theorem mw17Literal_instFintype_type :
    (literal_const_type% @Tile.Geometry.Direction.instFintype) =
      (literal_const_type% @mw17Literal_instFintype) := rfl

theorem mw17Literal_instFintype_value :
    @Tile.Geometry.Direction.instFintype = @mw17Literal_instFintype := rfl
end
end Tile.Geometry.Direction

#print axioms Tile.Geometry.AxisSign.mw17Literal_instFintype_type
#print axioms Tile.Geometry.AxisSign.mw17Literal_instFintype_value
#print axioms Tile.Geometry.Direction.mw17Literal_instFintype_type
#print axioms Tile.Geometry.Direction.mw17Literal_instFintype_value
