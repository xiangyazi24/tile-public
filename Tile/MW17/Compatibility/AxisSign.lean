/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Placement
import Tile.Geometry.Direction

set_option autoImplicit false

/-! The literal two-constructor frozen AxisSign declaration (7b72466), with a
fresh carrier name. Constructor names and order are preserved in the explicit
bijection; the native constructor and eliminator schemas are checked separately. -/
namespace MW17.Compatibility
open Lean Elab Command

inductive FrozenAxisSign where
  | negative
  | positive
  deriving DecidableEq, Repr

run_cmd do
  let n := ``Tile.Geometry.AxisSign
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | throwError "missing AxisSign"
  unless i.levelParams.isEmpty && i.numParams == 0 && i.numIndices == 0 &&
      i.all == [n] && i.numNested == 0 && !i.isRec && !i.isReflexive && !i.isUnsafe &&
      i.ctors == [n ++ `negative, n ++ `positive] do
    throwError "frozen AxisSign carrier/constructor metadata differs"
  for ctor in i.ctors do
    let some (.ctorInfo c) := env.find? ctor | throwError "missing constructor"
    unless c.levelParams.isEmpty && c.numParams == 0 && c.numFields == 0 && !c.isUnsafe do
      throwError "frozen AxisSign constructor metadata differs"
  let some (.recInfo r) := env.find? (n ++ `rec) | throwError "missing eliminator"
  unless r.levelParams.length == 1 && r.numParams == 0 && r.numIndices == 0 &&
      r.numMotives == 1 && r.numMinors == 2 && r.rules.map (·.ctor) == i.ctors do
    throwError "frozen AxisSign recursor metadata differs"

universe w

theorem axisSign_carrier_type :
    (literal_const_type% @Tile.Geometry.AxisSign) = Type := rfl

theorem axisSign_negative_type :
    (literal_const_type% @Tile.Geometry.AxisSign.negative) = Tile.Geometry.AxisSign := rfl

theorem axisSign_positive_type :
    (literal_const_type% @Tile.Geometry.AxisSign.positive) = Tile.Geometry.AxisSign := rfl

theorem axisSign_recursor_type :
    (literal_const_type% @Tile.Geometry.AxisSign.rec.{w}) =
      ({motive : Tile.Geometry.AxisSign → Sort w} →
        motive .negative → motive .positive → (t : Tile.Geometry.AxisSign) → motive t) := rfl

/-- A genuine equivalence between the fresh literal frozen carrier and native data. -/
def axisSign_equiv : FrozenAxisSign ≃ Tile.Geometry.AxisSign where
  toFun | .negative => .negative | .positive => .positive
  invFun | .negative => .negative | .positive => .positive
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem axisSign_negative_beta {motive : Tile.Geometry.AxisSign → Sort w}
    (negative : motive .negative) (positive : motive .positive) :
    @Tile.Geometry.AxisSign.rec motive negative positive .negative = negative := rfl

theorem axisSign_positive_beta {motive : Tile.Geometry.AxisSign → Sort w}
    (negative : motive .negative) (positive : motive .positive) :
    @Tile.Geometry.AxisSign.rec motive negative positive .positive = positive := rfl

end MW17.Compatibility

#print axioms MW17.Compatibility.axisSign_carrier_type
#print axioms MW17.Compatibility.axisSign_negative_type
#print axioms MW17.Compatibility.axisSign_positive_type
#print axioms MW17.Compatibility.axisSign_recursor_type
#print axioms MW17.Compatibility.axisSign_negative_beta
#print axioms MW17.Compatibility.axisSign_positive_beta
#print axioms MW17.Compatibility.axisSign_equiv
