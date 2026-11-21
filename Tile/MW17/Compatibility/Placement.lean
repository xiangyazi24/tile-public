/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Foundations

set_option autoImplicit false

/-!
The frozen Placement schema has two explicit fields, pos and payload, and no
parents or defaults. Its self references below are mapped to the native carrier;
the complete constant types are compared, rather than ascribing terms at a type
that could silently specialize a parameter. Beta and eta provide the transport
laws for the literal constructor and projections.
-/

open Lean Elab Term Meta

/-- Expose the full type of one constant, preserving its explicitly rigid levels. -/
elab "literal_const_type% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let .const _ levels := e | throwError "expected a bare constant"
  unless levels.all (fun l => match l with | .param _ => true | _ => false) do
    throwError "expected rigid universe parameters"
  let ty ← instantiateMVars (← inferType e)
  if ty.hasMVar || ty.hasLevelMVar then throwError "unresolved metavariable"
  return ty

private def assertPlacementSchema (n : Name) : Command.CommandElabM Unit := do
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | throwError "not an inductive"
  unless i.levelParams.length == 2 && i.numParams == 2 && i.numIndices == 0 &&
      i.all == [n] && i.numNested == 0 && !i.isRec && !i.isReflexive && !i.isUnsafe do
    throwError "placement schema mismatch: carrier metadata"
  unless i.ctors == [n ++ `mk] do throwError "placement schema mismatch: constructors"
  let some (.ctorInfo c) := env.find? (n ++ `mk) | throwError "missing constructor"
  unless c.levelParams.length == 2 && c.numParams == 2 && c.numFields == 2 && !c.isUnsafe do
    throwError "placement schema mismatch: constructor fields"
  let some s := getStructureInfo? env n | throwError "not a structure"
  unless s.parentInfo.isEmpty && s.fieldNames == #[`pos, `payload] do
    throwError "placement schema mismatch: field inventory"
  for field in [`pos, `payload] do
    let some f := getFieldInfo? env n field | throwError "missing field"
    unless f.projFn == n ++ field && f.binderInfo == .default &&
        f.subobject?.isNone && f.autoParam?.isNone do
      throwError "placement schema mismatch: field metadata"
    if (getDefaultFnForField? env n field).isSome then
      throwError "placement schema mismatch: default field"
  for name in [n, n ++ `mk, n ++ `pos, n ++ `payload] do
    let some ci := env.find? name | throwError "missing constant"
    unless ci.levelParams.length == 2 do
      throwError "placement schema mismatch: constant universe arity"
    -- Rfl compares type data; this additionally preserves implicit/explicit binders.
    let rec binderInfos : Expr → List BinderInfo
      | .forallE _ _ body bi => bi :: binderInfos body
      | _ => []
    let expected := if name == n then [.default, .default]
      else if name == n ++ `mk then [.implicit, .implicit, .default, .default]
      else [.implicit, .implicit, .default]
    unless binderInfos ci.type == expected do
      throwError "placement schema mismatch: binder inventory"

run_cmd assertPlacementSchema ``Tile.Configuration.Placement

namespace MW17.Compatibility
universe u v

-- Literal frozen header, constructor, and field Pi types (self mapped only).
theorem placement_carrier_type :
    (literal_const_type% @Tile.Configuration.Placement.{u, v}) =
      ((ι : Type u) → (α : Type v) → Type (max u v)) := rfl

theorem placement_constructor_type :
    (literal_const_type% @Tile.Configuration.Placement.mk.{u, v}) =
      ({ι : Type u} → {α : Type v} → ι → α → Tile.Configuration.Placement ι α) := rfl

theorem placement_pos_type :
    (literal_const_type% @Tile.Configuration.Placement.pos.{u, v}) =
      ({ι : Type u} → {α : Type v} → Tile.Configuration.Placement ι α → ι) := rfl

theorem placement_payload_type :
    (literal_const_type% @Tile.Configuration.Placement.payload.{u, v}) =
      ({ι : Type u} → {α : Type v} → Tile.Configuration.Placement ι α → α) := rfl

theorem placement_pos_beta {ι : Type u} {α : Type v} (p : ι) (a : α) :
    (Tile.Configuration.Placement.mk p a).pos = p := rfl

theorem placement_payload_beta {ι : Type u} {α : Type v} (p : ι) (a : α) :
    (Tile.Configuration.Placement.mk p a).payload = a := rfl

theorem placement_eta {ι : Type u} {α : Type v} (p : Tile.Configuration.Placement ι α) :
    Tile.Configuration.Placement.mk p.pos p.payload = p := by cases p; rfl

end MW17.Compatibility

#print axioms MW17.Compatibility.placement_carrier_type
#print axioms MW17.Compatibility.placement_constructor_type
#print axioms MW17.Compatibility.placement_pos_type
#print axioms MW17.Compatibility.placement_payload_type
#print axioms MW17.Compatibility.placement_pos_beta
#print axioms MW17.Compatibility.placement_payload_beta
#print axioms MW17.Compatibility.placement_eta

/-! Regression cases: these are deliberately different schemas, not ported objects. -/
namespace MW17.Compatibility.PlacementRegression
universe u v
structure ExtraDefault (ι : Type u) (α : Type v) where
  pos : ι
  payload : α
  tag : Nat := 0
structure ExtraImplicit (ι : Type u) (α : Type v) where
  pos : ι
  payload : α
  {tag : Nat}

run_cmd do
  for n in [``ExtraDefault, ``ExtraImplicit] do
    let rejected ← try
      assertPlacementSchema n
      pure false
    catch _ => pure true
    unless rejected do throwError "changed placement schema was accepted"

-- The rigid universes cannot be silently specialized to make these types agree.
example : True := by
  fail_if_success
    have : (literal_const_type% @Tile.Configuration.Placement.{u, v}) =
      ((ι : Type u) → (α : Type v) → Type u) := by rfl
  trivial

def frozenPredicate (n : Nat) : Prop := n = 0
def changedPredicate (n : Nat) : Prop := n = 1
example : True := by
  fail_if_success
    have : frozenPredicate = changedPredicate := by rfl
  trivial
end MW17.Compatibility.PlacementRegression
