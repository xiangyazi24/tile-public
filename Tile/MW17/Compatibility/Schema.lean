/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

namespace MW17.Compatibility
open Lean Elab Command

/-- Exact metadata for a literal frozen record with explicit fields and no parents/defaults.
The corresponding full carrier, constructor and projection types are separate kernel receipts. -/
def assertLiteralRecordSchema (n : Name) (universeArity : Nat)
    (parameterBinders : List BinderInfo) (fields : List Name)
    (projectionTails : List (List BinderInfo)) : CommandElabM Unit := do
  unless fields.length == projectionTails.length do throwError
                                                      "incomplete literal projection telescope"
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | throwError "not an inductive: {n}"
  unless i.levelParams.length == universeArity && i.numParams == parameterBinders.length &&
      i.numIndices == 0 && i.all == [n] && i.numNested == 0 && !i.isRec &&
      !i.isReflexive && !i.isUnsafe && !(isClass env n) do
    throwError "literal record carrier metadata differs: {n}"
  unless i.ctors == [n ++ `mk] do throwError "literal constructor inventory differs: {n}"
  let some (.ctorInfo c) := env.find? (n ++ `mk) | throwError "missing constructor: {n}"
  unless c.levelParams.length == universeArity && c.numParams == parameterBinders.length &&
      c.numFields == fields.length && !c.isUnsafe do
    throwError "literal constructor metadata differs: {n}"
  let some s := getStructureInfo? env n | throwError "not a structure: {n}"
  unless s.parentInfo.isEmpty && s.fieldNames.toList == fields do
    throwError "literal field inventory differs: {n}"
  for field in fields do
    let some f := getFieldInfo? env n field | throwError "missing field: {field}"
    unless f.projFn == n ++ field && f.binderInfo == .default &&
        f.subobject?.isNone && f.autoParam?.isNone do
      throwError "literal field metadata differs: {n}.{field}"
    if (getDefaultFnForField? env n field).isSome then
      throwError "unexpected default field: {n}.{field}"
  let implicitParameters := parameterBinders.map fun bi =>
    if bi == .default then .implicit else bi
  let constants := (n, parameterBinders) ::
    (n ++ `mk, implicitParameters ++ fields.map (fun _ => .default)) ::
    (fields.zip projectionTails).map (fun (f, tail) =>
        (n ++ f, implicitParameters ++ [.default] ++ tail))
  for (name, expected) in constants do
    let some ci := env.find? name | throwError "missing constant: {name}"
    unless ci.levelParams.length == universeArity do
      throwError "literal constant universe arity differs: {name}"
    let rec binderInfos : Expr → List BinderInfo
      | .forallE _ _ body bi => bi :: binderInfos body
      | _ => []
    unless binderInfos ci.type == expected do
      throwError "literal constant binder inventory differs: {name}"
    if let .defnInfo d := ci then
      unless d.safety == .safe do throwError "non-safe projection: {name}"
end MW17.Compatibility
