/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

namespace MW17.Compatibility
open Lean Elab Term Meta Command

/-- Rename only the fresh literal record and its own constructor/projections. -/
def renameLiteralRecord (names : List (Name × Name)) : Expr → Expr
  | .const n ls => .const (names.lookup n |>.getD n) ls
  | .app f a => .app (renameLiteralRecord names f) (renameLiteralRecord names a)
  | .lam n ty body bi => .lam n (renameLiteralRecord names ty) (renameLiteralRecord names body) bi
  | .forallE n ty body bi => .forallE n (renameLiteralRecord names ty)
                              (renameLiteralRecord names body) bi
  | .letE n ty val body nd => .letE n (renameLiteralRecord names ty)
      (renameLiteralRecord names val) (renameLiteralRecord names body) nd
  | .mdata d body => .mdata d (renameLiteralRecord names body)
  | .proj n idx body => .proj (names.lookup n |>.getD n) idx (renameLiteralRecord names body)
  | e => e

/-- Return a literal fresh constant's full TYPE as a term, translating only self names.
The subsequent equality theorem is checked by the kernel at arbitrary rigid levels. -/
elab "literal_record_type% " t:term " replacing " fresh:ident " with " native:ident : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let .const constantName levels := e | throwError "expected a bare literal constant"
  unless levels.all (fun l => match l with | .param _ => true | _ => false) do
    throwError "expected rigid universe parameters"
  let env ← getEnv
  let some info := getStructureInfo? env fresh.getId | throwError "literal self is not a record"
  let names := (fresh.getId, native.getId) :: (fresh.getId ++ `mk, native.getId ++ `mk) ::
    info.fieldNames.toList.map (fun f => (fresh.getId ++ f, native.getId ++ f))
  unless fresh.getId != native.getId && names.any (fun p => p.1 == constantName) do
    throwError "expected a constant from the distinct fresh literal record"
  let ty ← instantiateMVars (← inferType e)
  let ty := renameLiteralRecord names ty
  if ty.hasMVar || ty.hasLevelMVar then throwError "unresolved literal type metavariable"
  return ty

/-- Compare record metadata to the freshly elaborated literal frozen schema.
Universe roles and full constructor/projection TYPE expressions are kernel obligations. -/
def assertLiteralRecordMetadata (fresh native : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.inductInfo f) := env.find? fresh | throwError "missing literal record"
  let some (.inductInfo n) := env.find? native | throwError "missing native record"
  unless f.levelParams.length == n.levelParams.length && f.numParams == n.numParams &&
      f.numIndices == n.numIndices && f.all == [fresh] && n.all == [native] &&
      f.numNested == n.numNested && f.isRec == n.isRec && f.isReflexive == n.isReflexive &&
      !f.isUnsafe && !n.isUnsafe && isClass env fresh == isClass env native &&
      f.ctors == [fresh ++ `mk] && n.ctors == [native ++ `mk] do
    throwError "literal/native record metadata differs"
  let some fs := getStructureInfo? env fresh | throwError "literal is not a structure"
  let some ns := getStructureInfo? env native | throwError "native is not a structure"
  unless fs.parentInfo.isEmpty && ns.parentInfo.isEmpty && fs.fieldNames == ns.fieldNames do
    throwError "literal/native field or parent inventory differs"
  let some (.ctorInfo fc) := env.find? (fresh ++ `mk) | throwError "missing literal constructor"
  let some (.ctorInfo nc) := env.find? (native ++ `mk) | throwError "missing native constructor"
  unless fc.numParams == nc.numParams && fc.numFields == nc.numFields &&
      fc.levelParams.length == nc.levelParams.length && !fc.isUnsafe && !nc.isUnsafe do
    throwError "literal/native constructor metadata differs"
  for field in fs.fieldNames do
    let some a := getFieldInfo? env fresh field | throwError "missing literal field"
    let some b := getFieldInfo? env native field | throwError "missing native field"
    unless a.projFn == fresh ++ field && b.projFn == native ++ field &&
        a.binderInfo == b.binderInfo && a.subobject?.isNone && b.subobject?.isNone &&
        a.autoParam?.isNone && b.autoParam?.isNone do
      throwError "literal/native field metadata differs"
    -- The supported literal records have no default fields. Reject either side otherwise.
    unless (getDefaultFnForField? env fresh field).isNone &&
        (getDefaultFnForField? env native field).isNone do
      throwError "default fields require their own literal body receipt"
  for suffix in Name.anonymous :: `mk :: fs.fieldNames.toList do
    let fn := if suffix.isAnonymous then fresh else fresh ++ suffix
    let nn := if suffix.isAnonymous then native else native ++ suffix
    let a ← getConstInfo fn
    let b ← getConstInfo nn
    let rec binders : Expr → List BinderInfo
      | .forallE _ _ body bi => bi :: binders body
      | _ => []
    unless a.levelParams.length == b.levelParams.length && binders a.type == binders b.type do
      throwError "literal/native constant universe or binder inventory differs"
    for ci in [a, b] do
      if let .defnInfo d := ci then
        unless d.safety == .safe do throwError "non-safe literal/native projection"
end MW17.Compatibility
