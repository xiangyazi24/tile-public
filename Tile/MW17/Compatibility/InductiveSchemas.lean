/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Exact literal singleton-mutual-block schemas for the three
recursive Prop families. Actual constructor/recursor TYPE equalities and genuine
inductive Iffs are separate kernel receipts. -/
namespace MW17.Compatibility
open Lean Elab Term Meta Command

private def literalAlphaExpr : Expr → Expr
  | .app f a => .app (literalAlphaExpr f) (literalAlphaExpr a)
  | .lam _ ty b bi => .lam Name.anonymous (literalAlphaExpr ty) (literalAlphaExpr b) bi
  | .forallE _ ty b bi => .forallE Name.anonymous (literalAlphaExpr ty) (literalAlphaExpr b) bi
  | .letE _ ty v b nd => .letE Name.anonymous (literalAlphaExpr ty)
      (literalAlphaExpr v) (literalAlphaExpr b) nd
  | .mdata _ b => literalAlphaExpr b
  | .proj n i b => .proj n i (literalAlphaExpr b)
  | e => e

private def literalInductiveNames (fresh native : Name) (ctors : List Name) : List (Name × Name) :=
  (fresh, native) :: (fresh ++ `rec, native ++ `rec) ::
    ctors.map (fun c => (fresh ++ c, native ++ c))

/-- Full literal constructor/recursor TYPE as a term, under only the self map. -/
elab "literal_inductive_type% " t:term " replacing " fresh:ident " with " native:ident : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let .const name levels ← instantiateMVars e | throwError "expected a bare literal constant"
  let params ← levels.mapM fun l => match l with
    | .param n => pure n
    | _ => throwError "expected independent rigid levels"
  unless params.eraseDups.length == params.length do throwError "repeated universe role"
  let .inductInfo info ← getConstInfo fresh.getId | throwError "missing literal inductive"
  unless info.all == [fresh.getId] && fresh.getId != native.getId do
    throwError "expected distinct singleton literal/native blocks"
  let ctors := info.ctors.map (fun c => c.replacePrefix fresh.getId Name.anonymous)
  let names := literalInductiveNames fresh.getId native.getId ctors
  unless names.any (fun p => p.1 == name) do throwError "expected literal self/constructor/recursor"
  let ty := renameLiteralRecord names (← inferType e)
  if ty.hasMVar || ty.hasLevelMVar then throwError "unresolved literal type"
  return ty

/-- Exact metadata, raw constructor types and primitive recursor rules after alpha/self renaming. -/
def assertLiteralInductiveMetadata (fresh native : Name) (ctors : List Name) : CommandElabM Unit :=
    do
  let env ← getEnv
  let some (.inductInfo f) := env.find? fresh | throwError "missing literal inductive"
  let some (.inductInfo n) := env.find? native | throwError "missing native inductive"
  unless fresh != native && f.all == [fresh] && n.all == [native] &&
      f.levelParams.length == n.levelParams.length && f.numParams == n.numParams &&
      f.numIndices == n.numIndices && f.numNested == n.numNested &&
      f.isRec == n.isRec && f.isReflexive == n.isReflexive && !f.isUnsafe && !n.isUnsafe &&
      f.ctors == ctors.map (fresh ++ ·) && n.ctors == ctors.map (native ++ ·) do
    throwError "literal/native inductive metadata differs"
  let names := literalInductiveNames fresh native ctors
  let canonical (ci : ConstantInfo) (e : Expr) (isFresh : Bool) :=
    let levels := (List.range ci.levelParams.length).map
        (fun i => Level.param (Name.num `inductive_u i))
    let ty := e.instantiateLevelParams ci.levelParams levels
    literalAlphaExpr (if isFresh then renameLiteralRecord names ty else ty)
  for pair in names do
    let a ← getConstInfo pair.1
    let b ← getConstInfo pair.2
    unless a.levelParams.length == b.levelParams.length &&
        canonical a a.type true == canonical b b.type false do
      throwError "literal/native full type metadata differs: {pair.2}"
  for c in ctors do
    let .ctorInfo a ← getConstInfo (fresh ++ c) | throwError "missing literal constructor"
    let .ctorInfo b ← getConstInfo (native ++ c) | throwError "missing native constructor"
    unless a.numParams == b.numParams && a.numFields == b.numFields && !a.isUnsafe && !b.isUnsafe do
      throwError "literal/native constructor fields differ"
  let fc ← getConstInfo (fresh ++ `rec)
  let nc ← getConstInfo (native ++ `rec)
  let .recInfo a := fc | throwError "missing literal recursor"
  let .recInfo b := nc | throwError "missing native recursor"
  unless a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
      a.rules.map (·.ctor) == f.ctors && b.rules.map (·.ctor) == n.ctors do
    throwError "literal/native recursor inventory differs"
  for (x, y) in a.rules.zip b.rules do
    unless x.nfields == y.nfields && canonical fc x.rhs true == canonical nc y.rhs false do
      throwError "literal/native primitive recursor rule differs"
end MW17.Compatibility
