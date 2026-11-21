/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Helper. A literal signature supplies the expected proposition;
the ordinary kernel checks the emitted equality theorem. No receipts are run here. -/
namespace MW17.Compatibility
open Lean Elab Command Term Meta

private def literalBinderSpine : Expr → List BinderInfo
  | .mdata _ e => literalBinderSpine e
  | .forallE _ _ body bi => bi :: literalBinderSpine body
  | .letE _ _ _ body _ => literalBinderSpine body
  | _ => []

private def literalContainsConst (name : Name) : Expr → Bool
  | .const n _ => n == name
  | .app f a => literalContainsConst name f || literalContainsConst name a
  | .lam _ ty body _ | .forallE _ ty body _ =>
      literalContainsConst name ty || literalContainsConst name body
  | .letE _ ty value body _ => literalContainsConst name ty ||
      literalContainsConst name value || literalContainsConst name body
  | .mdata _ body | .proj _ _ body => literalContainsConst name body
  | _ => false

private def requireLiteralClosed (e : Expr) : MetaM Unit := do
  if e.hasMVar || e.hasLevelMVar || e.hasFVar || e.hasLooseBVars then
    throwError "literal signature contains unresolved or unbound variables"

/-- Open only the signature TYPE telescope, then beta-apply its own stored value.
`forallTelescope` is the non-reducing variant; literal conclusion lets survive. -/
private def literalExpectedProp (signature : DefinitionVal) (levels : List Level) : MetaM Expr := do
  let ty := signature.type.instantiateLevelParams signature.levelParams levels
  let value := signature.value.instantiateLevelParams signature.levelParams levels
  requireLiteralClosed ty
  requireLiteralClosed value
  forallTelescope ty fun xs resultTy => do
    unless resultTy.consumeMData.isProp do
      throwError "literal signature TYPE must end in Prop"
    let body := value.beta xs
    if body.hasMVar || body.hasLevelMVar then
      throwError "literal signature body contains unresolved metavariables"
    unless (← inferType body).consumeMData.isProp do
      throwError "literal signature value must produce a proposition"
    let expected ← mkForallFVars xs body (usedOnly := false)
    requireLiteralClosed expected
    return expected

elab "#literal_signature_receipt " native:ident signature:ident " as " receipt:ident : command => do
  liftTermElabM do
    -- Standard global resolution also respects explicit OpenPrivate aliases.
    let nativeName ← resolveGlobalConstNoOverload native
    let signatureName ← resolveGlobalConstNoOverload signature
    let .thmInfo n ← getConstInfo nativeName
      | throwErrorAt native "expected a native theorem"
    let .defnInfo s ← getConstInfo signatureName
      | throwErrorAt signature "expected a fresh literal signature definition"
    unless nativeName != signatureName && s.safety == .safe do
      throwErrorAt signature "expected a distinct safe literal signature definition"
    unless n.levelParams.length == s.levelParams.length do
      throwError "literal/native universe arity mismatch; capture annotation may be needed"
    if literalContainsConst nativeName s.value || literalContainsConst nativeName s.type then
      throwError "literal expected signature refers to the native theorem itself"
    -- Each independent universe role gets a distinct pure parameter, never a metavariable.
    let params := (List.range n.levelParams.length).map (Name.num `literal_receipt_u)
    let levels := params.map Level.param
    let actual := n.type.instantiateLevelParams n.levelParams levels
    let expected ← literalExpectedProp s levels
    requireLiteralClosed actual
    unless literalBinderSpine actual == literalBinderSpine expected do
      throwError "literal/native BinderInfo spine mismatch; capture annotation may be needed"
    let receiptName := receipt.getId
    if (← getEnv).contains receiptName then
      throwErrorAt receipt "receipt declaration already exists"
    let type ← mkEq actual expected
    let value ← mkEqRefl actual
    let declaration := Declaration.thmDecl {
      name := receiptName, levelParams := params, type := type, value := value }
    -- Lean.addDecl recovers a failed theorem as an axiom. The checked public
    -- plumbing below validates first and leaves the environment unchanged on error.
    let env ← getEnv
    let options ← getOptions
    match env.addDeclCore (Core.getMaxHeartbeats options).toUSize
        (maxRecDepth.get options).toUSize declaration none (doCheck := true) with
    | .ok checkedEnvironment => setEnv checkedEnvironment
    | .error error => throwKernelException error

end MW17.Compatibility
