/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Lean

set_option autoImplicit false

namespace MW17.Compatibility
open Lean Elab Command

private def literalBodyConstants : Expr → List Name
  | .const n _ => [n]
  | .app f a => literalBodyConstants f ++ literalBodyConstants a
  | .lam _ ty b _ | .forallE _ ty b _ => literalBodyConstants ty ++ literalBodyConstants b
  | .letE _ ty v b _ => literalBodyConstants ty ++ literalBodyConstants v ++ literalBodyConstants b
  | .mdata _ b => literalBodyConstants b
  | .proj n _ b => n :: literalBodyConstants b
  | _ => []

/-- Inspect the actual fresh definition and its own generated auxiliary values.
Native dependencies are not traversed. This guards the independence of the
literal expected body; the separate kernel equalities establish its relation. -/
def assertLiteralOrdinaryNoNativeSelf (native fresh : Name) : CommandElabM Unit := do
  unless native != fresh do throwError "literal and native names must differ"
  let .defnInfo root ← getConstInfo fresh | throwError "literal body is not a definition"
  unless root.safety == .safe do throwError "literal body is not safe"
  let rec visit : Nat → List Name → List Name → CommandElabM (List Name)
    | 0, _, _ => throwError "literal auxiliary traversal exceeded its bound"
    | _ + 1, [], seen => pure seen
    | fuel + 1, name :: rest, seen => do
      if seen.contains name then return ← visit fuel rest seen
      let ci ← getConstInfo name
      let some value := ci.value? (allowOpaque := true)
        | throwError "literal owned auxiliary has no body: {name}"
      let constants := literalBodyConstants ci.type ++ literalBodyConstants value
      if constants.contains native then
        throwError "literal body captures its own native constant: {native} through {name}"
      let owned := constants.filter (fresh.isPrefixOf ·)
      visit fuel (owned ++ rest) (name :: seen)
  let visited ← visit 512 [fresh] []
  logInfo m!"LITERAL_BODY_INDEPENDENT {native}: {visited.length} fresh-owned values"
end MW17.Compatibility
