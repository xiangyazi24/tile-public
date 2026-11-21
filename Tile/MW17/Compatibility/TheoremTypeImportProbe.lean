/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.TheoremTypeRegression

set_option autoImplicit false
open Lean Elab Command

run_cmd do
  let env ← getEnv
  match env.find? `MW17.Compatibility.TheoremTypeRegression.goodReceipt with
  | some (.thmInfo _) => pure ()
  | _ => throwError "the imported positive receipt is not a theorem"
  for name in [`MW17.Compatibility.TheoremTypeRegression.rejectedExtra,
      `MW17.Compatibility.TheoremTypeRegression.rejectedRoles,
      `MW17.Compatibility.TheoremTypeRegression.rejectedCollapsed] do
    if env.contains name then throwError "a rejected receipt survived serialization"

#print axioms MW17.Compatibility.TheoremTypeRegression.goodReceipt
