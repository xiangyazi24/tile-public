/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Direction
import Tile.Simulation.IntrinsicUniversality
import Lean

set_option autoImplicit false

/-! Observed identities and registration metadata for the three explicit
anonymous instances. This dump is not a compatibility proof. -/
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (name, entry) in (instanceExtension.getState env).instanceNames.toList do
    if [`Tile.Geometry.AxisSign, `Tile.Geometry.Direction,
        `Tile.Simulation.PackedSystem].any (·.isPrefixOf name) then
      let ci ← getConstInfo name
      logInfo m!"INSTANCE_METADATA {name}: priority={entry.priority} kind={match entry.attrKind with | .global => "global" | .local => "local" | .scoped => "scoped"} levels={ci.levelParams}; type={ci.type}"
