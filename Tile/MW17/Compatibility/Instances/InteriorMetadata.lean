/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Index
import Lean

set_option autoImplicit false

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (name, entry) in (instanceExtension.getState env).instanceNames.toList do
    if (`Tile.Blocks).isPrefixOf name then
      let ci ← getConstInfo name
      if (ci.type.find? (·.isConstOf ``Tile.Blocks.InteriorStep)).isSome then
        logInfo m!"INSTANCE_METADATA {name}: priority={entry.priority}; levels={ci.levelParams}; type={ci.type}"
