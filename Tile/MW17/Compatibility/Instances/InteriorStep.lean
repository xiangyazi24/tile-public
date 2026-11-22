/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Index
import Tile.MW17.Compatibility.Instances.Finiteness

set_option autoImplicit false

namespace Tile.Blocks
section

open Lean Elab Command Meta in
run_cmd do
  let state := instanceExtension.getState (← getEnv)
  let some old := state.instanceNames.find? ``Tile.Blocks.instDecidableInteriorStep
    | throwError "native InteriorStep instance missing"
  unless old.priority == 1000 do throwError "native instance priority changed"
  let .global := old.attrKind | throwError "native instance scope changed"

-- The original instance was not registered during elaboration of its own body.
attribute [-instance] instDecidableInteriorStep

def mw17Literal_instDecidableInteriorStep {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (e : Geometry.Direction d) : Decidable (InteriorStep scale p e) := by
  unfold InteriorStep
  infer_instance

attribute [instance 1000] instDecidableInteriorStep
attribute [local instance] mw17Literal_instDecidableInteriorStep

run_cmd _root_.MW17.Compatibility.Instances.assertFinitenessInstance
            ``Tile.Blocks.instDecidableInteriorStep
            ``Tile.Blocks.mw17Literal_instDecidableInteriorStep
            [.implicit, .default, .default, .default]

theorem mw17Literal_instDecidableInteriorStep_type :
    (literal_const_type% @Tile.Blocks.instDecidableInteriorStep) =
      (literal_const_type% @mw17Literal_instDecidableInteriorStep) := rfl

theorem mw17Literal_instDecidableInteriorStep_value :
    @Tile.Blocks.instDecidableInteriorStep = @mw17Literal_instDecidableInteriorStep := rfl
end
end Tile.Blocks

#print axioms Tile.Blocks.mw17Literal_instDecidableInteriorStep_type
#print axioms Tile.Blocks.mw17Literal_instDecidableInteriorStep_value
