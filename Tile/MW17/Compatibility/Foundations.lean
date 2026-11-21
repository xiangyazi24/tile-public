/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Lean
import Tile.Assembly.Configuration
import Tile.Geometry.Position

set_option autoImplicit false

/-!
# Literal carrier checks for the MW17 frozen vocabulary

These two right-hand sides come from the frozen definition modules at
`7b72466be00a4979047e2512c7d0009c2e150126`. Only their declaration names and
universe-variable names are fresh. The equalities compare whole functions,
and the elaboration guards reject extra universe parameters on either side.
They do not certify any structure or any consuming MW17 proof.
-/

namespace MW17.Compatibility

universe u v

/-- The literal frozen partial-configuration carrier. -/
abbrev frozenConfiguration (ι : Type u) (α : Type v) := ι → Option α

/-- The literal frozen lattice-position carrier. -/
abbrev frozenPosition (d : ℕ) := Fin d → ℤ

open Lean Elab Command in
run_cmd do
  let configuration ← getConstInfo ``Tile.Configuration
  let frozenConfiguration ← getConstInfo ``MW17.Compatibility.frozenConfiguration
  unless configuration.levelParams.length == 2 && frozenConfiguration.levelParams.length == 2 do
    throwError "configuration universe arity differs from the frozen two-universe carrier"
  let position ← getConstInfo ``Tile.Geometry.Position
  let frozenPosition ← getConstInfo ``MW17.Compatibility.frozenPosition
  unless position.levelParams.isEmpty && frozenPosition.levelParams.isEmpty do
    throwError "position universe arity differs from the frozen monomorphic carrier"

/-- Equality with the literal frozen RHS at arbitrary location and payload universes. -/
theorem configuration_literal_eq :
    @Tile.Configuration.{u, v} = @frozenConfiguration.{u, v} := rfl

/-- Equality with the literal frozen lattice-position RHS, as a whole function. -/
theorem position_literal_eq : @Tile.Geometry.Position = @frozenPosition := rfl

end MW17.Compatibility

#print axioms MW17.Compatibility.configuration_literal_eq
#print axioms MW17.Compatibility.position_literal_eq
