/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.Nat.Basic

@[expose] public section


/-!
# Symmetric local interaction laws

This carrier isolates the common shape of face-to-face interactions from any
particular glue convention.  The standard aTAM glue rule is one instance;
models with different local port states may provide another law while reusing
the finite-neighborhood arithmetic.
-/

namespace Tile
namespace Model

universe u

/-- A nonnegative, symmetric strength assigned to two abutting port states. -/
structure InteractionLaw (PortState : Type u) where
  strength : PortState → PortState → ℕ
  symmetric : ∀ a b, strength a b = strength b a

end Model
end Tile
