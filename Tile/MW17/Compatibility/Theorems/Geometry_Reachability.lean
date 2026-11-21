/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Reachability

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Geometry
section

def mw17Signature_exists_crossing_of_reflTransGen {α : Type*} {R : α → α → Prop}
    {w : α → Bool} {a b : α} (hpath : Relation.ReflTransGen R a b)
    (hside : w a ≠ w b) : Prop :=
    ∃ x y, R x y ∧ w x ≠ w y
end
end Tile.Geometry

namespace Tile.Geometry
section

def mw17Signature_reflTransGen_symm_of_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) {x y : α}
    (h : Relation.ReflTransGen R x y) : Prop := Relation.ReflTransGen R y x
end
end Tile.Geometry

namespace Tile.Geometry
section

def mw17Signature_reflTransGen_old_or_exceptional {α : Type*}
    {old new exceptional : α → α → Prop}
    (hedge : ∀ ⦃x y⦄, new x y → old x y ∨ exceptional x y)
    {x y : α} (hpath : Relation.ReflTransGen new x y) : Prop :=
    Relation.ReflTransGen old x y ∨ ∃ first second, exceptional first second
end
end Tile.Geometry

namespace Tile.Geometry
section

def mw17Signature_connectedWithin_crosses_window {d : ℕ} (w : Window d)
    (S : Set (Position d)) (hconnected : ConnectedWithin Adjacent S)
    {p q : Position d} (hp : p ∈ S) (hq : q ∈ S) (hside : w p ≠ w q) : Prop :=
    ∃ f : Face d,
      f.cell ∈ S ∧ f.neighbor ∈ S ∧ f ∈ w.boundary
end
end Tile.Geometry

