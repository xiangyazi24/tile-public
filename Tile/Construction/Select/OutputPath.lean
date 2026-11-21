/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Base

@[expose] public section

/-!
# Option paths with their output

`OutputPath`, moved out of `Tile.Construction.Select.PrefixEffect` (same namespace, same full name).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

/-- An actual option path with its emitted output retained as an index. -/
inductive OutputPath (D : Data) : Nat → List Bool → List Bool → Nat → Prop
  | nil (s : Nat) : OutputPath D s [] [] s
  | cons (s : Nat) (b : Bool) (bs out : List Bool) (t : Nat) (r : Row)
      (hr : r ∈ D.rows) (hs : r.s = s) (hb : r.b = b)
      (hk : 4 ≤ D.keyOf s) (h : OutputPath D r.t bs out t) :
      OutputPath D s (b :: bs) (r.bp :: out) t

end Tile.Construction.Select.PrefixEffect
