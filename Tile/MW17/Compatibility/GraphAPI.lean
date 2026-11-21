/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.Placement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false

/-! A proof-only view of the pre-bundled symmetry API used by frozen bindingGraph.
The only data field is Adj. The loopless proof was already bundled in the frozen
command; symmetry was the explicit function forall a b, Adj a b -> Adj b a. -/
namespace MW17.Compatibility
universe u

structure FrozenGraphView (V : Type u) where
  Adj : V → V → Prop
  symm : ∀ a b, Adj a b → Adj b a
  loopless : Std.Irrefl Adj

namespace FrozenGraphView

def toNative {V : Type u} (g : FrozenGraphView V) : SimpleGraph V where
  Adj := g.Adj
  symm := ⟨g.symm⟩
  loopless := g.loopless

def ofNative {V : Type u} (g : SimpleGraph V) : FrozenGraphView V where
  Adj := g.Adj
  symm := by
    rcases g.symm with ⟨symmetric⟩
    exact symmetric
  loopless := g.loopless

/-- The adapter preserves adjacency and changes only the symmetry proof's packaging. -/
def equiv (V : Type u) : FrozenGraphView V ≃ SimpleGraph V where
  toFun := toNative
  invFun := ofNative
  left_inv g := by cases g; rfl
  right_inv g := by cases g; rfl

theorem toNative_adj {V : Type u} (g : FrozenGraphView V) :
    (toNative g).Adj = g.Adj := rfl

end FrozenGraphView
end MW17.Compatibility

#print axioms MW17.Compatibility.FrozenGraphView.equiv
#print axioms MW17.Compatibility.FrozenGraphView.toNative_adj
