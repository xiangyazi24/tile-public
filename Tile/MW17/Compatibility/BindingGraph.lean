/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.GraphAPI
import Tile.ATAM.Connectivity

set_option autoImplicit false

/-! The 7b72466 bindingGraph body below is unchanged. Only its declaration name
and the return type SimpleGraph -> FrozenGraphView differ, so its literal
unbundled symmetry proof still elaborates. The separate adapter boxes that proof.
No native data RHS is used as the frozen expected side. -/
namespace Tile.ATAM

def mw17FrozenBindingGraph {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    _root_.MW17.Compatibility.FrozenGraphView (Geometry.Position d) where
  Adj := Bonded law assembly
  symm := fun _ _ h => h.symm
  loopless := ⟨fun _ h => h.adjacent.ne rfl⟩

def mw17AdaptedBindingGraph {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    SimpleGraph (Geometry.Position d) :=
  _root_.MW17.Compatibility.FrozenGraphView.toNative (mw17FrozenBindingGraph law assembly)
end Tile.ATAM

namespace MW17.Compatibility
universe u
open Lean Elab Command in
run_cmd do
  for n in [``Tile.ATAM.bindingGraph, ``Tile.ATAM.mw17FrozenBindingGraph,
      ``Tile.ATAM.mw17AdaptedBindingGraph] do
    let ci ← getConstInfo n
    unless ci.levelParams.length == 1 do throwError "graph universe arity differs"
    let rec binders : Expr → List BinderInfo
      | .forallE _ _ body bi => bi :: binders body
      | _ => []
    unless binders ci.type == [.implicit, .implicit, .default, .default] do
      throwError "graph full binder inventory differs"

theorem bindingGraph_literal_type :
    (literal_const_type% @Tile.ATAM.bindingGraph.{u}) =
      (literal_const_type% @Tile.ATAM.mw17AdaptedBindingGraph.{u}) := rfl

theorem bindingGraph_literal_value :
    @Tile.ATAM.bindingGraph.{u} = @Tile.ATAM.mw17AdaptedBindingGraph.{u} := rfl

theorem bindingGraph_literal_adj {d : ℕ} {PortState : Type u}
    (law : Tile.Model.InteractionLaw PortState) (assembly : Tile.ATAM.RawAssembly d PortState) :
    (Tile.ATAM.bindingGraph law assembly).Adj = Tile.ATAM.Bonded law assembly := rfl
end MW17.Compatibility

#print axioms MW17.Compatibility.bindingGraph_literal_type
#print axioms MW17.Compatibility.bindingGraph_literal_value
#print axioms MW17.Compatibility.bindingGraph_literal_adj
