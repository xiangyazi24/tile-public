/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdm.StationShear
public import Tile.Construction.Passes.Tdm.ForkFamily
public import Std.Data.String.ToNat
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.Finset.Card
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Mathlib.Data.Fintype.Card
import all Init.Data.Nat.Basic

@[expose] public section


/-!
The finite structural physical family for one TDM component, assembled from
the source-native station, guide, decision fork, and keyed return-route role
grammars.  The station and return route already include the outer `dz = -7`
cut edits and their private seven-tile bridges.  The guide and fork have no
edge crossing the cut, so only their exact source String relabelling is
needed here.

This module assembles physical roles.  Occurrence translations and the
ordered three-pass schedule are separate semantic data and cannot create a
new physical tile type.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core
open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily
open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

/-- Exact physical spelling of one structured guide connector after the
source's mode suffixing pass. -/
def relabel (q : Params) (g : GuidePort) : String :=
  modeSpell q.2.1 (guidePortSpell q.1 q.2.2 g)

/-- All 63 guide roles for three passes, two modes, and two parities, rendered
directly into the physical String alphabet. -/
def family : Tile.Construction.Family.Family String :=
  baseFamily.product Params (fun q t => GlueLift.liftTile (relabel q) t)

theorem stock :
    family.stock = Finset.univ.biUnion fun q : Params =>
      baseFamily.stock.image (GlueLift.liftTile (relabel q)) := by
  exact Tile.Construction.Family.Family.stock_product Params
    (fun q t => GlueLift.liftTile (relabel q) t) baseFamily

theorem relabel_eq_guideSpelling (q : Params) (g : GuidePort) :
    relabel q g = guideSpelling
      { pass := q.1, mode := q.2.1, parity := q.2.2,
        n0 := ⟨0, by decide⟩, seed := ⟨0, by decide⟩ } g := by
  rfl

end Guide

open Tile.Construction.Passes.Tdm.StationShear
open Tile.Construction.Passes.Tdm.ForkFamily
open Tile.Construction.Passes.Tdm.RouteShear

/-- The complete finite physical-role image of a TDM component.  Family
union preserves duplicates only at the index level; `stock` is the exact
deduplicated physical tile set. -/
def componentFamily : Tile.Construction.Family.Family String :=
  ((shearedStationFamily.union Guide.family).union forkFamily).union
    shearedRouteFamily

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

theorem station_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ shearedStationFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem guide_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ Guide.family.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem fork_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ forkFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem route_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ shearedRouteFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

#print axioms Guide.stock
#print axioms Guide.relabel_eq_guideSpelling
#print axioms component_stock
#print axioms station_mem_component
#print axioms guide_mem_component
#print axioms fork_mem_component
#print axioms route_mem_component

end Tile.Construction.Passes.Tdm.PassFamily
