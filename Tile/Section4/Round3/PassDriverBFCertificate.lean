/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverSelect
public import Tile.Section4.Round3.PassDriverBFFast
public import Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated

@[expose] public section


/-!
# The generated BF (CB/P wrapper) data is well formed

Every field of `Data.WF` for the BF data generated from `cbp_driver_table.json`, each a
closed kernel computation on the four shapes, the class sites and the machine
table.  The route checks (`routeB`) are the physical content: along each of the
four shapes, for both exits, every step is a unique-receiver step or the
choice step, every other face is blocked or unreceived, and the fork's exit is
the next launch or the handoff head.  The route, `nodup` and geometry checks
compare cells as integer triples (`Data.routeF_eq`, `TreeStock.nodup_tripleKey`,
`geomF_eq` in `PassDriverBFFast`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect.BF

open Tile.Geometry Tile.Section4.Round3.PassDriverSelect Tile.Section4.Round3.PassDriverSelect.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by decide +kernel

theorem data_optsFun : data.optTable.all (fun l => decide ((l.map Prod.fst).Nodup)) = true := by
  decide +kernel

theorem data_complete : data.completeB = true := by decide +kernel

theorem data_route_ff0 : data.routeB false false false (occList false false) (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_ff1 : data.routeB false false true (occList false true) (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_ft0 : data.routeB false true false (occList false false) (data.slots false true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_ft1 : data.routeB false true true (occList false true) (data.slots false true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tf0 : data.routeB true false false (occList true false) (data.slots true false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tf1 : data.routeB true false true (occList true true) (data.slots true false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tt0 : data.routeB true true false (occList true false) (data.slots true true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tt1 : data.routeB true true true (occList true true) (data.slots true true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_routes : ∀ b bp final : Bool,
    data.routeB b bp final (occList b final) (data.slots b bp) = true := by
  intro b bp final
  cases b <;> cases bp <;> cases final
  exacts [data_route_ff0, data_route_ff1, data_route_ft0, data_route_ft1,
    data_route_tf0, data_route_tf1, data_route_tt0, data_route_tt1]

theorem data_nodup : ∀ b bp final : Bool,
    (((data.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup := by
  intro b bp final
  rw [← Tile.Checker.TreeStock.nodup_tripleKey]
  revert b bp final
  decide +kernel

theorem data_head : ∀ b bp : Bool,
    (data.slots b bp).head? = some (pos (-1) 1 1, data.luKind, Mode.plain) := by decide +kernel

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

theorem data_choice : ∀ b bp : Bool, (data.slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = data.choiceKind b bp)) = true := by
  decide +kernel

theorem data_choiceMem : ∀ b bp : Bool,
    (data.slots b bp).any (fun x => decide (x.2.1 = data.choiceKind b bp)) = true := by
  decide +kernel

theorem data_luClosed : closedB data.luKind [Sel.s] = true := by decide +kernel

theorem data_geometry : ∀ b bp : Bool, (data.slots b bp).all (fun x => geomB x.1) = true := by
  intro b bp
  simp only [← geomF_eq]
  revert b bp
  decide +kernel

/-- **The generated BF data is well formed.** -/
theorem data_wf : data.WF where
  optLen := data_optLen
  opts := data_opts
  optsFun := data_optsFun
  complete := data_complete
  routes := data_routes
  nodup := data_nodup
  head := data_head
  last := data_last
  choice := data_choice
  choiceMem := data_choiceMem
  luClosed := data_luClosed
  geometry := data_geometry

#print axioms data_wf

/-- The record tree of the BF table lists its states (`PassDriverBFFast`): the scan checks of
`PassDriverAlign`, `PassDriverPace`, `PassDriverBFSelect` and `PassDriverBF0eOut` read the table
through it. -/
theorem treeOK : Tile.Section4.U4.SelectTraceTable.TreeOK data := by decide +kernel

end Tile.Section4.Round3.PassDriverSelect.BF
