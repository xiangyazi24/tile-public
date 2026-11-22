/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Select
public import Tile.Construction.Select.Fast
public import Tile.Construction.Select.Station
public import Tile.Construction.Select.Generated
import all Tile.Construction.Select.Generated

@[expose] public section


/-!
# The generated BF (CB/P wrapper) data is well formed

Every field of `Data.WF` for the BF data generated from `cbp_driver_table.json`, each a
closed kernel computation on the four shapes, the class sites and the machine
table.  The route checks (`routeB`) are the physical content: along each of the
four shapes, for both exits, every step is a unique-receiver step or the
choice step, every other face is blocked or unreceived, and the fork's exit is
the next launch or the handoff head.  The route checks compare cells as integer triples
(`Data.routeF_eq` in `Tile.Construction.Select.Fast`).  The `nodup`, `choice`, `choiceMem` and
geometry fields read no stock: the shapes are corner polylines with the choice slot at the fork
(`Tile.Construction.Select.Station`).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by decide +kernel

theorem data_optsFun : data.optTable.all (fun l => decide ((l.map Prod.fst).Nodup)) = true := by
  decide +kernel

theorem data_complete : data.completeB = true := by decide +kernel

theorem data_route_ff0 : data.routeB false false false (occList false false)
    (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_ff1 : data.routeB false false true (occList false true)
    (data.slots false false) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_ft0 : data.routeB false true false (occList false false)
    (data.slots false true) = true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_ft1 : data.routeB false true true (occList false true) (data.slots false true) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tf0 : data.routeB true false false (occList true false) (data.slots true false) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tf1 : data.routeB true false true (occList true true) (data.slots true false) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tt0 : data.routeB true true false (occList true false) (data.slots true true) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel
theorem data_route_tt1 : data.routeB true true true (occList true true) (data.slots true true) =
    true := by
  rw [← Data.routeF_eq]
  decide +kernel

theorem data_routes : ∀ b bp final : Bool,
    data.routeB b bp final (occList b final) (data.slots b bp) = true := by
  intro b bp final
  cases b <;> cases bp <;> cases final
  exacts [data_route_ff0, data_route_ff1, data_route_ft0, data_route_ft1,
    data_route_tf0, data_route_tf1, data_route_tt0, data_route_tt1]

/-- No shape repeats a cell and no exit cell lies on a shape: the shapes are corner polylines
(`BFStation.station_rule`, `BFStation.data_nodup`). -/
theorem data_nodup : ∀ b bp final : Bool,
    (((data.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup :=
  BFStation.data_nodup false

theorem data_head : ∀ b bp : Bool,
    (data.slots b bp).head? = some (pos (-1) 1 1, data.luKind, Mode.plain) := by decide +kernel

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

/-- Only the fork slot is entered as `Mode.choice`, and it carries the choice kind
(`BFStation.data_choice`). -/
theorem data_choice : ∀ b bp : Bool, (data.slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = data.choiceKind b bp)) = true :=
  BFStation.data_choice false

theorem data_choiceMem : ∀ b bp : Bool,
    (data.slots b bp).any (fun x => decide (x.2.1 = data.choiceKind b bp)) = true :=
  BFStation.data_choiceMem false

theorem data_luClosed : closedB data.luKind [Sel.s] = true := by decide +kernel

/-- Every cell of a shape passes the extent test: so does every segment box of its corners
(`BFStation.data_geometry`). -/
theorem data_geometry : ∀ b bp : Bool, (data.slots b bp).all (fun x => geomB x.1) = true :=
  BFStation.data_geometry false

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

/-- The record tree of the BF table lists its states (`Tile.Construction.Select.Fast`): the scan
checks of `Tile.Construction.Select.Align`, `Tile.Construction.Passes.Pace`,
`Tile.Construction.Select.PhysicalCarriedWord` and `Tile.Construction.Select.BF0eOut` read the table
through it. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by decide +kernel

end Tile.Construction.Select.Select.BF
