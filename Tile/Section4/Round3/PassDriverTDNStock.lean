/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTDNStockBase
public import Mathlib.Tactic.Ring
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Mathlib.Algebra.Notation.Pi.Basic

@[expose] public section


/-!
# The TDN stock: receiver index and integer route checks

`PassDriverTDNPieceGenerated` lists the TDN stock (10514 types over 10516
labels) as numeric rows and the station/route pieces as `(x, y, z, row)`
entries; `PassDriverTDNStockBuckets` (derived directly from that file's
`tileRows`, not by re-running `lift.py`) lists, per direction,
the sorted receiver buckets and per-row face codes; `PassDriverTDNStockBase`
and the six `PassDriverTDNStockDir*` modules (one `lean` process per
direction, see their module docs) certify those buckets against the stock.
This module assembles the objects the pass theorem consumes (the same
construction as `PassDriverCDprimeStock` for the C'/D' stock, and
`PassDriverReturnStock` for the RET stock):

* the exact receiver index `portIndex` of the stock (`portIndex_check`);
* `rawRouteCheck`, a kernel-evaluable route check on integer cells and row
  numbers, and its soundness `rawRouteCheck_sound`: a passing check is the
  whole-stock receiver certificate `RouteOK` of `Tile.Checker.FiniteSingletonRoute`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTDNPieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) (port : GluePort Label) (tile : PhysicalTile) :
    ((direction, port), tile) ∈ indexedDirectionEntries direction fiber ↔ tile ∈ fiber port := by
  unfold indexedDirectionEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨port', -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    rw [← (Prod.mk.inj h1).2]
    exact ht'
  · intro ht
    exact ⟨port, Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_expectedDirectionEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ expectedDirectionEntries direction ↔
      tile ∈ tileSet ∧ tile direction = port := by
  unfold expectedDirectionEntries
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t', ht', heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    exact ⟨ht', (Prod.mk.inj h1).2⟩
  · rintro ⟨ht, hp⟩
    exact ⟨tile, ht, by rw [hp]⟩

/-! ## Integer cells -/

/-- A lattice cell as an integer triple. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- The lattice position of a cell. -/
def cellPos (c : Cell) : Position 3 := pos c.1 c.2.1 c.2.2

/-- The cell of a template entry. -/
def Entry.cell (e : Entry) : Cell := (e.1, e.2.1, e.2.2.1)

/-- The stock row of a template entry. -/
def Entry.row (e : Entry) : ℕ := e.2.2.2

/-- A template entry as a physical move. -/
def decodeEntry (e : Entry) : Position 3 × PhysicalTile :=
  (cellPos e.cell, inventoryTileAt e.row)

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]
@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]
@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- The unit step of a direction on integer cells. -/
def cellStep (d : Direction 3) : Cell :=
  if d.axis = 0 then (d.sign.coefficient, 0, 0)
  else if d.axis = 1 then (0, d.sign.coefficient, 0)
  else (0, 0, d.sign.coefficient)

/-- The neighbour of a cell. -/
def cellNbr (c : Cell) (d : Direction 3) : Cell :=
  (c.1 + (cellStep d).1, c.2.1 + (cellStep d).2.1, c.2.2 + (cellStep d).2.2)

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

/-- The direction from a cell to a neighbouring cell (`xp` if none). -/
def cellDir (c c' : Cell) : Direction 3 :=
  ((directions 3).find? fun d => decide (cellNbr c d = c')).getD xp

/-! ## The integer route check -/

theorem mem_cellPos_toFinset (occupied : List Cell) (c : Cell) :
    cellPos c ∈ (occupied.map cellPos).toFinset ↔ c ∈ occupied := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [← cellPos_injective heq]
  · intro h
    exact ⟨c, h, rfl⟩

/-- Distinct template cells decode to distinct positions. -/
theorem nodup_of_cells (route : List Entry) (h : (route.map Entry.cell).Nodup) :
    ((route.map decodeEntry).map Prod.fst).Nodup := by
  have hm : (route.map decodeEntry).map Prod.fst = (route.map Entry.cell).map cellPos := by
    simp [List.map_map, Function.comp_def, decodeEntry]
  rw [hm]
  exact h.map cellPos_injective

end Tile.Section4.Round3.PassDriverTDNPieceGenerated
