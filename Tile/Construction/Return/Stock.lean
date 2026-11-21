/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.Generated
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Tile.Checker.RowBuckets
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Construction.Return.Generated
import all Mathlib.Data.PNat.Xgcd

@[expose] public section


/-!
# The RET stock: receiver index and integer route checks

`Tile.Construction.Return.Generated` lists the RET stock as numeric rows and the route
pieces of the winner return as `(x, y, z, row)` entries.  This module turns that
data into the objects the route theorem consumes (the same construction as
`PassDriverDropStock` for the DRP7 stock):

* the exact receiver index `portIndex` of the stock (`portIndex_check`), from
  per-direction receiver buckets computed from the stock rows
  (`bucketsOf`, `Tile.Checker.RowBuckets`): no generated bucket table is read and none is
  checked against the stock;
* `rawRouteCheck`, a kernel-evaluable route check on integer cells and row
  numbers, and its soundness `rawRouteCheck_sound`: a passing check is the
  whole-stock receiver certificate `RouteOK` of `Tile.Checker.FiniteSingletonRoute`.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! ## Stock rows as physical tiles -/

def blankTileRow : TileRow := ⟨0, 0, 0, 0, 0, 0⟩
def tileRowArray : Array TileRow := tileRows.toArray

/-- The physical tile of stock row `i` (the blank tile past the end). -/
def inventoryTileAt (i : Nat) : PhysicalTile :=
  ((tileRowArray[i]?).getD blankTileRow).toPhysical

/-- The numeric code of a glue port (`0` for blank). -/
def faceCode : GluePort Label → Nat
  | none => 0
  | some label => label.val + 1

theorem tileRows_length : tileRows.length = stockCount := by decide +kernel

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem inventoryTileAt_eq_get (i : Nat) (hi : i < tileRows.length) :
    inventoryTileAt i = (tileRows[i]'hi).toPhysical := by
  unfold inventoryTileAt tileRowArray
  rw [List.getElem?_toArray, List.getElem?_eq_getElem hi]
  rfl

/-- Every in-range row is a tile of the stock. -/
theorem inventoryTileAt_mem (i : Nat) (hi : i < stockCount) : inventoryTileAt i ∈ tileSet := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  show _ ∈ (tileRows.map TileRow.toPhysical).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hil, rfl⟩)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

/-! ## The receiver index -/

/-- The face codes of the stock along one direction, row by row. -/
def expectedCodes (direction : Direction 3) : Array Nat :=
  (tileRows.map fun r => faceCode (r.toPhysical direction)).toArray

theorem expectedCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    ((expectedCodes direction)[i]?).getD 0 = faceCode (inventoryTileAt i direction) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold expectedCodes
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

def indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  (Finset.univ : Finset (GluePort Label)).biUnion fun port =>
    (fiber port).image fun tile => ((direction, port), tile)

def expectedDirectionEntries (direction : Direction 3) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  tileSet.image fun tile => ((direction, tile direction), tile)

/-- The receiver buckets of one direction, computed from the stock's face codes
(`Tile.Checker.RowBuckets.bucketsOf`): bucket `c` lists the rows whose face in direction `d`
has code `c`, increasing.  No bucket is stored and none is decided: `directionEntries_of_buckets`
is proved once from `mem_rowBucketFiber_bucketsOf`. -/
def directionRows (d : Direction 3) : Array (Array Nat) :=
  bucketsOf (expectedCodes d) (labelCount + 1)

theorem expectedCodes_size (direction : Direction 3) :
    (expectedCodes direction).size = stockCount := by
  simp [expectedCodes, tileRows_length]

/-- Port codes are below the bucket count. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

/-- **The computed receiver fibre is the port graph of the stock** (no certificate). -/
theorem directionEntries_of_buckets (direction : Direction 3) :
    indexedDirectionEntries direction
        (rowBucketFiber inventoryTileAt faceCode (directionRows direction)) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_bucketsOf tileSet inventoryTileAt faceCode
    faceCode_injective direction stockCount (labelCount + 1) (expectedCodes direction)
    tileSet_inventory_iff (expectedCodes_size direction)
    (fun i hi => expectedCodes_get direction i hi) faceCode_lt
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

/-- The receiver fibre of a port key: the stock tiles whose face in the key's
direction carries the key's port. -/
def portFiber (key : PortKey 3 Label) : Finset PhysicalTile :=
  rowBucketFiber inventoryTileAt faceCode (directionRows key.1) key.2

/-- The receiver index of the RET stock. -/
def portIndex : PortIndex 3 Label where
  keys := Finset.univ
  fiber := portFiber

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact directionEntries_of_buckets direction

theorem mem_proposedEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ portIndex.proposedEntries ↔ tile ∈ portFiber (direction, port) := by
  unfold PortIndex.proposedEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨key, -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ht'
  · intro ht
    exact ⟨(direction, port), Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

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

/-- **The receiver index is exactly the port graph of the RET stock.** -/
theorem portIndex_check : portIndex.checkB tileSet = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨⟨direction, port⟩, tile⟩
  have h := Finset.ext_iff.mp (portDirectionEntries_eq direction) ((direction, port), tile)
  rw [mem_indexedDirectionEntries, mem_expectedDirectionEntries] at h
  rw [mem_proposedEntries, PortIndex.mem_expectedPortEntries_iff]
  exact h

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

/-- The receivers of a face of a tile. -/
def receivers (tile : PhysicalTile) (out : Direction 3) : Finset PhysicalTile :=
  match tile out with
  | none => ∅
  | some label => portFiber (out.opposite, some label)

theorem receivers_eq (S : System 3 Label) (hphysics : S.glue = physics)
    (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = indexedIncoming S portIndex tile out := by
  unfold receivers indexedIncoming
  rcases h : tile out with _ | label
  · rfl
  · have hpos : 0 < S.glue.strength label := by rw [hphysics]; exact Nat.one_pos
    show portFiber (out.opposite, some label) =
      if 0 < S.glue.strength label then portIndex.lookup (out.opposite, some label) else ∅
    rw [if_pos hpos, portIndex_lookup]

/-- The receiver rows of a face of a tile. -/
def receiverIndices (tile : PhysicalTile) (out : Direction 3) : Array Nat :=
  match tile out with
  | none => #[]
  | some label => indexBucket (directionRows out.opposite) (faceCode (some label))

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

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

/-- **Kernel route check.**  At every step the next cell is a neighbour, is not
occupied, and is the unique receiver (as a stock row) of the current tile's
face towards it; every other face of the current tile either faces an
occupied cell or has no receiver in the whole stock.  Placed cells join the
occupied list. -/
def rawRouteCheck : List Cell → List Entry → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      decide (cellNbr current.cell (cellDir current.cell next.cell) = next.cell) &&
      decide (next.cell ∉ occupied) &&
      decide (receiverIndices (inventoryTileAt current.row)
        (cellDir current.cell next.cell) = #[next.row]) &&
      ((directions 3).all fun d => decide (d = cellDir current.cell next.cell) ||
        decide (cellNbr current.cell d ∈ occupied) ||
        decide (receiverIndices (inventoryTileAt current.row) d = #[])) &&
      rawRouteCheck (current.cell :: occupied) (next :: rest)

theorem mem_cellPos_toFinset (occupied : List Cell) (c : Cell) :
    cellPos c ∈ (occupied.map cellPos).toFinset ↔ c ∈ occupied := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [← cellPos_injective heq]
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Soundness of the kernel route check**: it is the whole-stock receiver
certificate `RouteOK` of the decoded route with the decoded blockers. -/
theorem rawRouteCheck_sound (S : System 3 Label) (hphysics : S.glue = physics)
    (route : List Entry) (occupied : List Cell)
    (h : rawRouteCheck occupied route = true) :
    RouteOK S portIndex (occupied.map cellPos).toFinset (route.map decodeEntry) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hstep, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := h
      simp only [List.map_cons, RouteOK]
      refine ⟨⟨cellDir current.cell next.cell, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show nbr (cellPos current.cell) _ = cellPos next.cell
        rw [cellPos_nbr, hstep]
      · show cellPos next.cell ∉ (occupied.map cellPos).toFinset
        rw [mem_cellPos_toFinset]
        exact hfree
      · show indexedIncoming S portIndex (inventoryTileAt current.row) _ =
          {inventoryTileAt next.row}
        rw [← receivers_eq S hphysics, receivers_indices, hrecv]
        simp
      · intro d hd
        have hh := List.all_eq_true.mp hall d (mem_directions d)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with (hh | hh) | hh
        · exact absurd hh hd
        · left
          show nbr (cellPos current.cell) d ∈ _
          rw [cellPos_nbr, mem_cellPos_toFinset]
          exact hh
        · right
          show indexedIncoming S portIndex (inventoryTileAt current.row) d = ∅
          rw [← receivers_eq S hphysics, receivers_indices, hh]
          simp
      · have hnext := ih (current.cell :: occupied) hrest
        simp only [List.map_cons, List.toFinset_cons] at hnext
        exact hnext

/-- A row in a receiver bucket is a stock row. -/
theorem lt_of_mem_directionRows {d : Direction 3} {c i : Nat}
    (h : i ∈ indexBucket (directionRows d) c) : i < stockCount := by
  obtain ⟨-, hi⟩ := (mem_bucketsOf (expectedCodes d) (labelCount + 1) c i).1 h
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp hi
  rw [← expectedCodes_size d]
  exact hlt

/-- A receiver row of a face is a stock row. -/
theorem lt_of_mem_receiverIndices {t : PhysicalTile} {d : Direction 3} {i : Nat}
    (h : i ∈ receiverIndices t d) : i < stockCount := by
  unfold receiverIndices at h
  split at h
  · simp at h
  · exact lt_of_mem_directionRows h

/-- **Every entry after the first of a passing route check is a stock row**: it is the unique
receiver of its predecessor's face. -/
theorem rawRouteCheck_rows : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = true → ∀ e ∈ route.tail, e.row < stockCount
  | _, [], _ => by simp
  | _, [_], _ => by simp
  | occupied, current :: next :: rest, h => by
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨-, -⟩, hrecv⟩, -⟩, hrest⟩ := h
      intro e he
      simp only [List.tail_cons, List.mem_cons] at he
      rcases he with he | he
      · rw [he]
        have hm : next.row ∈ receiverIndices (inventoryTileAt current.row)
            (cellDir current.cell next.cell) := by
          rw [hrecv]
          simp
        exact lt_of_mem_receiverIndices hm
      · exact rawRouteCheck_rows _ _ hrest e he

#print axioms portIndex_check
#print axioms rawRouteCheck_sound

end Tile.Construction.Return.Generated
