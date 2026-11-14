/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPStockBase
public import Tile.Checker.RowBuckets
public import Mathlib.Tactic.Ring
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Mathlib.Data.PNat.Xgcd
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian

@[expose] public section


/-!
# The FUP stock: receiver index and integer route checks

`PassDriverFUPPieceGenerated` lists the FUP stock (7886 types over 7888
labels) as numeric rows and the station/route pieces as `(x, y, z, row)`
entries.  The receiver buckets of each direction (`portXmRows`, .., `portZpRows`)
are computed here from those rows by `Tile.Checker.RowBuckets` (`bucketsOf`): no
generated bucket table and no kernel check of a table against the stock; the
bucket law `mem_directionRows` and the ordering `directionRows_sorted` are the
generic lemmas of `RowBuckets` at the stock's code lists (`directionCodes`,
`PassDriverFUPStockBase`).  This module assembles the objects the pass theorem
consumes (the same construction as `PassDriverCDprimeStock` for the C'/D'
stock, and `PassDriverReturnStock` for the RET stock):

* the exact receiver index `portIndex` of the stock (`portIndex_check`);
* `rawRouteCheck`, a kernel-evaluable route check on integer cells and row
  numbers, and its soundness `rawRouteCheck_sound`: a passing check is the
  whole-stock receiver certificate `RouteOK` of `Tile.Checker.FiniteSingletonRoute`.

A kernel lookup `indexBucket (directionRows d) c` (in `receiverIndices`, read by
the route checks) walks to entry `c` of the lazy bucket array and evaluates that
one bucket: one pass over the direction's 7886 codes.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFUPPieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! ## The receiver buckets, computed from the stock -/

/-- The receiver buckets of the `xm` faces, by code, computed from the stock rows. -/
def portXmRows : Array (Array Nat) := bucketsOf (directionCodes xm).toArray (labelCount + 1)
/-- The receiver buckets of the `xp` faces, by code, computed from the stock rows. -/
def portXpRows : Array (Array Nat) := bucketsOf (directionCodes xp).toArray (labelCount + 1)
/-- The receiver buckets of the `ym` faces, by code, computed from the stock rows. -/
def portYmRows : Array (Array Nat) := bucketsOf (directionCodes ym).toArray (labelCount + 1)
/-- The receiver buckets of the `yp` faces, by code, computed from the stock rows. -/
def portYpRows : Array (Array Nat) := bucketsOf (directionCodes yp).toArray (labelCount + 1)
/-- The receiver buckets of the `zm` faces, by code, computed from the stock rows. -/
def portZmRows : Array (Array Nat) := bucketsOf (directionCodes zm).toArray (labelCount + 1)
/-- The receiver buckets of the `zp` faces, by code, computed from the stock rows. -/
def portZpRows : Array (Array Nat) := bucketsOf (directionCodes zp).toArray (labelCount + 1)

/-- The receiver buckets of one direction. -/
def directionRows (d : Direction 3) : Array (Array Nat) :=
  if d = xm then portXmRows else if d = xp then portXpRows else
  if d = ym then portYmRows else if d = yp then portYpRows else
  if d = zm then portZmRows else portZpRows

theorem directionRows_eq (d : Direction 3) :
    directionRows d = bucketsOf (directionCodes d).toArray (labelCount + 1) := by
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **The bucket law of the receiver index.**  A row is in the bucket of a code in one direction
exactly when its face in that direction carries the code. -/
theorem mem_directionRows (d : Direction 3) (code i : Nat) :
    i ∈ indexBucket (directionRows d) code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i d) = code := by
  rw [directionRows_eq, mem_bucketsOf, List.getElem?_toArray]
  constructor
  · rintro ⟨-, hi⟩
    have hlt : i < stockCount := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      rwa [directionCodes_length] at h
    refine ⟨hlt, ?_⟩
    rw [directionCodes_get d i hlt] at hi
    exact Option.some.inj hi
  · rintro ⟨hlt, rfl⟩
    exact ⟨faceCode_lt _, directionCodes_get d i hlt⟩

/-- Every receiver bucket is strictly increasing. -/
theorem directionRows_sorted (d : Direction 3) (code : Nat) :
    (indexBucket (directionRows d) code).toList.Pairwise (· < ·) := by
  rw [directionRows_eq]
  exact indexBucket_bucketsOf_sorted _ _ _

/-- The receiver fibre of a port key: the stock tiles whose face in the key's
direction carries the key's port. -/
def portFiber (key : PortKey 3 Label) : Finset PhysicalTile :=
  rowBucketFiber inventoryTileAt faceCode (directionRows key.1) key.2

/-- The receiver index of the FUP stock. -/
def portIndex : PortIndex 3 Label where
  keys := Finset.univ
  fiber := portFiber

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have h := directionEntries_of_spec direction (directionRows direction)
    (mem_directionRows direction)
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact h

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

/-- **The receiver index is exactly the port graph of the FUP stock.** -/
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

/-- Distinct template cells decode to distinct positions. -/
theorem nodup_of_cells (route : List Entry) (h : (route.map Entry.cell).Nodup) :
    ((route.map decodeEntry).map Prod.fst).Nodup := by
  have hm : (route.map decodeEntry).map Prod.fst = (route.map Entry.cell).map cellPos := by
    simp [List.map_map, Function.comp_def, decodeEntry]
  rw [hm]
  exact h.map cellPos_injective

#print axioms mem_directionRows
#print axioms portIndex_check
#print axioms rawRouteCheck_sound

end Tile.Section4.Round3.PassDriverFUPPieceGenerated
