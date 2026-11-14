/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverReturnGenerated
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Mathlib.Data.PNat.Xgcd

@[expose] public section


/-!
# The RET stock: receiver index and integer route checks

`PassDriverReturnGenerated` lists the RET stock as numeric rows and the route
pieces of the winner return as `(x, y, z, row)` entries.  This module turns that
data into the objects the route theorem consumes (the same construction as
`PassDriverDropStock` for the DRP7 stock):

* the exact receiver index `portIndex` of the stock (`portIndex_check`), from
  per-direction receiver buckets checked by one linear sort
  (`rowBucketSortCheckB`, `Tile.Checker.FinitePortIndexSort`);
* `rawRouteCheck`, a kernel-evaluable route check on integer cells and row
  numbers, and its soundness `rawRouteCheck_sound`: a passing check is the
  whole-stock receiver certificate `RouteOK` of `Tile.Checker.FiniteSingletonRoute`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverReturnGenerated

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

theorem directionEntries_of_row_check (direction : Direction 3)
    (buckets : Array (Array Nat))
    (hcheck : rowBucketSortCheckB stockCount buckets (expectedCodes direction) = true) :
    indexedDirectionEntries direction (rowBucketFiber inventoryTileAt faceCode buckets) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_iff_of_sort tileSet inventoryTileAt faceCode
    faceCode_injective direction stockCount buckets (expectedCodes direction)
    tileSet_inventory_iff (fun i hi => expectedCodes_get direction i hi) hcheck
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

/-- The generated receiver buckets of one direction. -/
def directionRows (d : Direction 3) : Array (Array Nat) :=
  if d = xm then portXmRows else if d = xp then portXpRows else
  if d = ym then portYmRows else if d = yp then portYpRows else
  if d = zm then portZmRows else portZpRows

/-- The generated `xm` face codes are the stock's (one linear pass). -/
theorem portXmCodes_eq : portXmCodes = expectedCodes xm := by
  apply Array.toList_inj.mp
  decide +kernel

-- Lean 4.33 port: the branch equality holds by the `if` chain; deciding it
-- with `decide +kernel` compared the two large arrays element by element.
private theorem directionRows_xm_eq : directionRows xm = portXmRows := by
  unfold directionRows
  exact if_pos rfl

theorem directionRows_check_xm :
    rowBucketSortCheckB stockCount (directionRows xm) (expectedCodes xm) = true := by
  rw [← portXmCodes_eq, directionRows_xm_eq]
  decide +kernel
/-- The generated `xp` face codes are the stock's (one linear pass). -/
theorem portXpCodes_eq : portXpCodes = expectedCodes xp := by
  apply Array.toList_inj.mp
  decide +kernel

-- Lean 4.33 port: the branch equality holds by the `if` chain; deciding it
-- with `decide +kernel` compared the two large arrays element by element.
private theorem directionRows_xp_eq : directionRows xp = portXpRows := by
  unfold directionRows
  rw [if_neg (show xp ≠ xm by decide)]
  exact if_pos rfl

theorem directionRows_check_xp :
    rowBucketSortCheckB stockCount (directionRows xp) (expectedCodes xp) = true := by
  rw [← portXpCodes_eq, directionRows_xp_eq]
  decide +kernel
/-- The generated `ym` face codes are the stock's (one linear pass). -/
theorem portYmCodes_eq : portYmCodes = expectedCodes ym := by
  apply Array.toList_inj.mp
  decide +kernel

-- Lean 4.33 port: the branch equality holds by the `if` chain; deciding it
-- with `decide +kernel` compared the two large arrays element by element.
private theorem directionRows_ym_eq : directionRows ym = portYmRows := by
  unfold directionRows
  rw [if_neg (show ym ≠ xm by decide), if_neg (show ym ≠ xp by decide)]
  exact if_pos rfl

theorem directionRows_check_ym :
    rowBucketSortCheckB stockCount (directionRows ym) (expectedCodes ym) = true := by
  rw [← portYmCodes_eq, directionRows_ym_eq]
  decide +kernel
/-- The generated `yp` face codes are the stock's (one linear pass). -/
theorem portYpCodes_eq : portYpCodes = expectedCodes yp := by
  apply Array.toList_inj.mp
  decide +kernel

-- Lean 4.33 port: the branch equality holds by the `if` chain; deciding it
-- with `decide +kernel` compared the two large arrays element by element.
private theorem directionRows_yp_eq : directionRows yp = portYpRows := by
  unfold directionRows
  rw [if_neg (show yp ≠ xm by decide), if_neg (show yp ≠ xp by decide), if_neg (show yp ≠ ym by decide)]
  exact if_pos rfl

theorem directionRows_check_yp :
    rowBucketSortCheckB stockCount (directionRows yp) (expectedCodes yp) = true := by
  rw [← portYpCodes_eq, directionRows_yp_eq]
  decide +kernel
/-- The generated `zm` face codes are the stock's (one linear pass). -/
theorem portZmCodes_eq : portZmCodes = expectedCodes zm := by
  apply Array.toList_inj.mp
  decide +kernel

-- Lean 4.33 port: the branch equality holds by the `if` chain; deciding it
-- with `decide +kernel` compared the two large arrays element by element.
private theorem directionRows_zm_eq : directionRows zm = portZmRows := by
  unfold directionRows
  rw [if_neg (show zm ≠ xm by decide), if_neg (show zm ≠ xp by decide), if_neg (show zm ≠ ym by decide), if_neg (show zm ≠ yp by decide)]
  exact if_pos rfl

theorem directionRows_check_zm :
    rowBucketSortCheckB stockCount (directionRows zm) (expectedCodes zm) = true := by
  rw [← portZmCodes_eq, directionRows_zm_eq]
  decide +kernel
/-- The generated `zp` face codes are the stock's (one linear pass). -/
theorem portZpCodes_eq : portZpCodes = expectedCodes zp := by
  apply Array.toList_inj.mp
  decide +kernel

-- Lean 4.33 port: the branch equality holds by the `if` chain; deciding it
-- with `decide +kernel` compared the two large arrays element by element.
private theorem directionRows_zp_eq : directionRows zp = portZpRows := by
  unfold directionRows
  rw [if_neg (show zp ≠ xm by decide), if_neg (show zp ≠ xp by decide), if_neg (show zp ≠ ym by decide), if_neg (show zp ≠ yp by decide), if_neg (show zp ≠ zm by decide)]

theorem directionRows_check_zp :
    rowBucketSortCheckB stockCount (directionRows zp) (expectedCodes zp) = true := by
  rw [← portZpCodes_eq, directionRows_zp_eq]
  decide +kernel

theorem directionRows_check (d : Direction 3) :
    rowBucketSortCheckB stockCount (directionRows d) (expectedCodes d) = true := by
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · exact directionRows_check_xm
  · exact directionRows_check_xp
  · exact directionRows_check_ym
  · exact directionRows_check_yp
  · exact directionRows_check_zm
  · exact directionRows_check_zp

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
  have h := directionEntries_of_row_check direction (directionRows direction)
    (directionRows_check direction)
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

/-- Distinct template cells decode to distinct positions. -/
theorem nodup_of_cells (route : List Entry) (h : (route.map Entry.cell).Nodup) :
    ((route.map decodeEntry).map Prod.fst).Nodup := by
  have hm : (route.map decodeEntry).map Prod.fst = (route.map Entry.cell).map cellPos := by
    simp [List.map_map, Function.comp_def, decodeEntry]
  rw [hm]
  exact h.map cellPos_injective

#print axioms portIndex_check
#print axioms rawRouteCheck_sound

end Tile.Section4.Round3.PassDriverReturnGenerated
