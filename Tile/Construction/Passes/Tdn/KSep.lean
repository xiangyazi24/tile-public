/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.KCells
public import Tile.Construction.Passes.Driver
public import Mathlib.Tactic.Linarith
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated

@[expose] public section


/-!
# Consecutive TDN passes are disjoint (Gate 5, the TDN chain)

A TDN pass `TDN.(j+2)` sits at the frame of `TDN.(j+1)` shifted by
`(0, 17, -7)`, at the other parity.  Every cell a pass places is a cell of a
parity template (`Tile.Construction.Passes.Tdn.KCells`: the same cells for every pass) at a
slot `k` (`x - 32 k`): the stations at slots `0..n`, the prefix and the east
segment at slot `0`, the west segments at slots `1..n`, the head at slot `n`.
The cells a later pass needs vacant (`vCells`) are the same templates with the
prefix exit `(31,8,4)` and the next-LU cell `(-1,18,-6)` added.

`sep_cells` proves that no placed cell of a pass equals a needed-vacant cell
of any later pass (`d ≥ 1` passes later), affinely:

* `d ≥ 2`: every template cell has `-1 ≤ y ≤ 25`, and the shift is `17 d ≥ 34`;
* `d = 1`: every template cell has `-3 ≤ x ≤ 32`, so the slot difference
  `Δ = k - k'` is `-1`, `0` or `1`; the slot ranges of the two pieces (and,
  for two stations at the same slot, their equal bit) leave the combinations
  `canDiff`, and for each of them the templates share no cell at
  `x`-offset `32 Δ` (`sepAll`, one kernel check over both parities).

This replaces the Python-only disjointness check of the TDN passes.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.KSep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Tdn.TDNPieceGenerated
open Tile.Construction.Passes.Tdn.KTables
open Tile.Geometry.Segments (pieceBoxes Covers covers_single InReg BoxIn region_of_covers
  ClipApart apart_of_clip)

/-- The pieces of a pass. -/
inductive Kind
  | st (b : Bool)
  | pre
  | segE
  | segW
  | head
  deriving DecidableEq

def kinds : List Kind := [.st false, .st true, .pre, .segE, .segW, .head]

theorem mem_kinds (κ : Kind) : κ ∈ kinds := by
  cases κ with
  | st b => cases b <;> simp [kinds]
  | _ => simp [kinds]

/-- The cells a pass places, per piece. -/
def kCells (p : Bool) : Kind → List Cell
  | .st b => stationCells p b
  | .pre => prefixCells p
  | .segE => segCells p true
  | .segW => segCells p false
  | .head => headCells p

/-- The cells a pass needs vacant at its entry, per piece. -/
def vCells (p : Bool) : Kind → List Cell
  | .st b => stationCells p b
  | .pre => prefixCells p ++ [((31 : ℤ), (8 : ℤ), (4 : ℤ))]
  | .segE => segCells p true
  | .segW => segCells p false
  | .head => headCells p ++ [((-1 : ℤ), (18 : ℤ), (-6 : ℤ))]

/-- The slots of a piece, row length `n`. -/
def slotOK (n k : ℕ) : Kind → Prop
  | .st _ => k ≤ n
  | .pre => k = 0
  | .segE => k = 0
  | .segW => 1 ≤ k ∧ k ≤ n
  | .head => k = n

/-- The slot class: `0` at slot `0`, `1` on `0..n`, `2` on `1..n`, `3` at slot `n`. -/
def cls : Kind → ℕ
  | .st _ => 1
  | .pre => 0
  | .segE => 0
  | .segW => 2
  | .head => 3

/-- The slot differences `Δ = k - k'` two pieces can have. -/
def canDiff (κ κ' : Kind) (Δ : ℤ) : Bool :=
  (match cls κ, cls κ' with
    | 0, 0 => Δ == 0
    | 0, 2 => decide (Δ ≤ -1)
    | 0, _ => decide (Δ ≤ 0)
    | 2, 0 => decide (1 ≤ Δ)
    | _, 0 => decide (0 ≤ Δ)
    | 3, 3 => Δ == 0
    | 3, _ => decide (0 ≤ Δ)
    | _, 3 => decide (Δ ≤ 0)
    | _, _ => true) &&
  (match κ, κ' with
    | .st b, .st b' => b == b' || Δ != 0
    | _, _ => true)

/-! The segment boxes are those of the turning points as the rule states them
(`Tile.Construction.Passes.Tdn.KTables.Corners`); the cells are the polylines through those corners
(`stationCells_corners`, `prefixCells_corners`, `segCells_corners`, `headCells_corners`). -/

theorem stationCells_covers_turns (p b : Bool) :
    Covers (stationCells p b) (pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.stationTurns
        p b)) := by
  rw [stationCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem prefixCells_covers_turns (p : Bool) :
    Covers (prefixCells p)
        (pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.prefixTurns) := by
  rw [prefixCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem segCells_covers_turns (p east : Bool) :
    Covers (segCells p east) (pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns
        east)) := by
  rw [segCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

theorem headCells_covers_turns (p : Bool) :
    Covers (headCells p) (pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.headTurns) := by
  rw [headCells_corners]; exact Tile.Geometry.Segments.covers_polyline _

/-- The segment boxes of the cells a pass places, per piece. -/
def kBoxes (p : Bool) : Kind → List (Cell × Cell)
  | .st b => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.stationTurns p b)
  | .pre => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.prefixTurns
  | .segE => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns true)
  | .segW => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns false)
  | .head => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.headTurns

/-- The segment boxes of the cells a pass needs vacant, per piece. -/
def vBoxes (p : Bool) : Kind → List (Cell × Cell)
  | .st b => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.stationTurns p b)
  | .pre => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.prefixTurns ++
      [(((31 : ℤ), (8 : ℤ), (4 : ℤ)), ((31 : ℤ), (8 : ℤ), (4 : ℤ)))]
  | .segE => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns true)
  | .segW => pieceBoxes (Tile.Construction.Passes.Tdn.KTables.Corners.segTurns false)
  | .head => pieceBoxes Tile.Construction.Passes.Tdn.KTables.Corners.headTurns ++
      [(((-1 : ℤ), (18 : ℤ), (-6 : ℤ)), ((-1 : ℤ), (18 : ℤ), (-6 : ℤ)))]

theorem kCells_covers (p : Bool) (κ : Kind) : Covers (kCells p κ) (kBoxes p κ) := by
  cases κ with
  | st b => exact stationCells_covers_turns p b
  | pre => exact prefixCells_covers_turns p
  | segE => exact segCells_covers_turns p true
  | segW => exact segCells_covers_turns p false
  | head => exact headCells_covers_turns p

theorem vCells_covers (p : Bool) (κ : Kind) : Covers (vCells p κ) (vBoxes p κ) := by
  cases κ with
  | st b => exact stationCells_covers_turns p b
  | pre => exact (prefixCells_covers_turns p).append (covers_single _)
  | segE => exact segCells_covers_turns p true
  | segW => exact segCells_covers_turns p false
  | head => exact (headCells_covers_turns p).append (covers_single _)

/-- The `x`/`y` region of the boxes of every piece, placed and needed-vacant. -/
theorem kv_boxIn : ∀ p ∈ [false, true], ∀ κ ∈ kinds,
    (∀ bx ∈ kBoxes p κ, BoxIn (-3) 32 (-1) 25 (-1000) 1000 bx) ∧
      (∀ bx ∈ vBoxes p κ, BoxIn (-3) 32 (-1) 25 (-1000) 1000 bx) := by
  decide +kernel

/-- **The box-level separation of consecutive passes**: for both parities, every pair of
pieces and every slot difference they can have, the segment boxes are apart.  Each case compares
every box with the other side's hull and then only the boxes near the contact pairwise (about
1k pair tests over all 140 cases, against about 60k for all box pairs). -/
def SepBoxOK : Prop :=
  ∀ p ∈ [false, true], ∀ κ ∈ kinds, ∀ κ' ∈ kinds, ∀ Δ ∈ ([-1, 0, 1] : List ℤ),
    canDiff κ κ' Δ = true → ClipApart (kBoxes p κ) (vBoxes (!p) κ') (32 * Δ) 17 (-7)

instance : Decidable SepBoxOK := by
  unfold SepBoxOK
  infer_instance

/-- Template extents. -/
def boundsOK (l : List Cell) : Bool :=
  l.all fun c => decide (-3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25)

theorem bounds_true : ([false, true].all fun p => kinds.all fun κ =>
    boundsOK (kCells p κ) && boundsOK (vCells p κ)) = true := by
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq]
  intro p hp κ hκ
  obtain ⟨h1, h2⟩ := kv_boxIn p hp κ hκ
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h := region_of_covers (kCells_covers p κ) h1 c hc
    unfold InReg at h
    omega
  · have h := region_of_covers (vCells_covers p κ) h2 c hc
    unfold InReg at h
    omega

theorem kCells_bounds (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := bounds_true
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq] at h
  exact (h p (by cases p <;> simp) κ (mem_kinds κ)).1 c hc

end Tile.Construction.Passes.Tdn.KSep

/-! ## Where the position schedule places, by piece (row-free)

`BitAt`, `PieceAt` and `bitAt_unique` keep the names they had in
`Tile.Construction.Passes.Tdn.Chain`. `fullCells_kind` is the position form of
`Tile.Construction.Passes.Tdn.Chain.placed_kind`: every position of `fullCells p b w u` is a cell of
a piece template at a slot that piece may occupy, a station reading the bit of the row at its
slot. -/

namespace Tile.Construction.Passes.Tdn.Chain

open Tile.Geometry
open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)
open Tile.Construction.Passes.Tdn.KTables
open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells
  fullCells)
open Tile.Construction.Passes.Tdn.KSep

/-- The station bit of a slot: the station of the row `b :: w` at slot `k` (the one with `k`
symbols after it) reads bit `c`, i.e. bit `|w| - k` of the row is `c`. -/
def BitAt (b : Bool) (w : List Bool) (k : ℕ) (c : Bool) : Prop :=
  k ≤ w.length ∧ (b :: w).getD (w.length - k) false = c

/-- A piece at a slot, with the slot's bit for a station. -/
def PieceAt (b : Bool) (w : List Bool) (κ : Kind) (k : ℕ) : Prop :=
  slotOK w.length k κ ∧ ∀ c, κ = .st c → BitAt b w k c

/-- The stations of a row: the station with `k` symbols after it places the template of the
bit it reads at slot `k`. -/
theorem mem_stationRunCells {p : Bool} {u : Position 3} {q : Position 3} :
    ∀ (v : List Bool), q ∈ stationRunCells p u v →
      ∃ k < v.length, ∃ c ∈ stationCells p (v.getD (v.length - 1 - k) false),
        q = cAt u (slot c k)
  | [], h => by simp [stationRunCells] at h
  | x :: l, h => by
      simp only [stationRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · refine ⟨l.length, by simp, c, ?_, rfl⟩
        simpa using hc
      · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells l h
        refine ⟨k, by simp only [List.length_cons]; omega, c, ?_, rfl⟩
        have he : (x :: l).length - 1 - k = (l.length - 1 - k) + 1 := by
          simp only [List.length_cons]; omega
        rw [he, List.getD_cons_succ]
        exact hc

/-- The west segments of a row (state `false`): the segment of the station with `m` symbols
after it sits at slot `n - m`. -/
theorem mem_segRunCells_false {p : Bool} {u : Position 3} {n : ℕ} {q : Position 3} :
    ∀ (l : List Bool), q ∈ segRunCells p u n false l →
      ∃ m < l.length, ∃ c ∈ segCells p false, q = cAt u (slot c (n - m))
  | [], h => by simp [segRunCells] at h
  | _ :: l, h => by
      simp only [segRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · exact ⟨l.length, by simp, c, hc, rfl⟩
      · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false l h
        exact ⟨m, by simp only [List.length_cons]; omega, c, hc, rfl⟩

/-- **Where the position schedule places** (row-free form of `placed_kind`): every position of
the pass over `b :: w` at `u` is a template cell of a piece at an admissible slot, a station
reading the row's bit at its slot. -/
theorem fullCells_kind {p b : Bool} {w : List Bool} {u : Position 3} {q : Position 3}
    (h : q ∈ fullCells p b w u) :
    ∃ κ k c, c ∈ kCells p κ ∧ PieceAt b w κ k ∧ q = cAt u (slot c k) := by
  simp only [fullCells, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells (b :: w) h
    simp only [List.length_cons] at hk
    refine ⟨.st ((b :: w).getD (w.length - k) false), k, c, ?_, ⟨?_, ?_⟩, rfl⟩
    · have he : (b :: w).length - 1 - k = w.length - k := by
        simp only [List.length_cons]; omega
      rw [he] at hc
      exact hc
    · show k ≤ w.length
      omega
    · intro c' hc'
      cases hc'
      exact ⟨by omega, rfl⟩
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.pre, 0, c, hc, ⟨rfl, fun _ h => by cases h⟩, by rw [slot_zero]⟩
  · simp only [segRunCells, List.mem_append, List.mem_map] at h
    rcases h with ⟨c, hc, rfl⟩ | h
    · refine ⟨.segE, _, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show _ = 0
      omega
    · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false w h
      refine ⟨.segW, w.length - m, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show 1 ≤ w.length - m ∧ w.length - m ≤ w.length
      omega
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.head, w.length, c, hc, ⟨rfl, fun _ h => by cases h⟩, rfl⟩

end Tile.Construction.Passes.Tdn.Chain

#print axioms Tile.Construction.Passes.Tdn.Chain.fullCells_kind
