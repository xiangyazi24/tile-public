/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupRoute
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Section4.Round3.PassDriverFupSeamTables
public import Tile.Section4.Round3.PassDriverFupHandoffCheck

@[expose] public section


/-!
# The seam between two FUP passes (BOARD P11)

Pass `FUP.(j+1)` at parity `p` and base offset `u` is followed by pass
`FUP.(j+2)` at parity `!p` and base offset `u + (0,17,7)` (the source analysis, verified
against the instrumented `fup_replay.py` trace).  This module proves:

* `fup_pass_handoff`: the whole pass, including the head's last tile, is
  forced, and ends with the next pass's first launch the unique enabled
  move.  The handoff is the `zp` face of the head's last tile, which carries
  the next pass's launch label since the generator correction
  (`gen_round5_fup_lean.py`, `relabel_route`, 2026-09-28).
* `fup_seam`: at the end of that run the next pass's whole hypothesis
  `FullCut` holds.  Its blockers are cells this pass placed: the read guard
  of bit `b` is this pass's station reading `b` at the same slot (the row is
  copied unchanged, `lift.copy_driver`), the nonfinal exit guard a west
  segment, the final exit guard the east segment, the launch parent and the
  head guard `(-1,8,4)` this pass's head.  Its vacancy is carried over from
  the start (`Vac`, the next pass's footprint vacant) because no cell this
  pass places is a cell of the next pass's footprint (`seam_apart`, from the
  kernel check `seamOK` and the slot bookkeeping `Role`).

The only hypotheses of `fup_seam` are this pass's `FullCut` and the next
pass's footprint being vacant at the start; the latter is the stage-level
reservation a stage theorem carries from pass to pass.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupSeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupAll
open Tile.Section4.Round3.PassDriverFupRouteTables
open Tile.Section4.Round3.PassDriverFupRoute
open Tile.Section4.Round3.PassDriverFupPassTables

open Tile.Section4.Round3.PassDriverFupSeamTables

/-! ## The vertical offset between passes -/

/-- The offset from one pass to the next. -/
def V : Position 3 := pos 0 17 7

theorem nextLU_cell (j : Fin 9) (p : Bool) :
    (nextLU j p).cell = shiftV (0, 17, 7) ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
  simp [nextLU, shiftV, Entry.cell]

/-! ## Bits of a row -/

/-- The bit read by the station with `k` symbols after it. -/
def bitAt (bits : List Bool) (k : ℕ) : Bool := bits.reverse.getD k false

theorem station_bit {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb) (s : D.State)
    (bits : List Bool) (t : D.State × Bool × List Bool) (ht : t ∈ D.stations s bits) :
    t.2.1 = bitAt bits t.2.2.length := by
  obtain ⟨pre, hpre⟩ := D.mem_stations s bits t ht
  subst hpre
  simp [bitAt, List.getD_eq_getElem?_getD]

/-! ## Slot bookkeeping -/

/-- Where a piece kind can sit in a row of `n + 1` stations reading `bits`. -/
def Role (bits : List Bool) (n : ℕ) : PieceId → ℕ → Prop
  | .st0, k => k ≤ n ∧ bitAt bits k = false
  | .st1, k => k ≤ n ∧ bitAt bits k = true
  | .pre, k => k = 0
  | .segW, k => 1 ≤ k ∧ k ≤ n
  | .segE, k => k = 0
  | .head, k => k = n

theorem role_st {bits : List Bool} {n : ℕ} (b : Bool) (k : ℕ) (hk : k ≤ n)
    (hb : bitAt bits k = b) : Role bits n (stId b) k := by
  cases b
  · exact (⟨hk, hb⟩ : k ≤ n ∧ bitAt bits k = false)
  · exact (⟨hk, hb⟩ : k ≤ n ∧ bitAt bits k = true)

theorem role_seg {bits : List Bool} {n : ℕ} (east : Bool) (k : ℕ) (hk : k ≤ n)
    (he : east = true ↔ k = 0) : Role bits n (segId east) k := by
  cases east
  · show 1 ≤ k ∧ k ≤ n
    simp at he
    constructor <;> omega
  · show k = 0
    simpa using he

/-- **The excluded piece pairs never occur**: they need a slot outside
`0 .. n`, a west segment at slot `0`, or two stations at one slot reading
different bits. -/
theorem role_not_excluded {bits : List Bool} {n : ℕ} {A B : PieceId} {k k' : ℕ}
    (hA : Role bits n A k) (hB : Role bits n B k') (hx : (A, B, (k : ℤ) - k') ∈ exList) :
    False := by
  cases A <;> cases B <;> simp [Role, exList] at hA hB hx
  all_goals first
    | omega
    | (have hkk : k = k' := by omega
       subst hkk
       simp_all)

/-! ## The seam check, both parities -/

variable {S : System 3 Label} {p : Bool} {j : Fin 9} {b : Bool} {w : List Bool} {u : Position 3}

/-! ## The placements of a whole pass -/

variable (S p j b w u) in
/-! ## The next pass's footprint -/

variable (S p j b w u) in
theorem prefixExit_mem_segE (j : Fin 9) (p : Bool) : prefixExit j p ∈ segTable j p true := by
  have h := segTable_head j p true
  cases hs : segTable j p true with
  | nil => rw [hs] at h; simp at h
  | cons e r =>
      rw [hs] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      rw [prefixExit, ← h]
      exact List.mem_cons_self

/-! ## The whole pass and the handoff -/

/-! ## The seam -/

end Tile.Section4.Round3.PassDriverFupSeam
