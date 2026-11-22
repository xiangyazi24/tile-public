/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.ProbeCut
public import Tile.Construction.Probe.RowChain

@[expose] public section


/-!
# Absolute coordinate frames for the probe rows

The first row uses the corrected chain exit frame. Successive rows retain
the same horizontal extent and rise by seventeen lattice units. Offsets
move templates and guards, while the driver's horizontal station origins
remain unchanged. The forced-row theorem below keeps the actual entry cut
as a caller obligation; this module does not discharge history-dependent
vacancies.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word
open Tile.Construction.Chain.ProbeCut

/-- The tail after the initial true bit in generation `k`. -/
def probeTail (ds : List Bool) (k : ℕ) : List Bool :=
  (probeWord (rowWord ds k)).tail

/-- Row zero is even; each reset flips the probe parity. -/
def rowParity : ℕ → Parity
  | 0 => .even
  | k + 1 => (rowParity k).flip

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- Decrementing the value field leaves the physical row length fixed. -/
theorem probeTail_length_succ (ds : List Bool) (k : ℕ) :
    (probeTail ds (k + 1)).length = (probeTail ds k).length := by
  rw [probeTail_length, probeTail_length]

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

/-- The chain parameter is fixed by the value-field length on the intended
machine domain; it is not an independent row-width parameter. -/
theorem coupling_iff (m : ℕ) (ds : List Bool) :
    (probeWord (rowWord ds 0)).length = m + 2 ↔ m = 6 * ds.length + 17 := by
  rw [probeRow_length]
  omega

/-- Absolute template offset of row `k`. The positive horizontal tail length
compensates the driver's negative pitch; the generation rises by seventeen. -/
def rowOffset (n m : ℕ) (ds : List Bool) (k : ℕ) : Position 3 :=
  pos (32 * ((n : ℤ) - m + (probeTail ds k).length)) (17 * ((k : ℤ) + 1)) (-14)

/-- Probe driver in the absolute frame inherited from the chain. -/
def rowDriver (n m : ℕ) (ds : List Bool) (k : ℕ) : Driver 3 Label :=
  (probeDriver (rowParity k)).offset (rowOffset n m ds k)

/-- Consecutive template offsets differ by exactly one generation. -/
theorem rowOffset_succ (n m : ℕ) (ds : List Bool) (k : ℕ) :
    rowOffset n m ds (k + 1) =
      Position.translate (rowOffset n m ds k) (pos 0 17 0) := by
  funext i
  fin_cases i <;>
    simp [rowOffset, probeTail_length_succ, Position.translate_apply, pos] <;> ring

/-- Row zero agrees with the existing corrected chain entry frame. -/
theorem rowOffset_zero (n m : ℕ) (ds : List Bool) :
    rowOffset n m ds 0 = probe0Offset n m (probeTail ds 0) := by
  simp [rowOffset, probe0Offset]

/-- Template translation leaves the station-origin function unchanged. -/
theorem rowDriver_origin (n m : ℕ) (ds : List Bool) (k j : ℕ) :
    (rowDriver n m ds k).origin j = (probeDriver (rowParity k)).origin j :=
  Tile.Construction.Passes.Driver.Driver.offset_origin _ _

/-- On the coupled machine domain, every row's rightmost station is at
column `n + 1`, the same column as the last Q6SER station. -/
theorem rowOffset_of_coupling (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    rowOffset n m ds k = pos (32 * ((n : ℤ) + 1)) (17 * ((k : ℤ) + 1)) (-14) := by
  rw [rowOffset, tail_length_of_coupling m ds hlen k]
  funext i
  fin_cases i <;> simp [pos] <;> ring

/-- Offsetting a driver preserves the last station's automaton state and bit. -/
theorem offset_lastStation (D : Driver 3 Label) (v : Position 3)
    (w : List Bool) (s : D.State) (b : Bool) :
    (D.offset v).lastStation s b w = D.lastStation s b w := by
  induction w generalizing s b with
  | nil => rfl
  | cons b' w ih =>
      simpa only [Tile.Construction.Passes.Driver.Driver.lastStation_cons,
          Tile.Construction.Passes.Driver.Driver.offset] using ih (D.step s b) b'

end Tile.Construction.Probe.RowFrame

#print axioms Tile.Construction.Probe.RowFrame.rowOffset_succ
#print axioms Tile.Construction.Probe.RowFrame.row_length_of_coupling
