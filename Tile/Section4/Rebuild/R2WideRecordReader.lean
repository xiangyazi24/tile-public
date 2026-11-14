/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Paper.GridLayout
public import Tile.Section4.Rebuild.R2WideRecordSeed
public import Tile.ATAM.SerialChain

@[expose] public section


/-!
# The arbitrary-width record reader (BOARD row R2)

`R2WideRelayEntry` stops at the record entry of the wide seed: after the
selected relay, the only attachment anywhere in the full inventory is the
record-entry tile, which publishes `recordStart` upward.  This file adds the
**wide reader**: twenty-eight fixed tiles, independent of the number of records,
of the record width `k + 1` and of the table contents, that consume
`recordStart`, walk down the outside of the selected segment and read the
`k + 1` record bits of the selected record serially, one level after the
other, by *occupancy* of the blocker cells of `R2WideRecordSeed`.

## Geometry (selected segment origin `o = -8 j`, level `i` at `Y = -6 - 3 i`)

* chain-in `C0 … C9` at `(o, 2 - i, 2)`, then `C10 (o+1, -7, 2)` and
  `N0 (o+1, -7, 1)`, entering level `0` from the east;
* at level `i`: the probe `PR (o, Y-1, 1)` aims `y+` at the blocker cell of
  value `true` and `z-` at the blocker cell of value `false`; exactly one is
  occupied, so exactly one branch attaches:
  `true`: `RT (o,Y-1,0) → T1 (o,Y-2,0) → T2 (o+1,Y-2,0) → MT (o+1,Y-2,1)`;
  `false`: `RF (o,Y,1) → W1 (o-1,Y,1) → W2 (o-1,Y-1,1) → W3 (o-1,Y-2,1) → W4 (o,Y-2,1) → MF (o+1,Y-2,1)`;
  both publish `q` southward; `Q1 (o+1,Y-3,1) → QE (o+1,Y-3,0)`, the *end
  probe*, aims `x-` at the next side cap `(o, Y-3, 0)` and `y-` at the
  terminator cell `(o+1, Y-4, 0)`: exactly one is occupied;
* non-final level: `CT (o+1,Y-4,0) → NX (o+1,Y-4,1)` re-enters the next level;
  final level: the exit `EX (o, Y-3, 0)` publishes `next` upward into a vacant
  cell.  Nothing receives `next`.

The read word is carried by geometry: bit `i` is `true` iff `RT` sits at
`(o, Y_i - 1, 0)` (`decodeBit`).

## Statement

`exists_wideReader_forcedPrefix`: for every number of records, every width,
every table and every selected record, the wide seed reaches the cut-2
boundary by an explicit `PlacementRun`; there the whole-inventory frontier is
exactly the entry; from it a single `ForcedPrefix` (exactly one enabled move at
every cut, over the whole inventory) places the entry and the reader
chronology `readerSteps o word k`, ending terminal with `EX` at
`exitPos o k`, its `next` face aimed at the vacant `exitTarget o k`, and
`decodeBit` recovering every bit of the selected record.

The proof is `SerialChain.serialChain_forced` applied to a chronology built
level by level (`levelsRem`), with the local facts (vacancy, side-face
occupancy, receiver uniqueness) proved by induction over the levels from the
geometry of `R2WideRecordSeed` and from finite censuses of the reader stock.
-/

namespace Tile.Section4.Rebuild.R2WideRecordReader

open Tile.Geometry Tile.ATAM
open Tile.Section4.Paper
open Tile.Section4.Paper.SideEncoder








open Tile.Section4.Rebuild.R2WideRecordSeed


/-! ## The reader alphabet -/

/-! ## The twenty-eight reader tiles -/

/-! ### Finite censuses of the reader stock -/

/-! ## The reader system -/

variable (tailCount : ℕ) (bits : ℕ → Bool × Bool) (k : ℕ) (table : ℕ → ℕ → Bool) (rx : Bool)

/-! ### Transport of full-entry states -/

/-! ### Label separation -/

/-! ### Receiver uniqueness over the whole reader inventory -/

/-! ### Reader attachment over a lifted state -/

/-! ## Vacancy in the completed selector row, by coordinates -/

/-! ## The serial steps of the reader -/

/-! ### Linear arithmetic on cells -/

/-- Unfold the cell constants and close by `omega`. -/
macro "cells" : tactic =>
  `(tactic| ((try simp only [step, entryStep, exitPos, exitTarget, exitStep, blockedDir, endDir,
      levelY, yEnd, capPosA, capPosB, blockerPosA, blockerPosB, blockerPos, blockerAt, sidePos,
      sideBlockerPos, spinePos, bridgePos, termPos, selectedRelayPos, nbr_pt_xp, nbr_pt_xm,
      nbr_pt_yp, nbr_pt_ym, nbr_pt_zp, nbr_pt_zm, pt_eq_pt, pt_zero, pt_one, pt_two,
      Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, ne_eq, not_and, not_or,
      eq_self_iff_true, and_true, true_and, and_false, false_and, or_false, false_or, true_or,
      or_true, not_false_eq_true, not_true_eq_false, imp_self, implies_true,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_succ] at *) <;>
    omega))

theorem levelY_succ (i : ℕ) : levelY (i + 1) = levelY i - 3 := by
  unfold levelY
  push_cast
  ring

theorem levelY_anti {i l : ℕ} (h : i ≤ l) : levelY l ≤ levelY i := by
  unfold levelY
  omega

/-! ### Shape of the chronology -/

/-! ### Coordinate bounds of the reader cells -/

/-! ### Distinctness of the reader cells -/

/-! ### Cells outside the wide gadget -/

/-- The coordinate classes of the reader cells of level `l`, all vacant in the
wide gadget of a segment at origin `o` carrying `word` (with `l ≤ k`). -/
def OutsideAt (o : ℤ) (k : ℕ) (b : Bool) (l : ℕ) (p : Position 3) : Prop :=
  (o - 1 ≤ p 0 ∧ p 0 ≤ o + 1 ∧ 1 < p 2) ∨
  (p 0 = o - 1 ∧ p 2 = 1 ∧ p 1 ≤ -6) ∨
  (p 0 = o + 1 ∧ p 2 = 1 ∧ p 1 ≤ -6) ∨
  (p 0 = o + 1 ∧ p 2 = 0 ∧ p 1 ≤ -6 ∧ p 1 ≠ yEnd k) ∨
  (p 0 = o ∧ p 1 = levelY l - 1 ∧ p 2 = 1) ∨
  (p 0 = o ∧ p 1 = levelY l - 2 ∧ p 2 = 1) ∨
  (p 0 = o ∧ p 1 = levelY l - 2 ∧ p 2 = 0) ∨
  (l = k ∧ p 0 = o ∧ p 1 = levelY k - 3 ∧ p 2 = 0) ∨
  (l = k ∧ p 0 = o ∧ p 1 = levelY k - 3 ∧ p 2 = 1) ∨
  (b = true ∧ p 0 = o ∧ p 1 = levelY l - 1 ∧ p 2 = 0) ∨
  (b = false ∧ p 0 = o ∧ p 1 = levelY l ∧ p 2 = 1)

/-- Prove a right-nested disjunction of linear facts by trying each disjunct. -/
syntax "pickOr" : tactic

macro_rules
  | `(tactic| pickOr) => `(tactic| first | (guard_target =ₛ True; exact True.intro) | omega |
      (left; first | (guard_target =ₛ True; exact True.intro) | omega) | (right; pickOr))

/-- Place a concrete cell in its class: unfold the classes to coordinates,
discard the trivial conjuncts, and try each class in turn. -/
macro "outside" : tactic =>
  `(tactic| (
    simp only [OutsideAt, step, levelY, yEnd, pt_zero, pt_one, pt_two, true_and, and_true,
      Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, false_or, or_false]
    pickOr))

theorem outsideAt_x {o : ℤ} {k : ℕ} {b : Bool} {l : ℕ} {p : Position 3}
    (h : OutsideAt o k b l p) : o - 1 ≤ p 0 ∧ p 0 ≤ o + 1 := by
  simp only [OutsideAt, levelY, yEnd] at h
  omega

theorem outsideAt_yz {o : ℤ} {k : ℕ} {b : Bool} {l : ℕ} {p : Position 3}
    (h : OutsideAt o k b l p) : p 1 ≤ -4 ∨ 1 < p 2 := by
  simp only [OutsideAt, levelY, yEnd] at h
  omega

/-! ### The probed cells -/

/-! ### Generic helpers for the side-face condition -/

/-! ### Receiver uniqueness along the chronology -/

/-! ## The headline: the reader is forced from the cut-2 boundary -/


/-! ## Payload semantics: decoding the placed reader -/

theorem mapM_eq_some_map {f : ℕ → Option Bool} {g : ℕ → Bool} :
    ∀ l : List ℕ, (∀ i ∈ l, f i = some (g i)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
      rw [List.mapM_cons, h a List.mem_cons_self,
        mapM_eq_some_map l (fun i hi => h i (List.mem_cons_of_mem _ hi))]
      rfl

/-! ## The next-controller receiver (layer 3) -/


/-! ## The headline theorems -/

/-! ## Record lists and Boolean tables -/

/-- A list of records, read as a table: record `j`, bit `i`. -/
def listTable (records : List (List Bool)) (j i : ℕ) : Bool := (records.getD j []).getD i false

theorem range_map_getD {k : ℕ} {r : List Bool} (hr : r.length = k + 1) :
    (List.range (k + 1)).map (fun i => r.getD i false) = r := by
  apply List.ext_getElem
  · simp [hr]
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h2]

end Tile.Section4.Rebuild.R2WideRecordReader

#print axioms Tile.ATAM.SerialChain.exposed
