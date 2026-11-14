/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChainProbeCut
public import Tile.Section4.Round3.ProbeRowChain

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

namespace Tile.Section4.Round3.ProbeRowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.PassDriverChainProbeCut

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
    (ds.flatMap Q6serWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Q6serWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Q6serWord.sepSym, endSym, List.length_cons, List.length_nil]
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

/-- The driver consumed by the chain handoff is exactly row zero. -/
theorem rowDriver_zero (n m : ℕ) (ds : List Bool) :
    rowDriver n m ds 0 = probe0Driver n m (probeTail ds 0) := by
  simp [rowDriver, rowParity, rowOffset_zero, probe0Driver]

/-- Template translation leaves the station-origin function unchanged. -/
theorem rowDriver_origin (n m : ℕ) (ds : List Bool) (k j : ℕ) :
    (rowDriver n m ds k).origin j = (probeDriver (rowParity k)).origin j :=
  Driver.offset_origin _ _

/-- The first station stays in the chain's horizontal frame at every row. -/
theorem row_first_origin (n m : ℕ) (ds : List Bool) (k : ℕ) :
    Position.translate ((rowDriver n m ds k).origin (probeTail ds k).length)
      (rowOffset n m ds k) =
      pos (32 * ((n : ℤ) - m)) (17 * ((k : ℤ) + 1)) (-14) := by
  funext i
  rw [Position.translate_apply, Driver.origin_apply]
  fin_cases i <;> simp [rowDriver, Driver.offset, probeDriver, rowOffset, pos] <;> ring

/-- On the coupled machine domain, every row's rightmost station is at
column `n + 1`, the same column as the last Q6SER station. -/
theorem rowOffset_of_coupling (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    rowOffset n m ds k = pos (32 * ((n : ℤ) + 1)) (17 * ((k : ℤ) + 1)) (-14) := by
  rw [rowOffset, tail_length_of_coupling m ds hlen k]
  funext i
  fin_cases i <;> simp [pos] <;> ring

/-- The physical origin of the last station includes the whole-row offset.
Its column is `n + 1` precisely under the initial word/chain coupling. -/
theorem row_last_origin (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    Position.translate ((rowDriver n m ds k).origin 0) (rowOffset n m ds k) =
      pos (32 * ((n : ℤ) + 1)) (17 * ((k : ℤ) + 1)) (-14) := by
  rw [Driver.origin_zero, translate_zero]
  exact rowOffset_of_coupling n m ds hlen k

/-- Offsetting a driver preserves the last station's automaton state and bit. -/
theorem offset_lastStation (D : Driver 3 Label) (v : Position 3)
    (w : List Bool) (s : D.State) (b : Bool) :
    (D.offset v).lastStation s b w = D.lastStation s b w := by
  induction w generalizing s b with
  | nil => rfl
  | cons b' w ih =>
      simpa only [Driver.lastStation_cons, Driver.offset] using ih (D.step s b) b'

/-- A probe pass is forced at any template offset. This is `probe_pass_forced`
with the finite obligations transported by `Driver.Obligations.offset`. -/
theorem probe_pass_forced_offset (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (v : Position 3) (w : List Bool) (s : PState) (b : Bool)
    (st : S.State) (hlive : (pHead p (prun s (b :: w)).2).isSome = true)
    (hcut : ((probeDriver p).offset v).PassCut S st s b w) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        ((probeDriver p).offset v).passSchedule S s (b :: w) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {translateMove v
          (pos 31 2 0, headTile p (prun s (b :: w)).2)} := by
  have hindex : (stock.portIndex (N := labelCount)).checkB S.tileSet = true := by
    rw [hstock]
    exact portIndex_check
  have hlast := lastStation_step p w s b
  have hlive' : ((probeDriver p).offset v).live
      (((probeDriver p).offset v).lastStation s b w).1
      (((probeDriver p).offset v).lastStation s b w).2 = true := by
    have hstation := offset_lastStation (probeDriver p) v w s b
    have hbase :
        (probeDriver p).live ((probeDriver p).lastStation s b w).1
          ((probeDriver p).lastStation s b w).2 = true := by
      change (pHead p _).isSome = true
      rw [hlast]
      exact hlive
    exact Eq.mpr (congrArg
      (fun station : PState × Bool =>
        ((probeDriver p).offset v).live station.1 station.2 = true)
      hstation) hbase
  obtain ⟨L, F, hstart, hplaces, fr, hfr⟩ :=
    ((probeDriver p).offset v).pass_forced S _
      ((probe_obligations S hphysics p).offset v) hindex hτ w s b st hlive' hcut
  refine ⟨L, F, hstart, hplaces, fr, ?_⟩
  rw [hfr]
  unfold Driver.finalExit
  have hstation := offset_lastStation (probeDriver p) v w s b
  have hexit := congrArg
    (fun station : PState × Bool =>
      ((probeDriver p).offset v).exit station.1 station.2 true) hstation
  have hbase :
      ({((probeDriver p).offset v).exit
        ((probeDriver p).lastStation s b w).1
        ((probeDriver p).lastStation s b w).2 true} : Finset (PhysicalMove 3 Label)) =
          ({translateMove v (pos 31 2 0, headTile p (prun s (b :: w)).2)} :
            Finset (PhysicalMove 3 Label)) := by
    change {translateMove v (pos 31 2 0, headTile p
      (pdelta ((probeDriver p).lastStation s b w).1
        ((probeDriver p).lastStation s b w).2).2)} = _
    rw [hlast]
  exact Eq.mpr (congrArg
    (fun move : PhysicalMove 3 Label =>
      ({move} : Finset (PhysicalMove 3 Label)) =
        {translateMove v (pos 31 2 0, headTile p (prun s (b :: w)).2)})
    hexit) hbase

/-- Every intended generation is physically forced from its absolute entry
cut, writes the next value word, and exposes the appropriate handoff key.
The entry cut is explicit: history-dependent vacancies are not assumed away. -/
theorem probe_rows_forced_offset (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (n m : ℕ) (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k ≤ val ds)
    (st : S.State)
    (hcut : (rowDriver n m ds k).PassCut S st pInitial true (probeTail ds k)) :
    (prun pInitial (probeWord (rowWord ds k))).1 = probeWord (rowWord ds (k + 1)) ∧
    pkey (prun pInitial (probeWord (rowWord ds k))).2 =
      (if k < val ds then .cont else .term) ∧
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (rowDriver n m ds k).passSchedule S pInitial (probeWord (rowWord ds k)) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {translateMove (rowOffset n m ds k)
          (pos 31 2 0, headTile (rowParity k) (prun pInitial (probeWord (rowWord ds k))).2)} := by
  obtain ⟨hw, hkey⟩ := probe_rows ds hds k hk
  refine ⟨hw, hkey, ?_⟩
  have hne : rowWord ds k ≠ [] := by
    intro h
    have hlen := rowWord_length ds k
    rw [h] at hlen
    exact hds (List.length_eq_zero_iff.mp hlen.symm)
  have hlive : (pHead (rowParity k)
      (prun pInitial (true :: probeTail ds k)).2).isSome = true := by
    rw [← probeWord_eq_cons_tail, probe_pass_word _ hne]
    exact pHead_done _ _
  have h := probe_pass_forced_offset S hstock hphysics hτ (rowParity k)
    (rowOffset n m ds k) (probeTail ds k) pInitial true st hlive hcut
  rw [← probeWord_eq_cons_tail] at h
  exact h

end Tile.Section4.Round3.ProbeRowFrame

#print axioms Tile.Section4.Round3.ProbeRowFrame.rowOffset_succ
#print axioms Tile.Section4.Round3.ProbeRowFrame.rowDriver_zero
#print axioms Tile.Section4.Round3.ProbeRowFrame.row_first_origin
#print axioms Tile.Section4.Round3.ProbeRowFrame.row_length_of_coupling
#print axioms Tile.Section4.Round3.ProbeRowFrame.row_last_origin
#print axioms Tile.Section4.Round3.ProbeRowFrame.probe_rows_forced_offset
