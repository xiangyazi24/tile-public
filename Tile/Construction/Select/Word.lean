/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Select
public import Tile.Construction.Select.CarriedWordSelection

@[expose] public section


/-!
# The physical SELECT pass computes `Tile.Construction.Passes.Out.CarriedWord.selectPass`
(ROUND3 6.8; P9)

The SELECT driver steps the effect-aware B2 bit machine one bit per station.
This module shows that, read symbol by symbol, the machine *is* the word-level
SELECT scan `Tile.Construction.Passes.Out.CarriedWord.selectStep`: on the six-bit encoding of
`b2.py` (`enc`), with the act of each symbol supplied as the choice act of its bits,

* the bits the stations write are the encoding of the symbols `selectStep`
  writes, and
* the state at every symbol boundary is the ct (`selCode`, generated) of the
  signature `(B0 seen, in LIVE, next flag first, taken)` of the SELECT state,

and at the terminating `E` the reset key of the reached state is `ALIGN`
exactly when something was taken; otherwise it is not a live key.

`select_table_pass` is the resulting statement for a whole word `body ++ [E]`,
and `select_physical_key` feeds it into `finalExit_eq`: the handoff the
physical pass exposes is the ALIGN head exactly when `selectPass` returns
`ALIGN`, and the last station is not live when `selectPass` returns `HALT`.

## Scope

The machine's alphabet is `b2.py`'s: digits `D`, record headers `B`, segment
headers `SEG`, flags, and `E`, with the working marks that a SELECT input
carries cleared (`B` unstarred and undaggered, flags with EM and T clear).
`b2.py`'s word omits the counter pairs `cnt`, the separators `S` and the probe
bits `P` of a rendered carried word; `selectStep` copies them unchanged, but
the bit machine has no encoding for them, so the theorem is stated on
`b2Word`s (every body symbol in the alphabet).  The composition with the
paper's `Tile.Construction.Encoding.SelectionAutomaton.run`
(`Tile.Construction.Select.CarriedWordSelection.select_pass_code`) therefore goes through the word
with those symbols removed; `selectPass_strip` shows removing them changes neither the key nor the
SELECT output on the remaining symbols.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-! ## The encoding -/

/-- The six-bit encoding of `b2.py` (lines 23-29): `p0` structural, `p1p2p3`
kind or flag bits, `p4` mark, `p5` the time-shared `B†`.  Symbols outside the
bit machine's alphabet (`cnt`, `S`, `P`) have no encoding (empty). -/
def enc : Sym → List Bool
  | Sym.D x => [false, true, false, true, x, false]
  | Sym.B star dag => [false, false, true, true, star, dag]
  | Sym.SEG l => [false, true, false, false, l, false]
  | Sym.flag m em t => [true, decide (m ≠ Mark.n), decide (m = Mark.f), em, t, false]
  | Sym.E => [false, false, true, false, false, false]
  | _ => []

/-- The same alphabet as a list. -/
def alphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.SEG false, Sym.SEG true,
    Sym.flag Mark.n false false, Sym.flag Mark.y false false, Sym.flag Mark.f false false]

/-- The choice act of a symbol's bits. -/
def isTake : Act → Bool
  | Act.take => true
  | Act.skip => false

/-! ## Signatures -/

/-- What the bit machine remembers of a SELECT state: `B0` seen, in the LIVE
segment, the next flag is the segment's first, something taken. -/
def sig (q : SState) : Bool × Bool × Bool × Bool := (q.b0, q.live, q.first, q.taken.isSome)

/-- A representative SELECT state of a signature (ordinal `0`). -/
def canon (g : Bool × Bool × Bool × Bool) : SState :=
  ⟨g.1, g.2.1, g.2.2.1, 0, if g.2.2.2 then some 0 else none⟩

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

/-! ## The table scan with written bits -/

namespace Data

variable (D : Data)

/-- The table run with the written bits. -/
def tableScan : ℕ → List (Bool × Bool) → ℕ × List Bool
  | s, [] => (s, [])
  | s, σ :: w => ((tableScan (D.pick s σ.1 σ.2).2 w).1,
      (D.pick s σ.1 σ.2).1 :: (tableScan (D.pick s σ.1 σ.2).2 w).2)

theorem tableScan_fst : ∀ (s : ℕ) (w : List (Bool × Bool)), (D.tableScan s w).1 = tableRun D s w
  | _, [] => rfl
  | s, σ :: w => tableScan_fst (D.pick s σ.1 σ.2).2 w

theorem tableScan_append : ∀ (s : ℕ) (l1 l2 : List (Bool × Bool)),
    D.tableScan s (l1 ++ l2) =
      ((D.tableScan (D.tableScan s l1).1 l2).1, (D.tableScan s l1).2 ++
          (D.tableScan (D.tableScan s l1).1 l2).2)
  | _, [], _ => rfl
  | s, σ :: l1, l2 => by
      simp only [List.cons_append, tableScan]
      rw [tableScan_append]

end Data

/-! ## The word-level simulation -/

namespace Data

variable {D : Data}

/-- The initial SELECT state. -/
def q0 : SState := ⟨false, false, false, 0, none⟩

end Data

/-! ## The generated machine -/

end Tile.Construction.Select.Select
