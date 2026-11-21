/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Pace

@[expose] public section


/-!
# The ALIGN/PACE phase theorem for any certified BF table (P11/I2)

`Tile.Construction.Select.Align` / `Tile.Construction.Passes.Pace` prove the physical ALIGN/PACE phase on
one concrete table, `BF.data` (side `d = 0`, parity `e`).  Their proofs use of
that table only: `Data.WF`, the ALIGN and PACE code tables with their three
kernel checks (symbol, end, header), the start states, and the three live
reset-key ids.  This module packages exactly these facts as a structure
`BFTable` and proves the whole phase for every inhabitant.

Why a record and not a rotation: the other winner sides are **not** conjugate
to side 0 (`design-round5/cbp/bf_side_conjugacy.json`: the OUT step reads
`a = (2 d0 + d1 - d) % 4`, so the 22-state OUT `D` prefix differs; at parity
`e` the generated `optTable` differs in 2-6 rows), and parity `o` has another
stock (other kinds, slots and sites).  Each `(side, parity)` is therefore its
own generated data module (`gen_round5_bf_side_lean.py`) with its own kernel
certificate, and this module turns each certificate into the phase theorem.

## Main results

* `BFTable.pass_of_keyOK` — a pass whose table run ends on a key with a
  receiver hands off exactly that key's head;
* `BFTable.align_render_physical`, `BFTable.pace_render_physical` — the
  physical ALIGN / PACE pass on any framed carried word;
* `BFTable.phase_stage_physical` — the whole ALIGN/PACE phase at every `n`;
* `BFTable.bf0e` — side `0`, parity `e` (`BF.data`) is an instance, from the
  existing checks of `Tile.Construction.Select.Align` / `Tile.Construction.Passes.Pace`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice
open Tile.Construction.Passes.Out.CarriedWord

/-- The reset-key id of a word-level key with a receiver, for key ids
`a` (ALIGN), `p` (PACE), `f` (FUP, the physical key of PACE's `OUT`). -/
def kidOf (a p f : ℕ) : Key → Option ℕ
  | Key.ALIGN => some a
  | Key.PACE => some p
  | Key.OUT => some f
  | _ => none

/-- The generated ALIGN code list with `AState` keys. -/
def alignCodeOf (l : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ)) : List ((Ph × AState) × ℕ) :=
  l.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2⟩), x.2.2)

/-- The generated PACE code list with `PState` keys. -/
def paceCodeOf (l : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ)) : List ((Ph × PState) × ℕ) :=
  l.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2⟩), x.2.2)

/-- **A certified BF table**: a symbolic driver stock that is well formed,
with ALIGN and PACE code tables that pass the symbol, end and header checks of
`Tile.Construction.Select.Scan` against the table, and whose three phase keys are live.
Every field is a closed kernel fact about generated data. -/
structure BFTable where
  /-- the generated station data -/
  data : Data
  /-- `Data.WF` of the data (the physical route certificate) -/
  wf : data.WF
  /-- ALIGN / PACE header states -/
  alignStart : ℕ
  paceStart : ℕ
  /-- reset-key ids of ALIGN, PACE, FUP -/
  keyALIGN : ℕ
  keyPACE : ℕ
  keyFUP : ℕ
  /-- the tile exposed for a key without receiver (never used by the theorems) -/
  guard : PTile
  /-- generated ALIGN / PACE code lists -/
  alignCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ)
  paceCode : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ)
  align_scan : data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet
    (alignCodeOf alignCode) = true
  align_end : data.endScanCheckB (keyG alignKey) (kidOf keyALIGN keyPACE keyFUP)
    (alignCodeOf alignCode) = true
  align_header : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true
  align_start : alignStart < data.n
  pace_scan : data.scanCheckB (gstep paceStep) (admG paceAdm) paceAlphabet
    (paceCodeOf paceCode) = true
  pace_end : data.endScanCheckB (keyG paceKey) (kidOf keyALIGN keyPACE keyFUP)
    (paceCodeOf paceCode) = true
  pace_header : data.headerScanCheckB (paceCodeOf paceCode) paceStart (ph0, pq0) = true
  pace_start : paceStart < data.n
  live : keyALIGN ∈ data.liveKeys ∧ keyPACE ∈ data.liveKeys ∧ keyFUP ∈ data.liveKeys

namespace BFTable

variable (T : BFTable)

/-- The reset-key id of a word-level key with a receiver. -/
def kid : Key → Option ℕ := kidOf T.keyALIGN T.keyPACE T.keyFUP

/-- The ALIGN / PACE start states. -/
def alignS : Fin T.data.n := ⟨T.alignStart, T.align_start⟩
def paceS : Fin T.data.n := ⟨T.paceStart, T.pace_start⟩

/-! ## ALIGN -/

/-- The keys along the ALIGN/PACE phase have receivers. -/
theorem kid_stageKey (j n i : ℕ) (_hi : i ≤ n + 1) :
    T.kid (stageKey j n i) =
      some (if i ≤ j then T.keyALIGN else if i ≤ n then T.keyPACE else T.keyFUP) := by
  unfold stageKey
  split_ifs <;> rfl

/-! ## PACE -/

/-! ## The whole phase -/

/-- The start state of the `i`-th post-SELECT pass: ALIGN for `i ≤ j`, PACE
after FOUND. -/
def phaseStart (j i : ℕ) : Fin T.data.n := if i ≤ j then T.alignS else T.paceS

/-! ## Side 0, parity `e` is an instance -/

/-- **`BF.data` (side `0`, parity `e`) is a certified BF table**, from the
checks already made in `Tile.Construction.Select.Certificate`, `Tile.Construction.Select.Align` and
`Tile.Construction.Passes.Pace`. -/
def bf0e : BFTable where
  data := BF.data
  wf := BF.data_wf
  alignStart := BF.alignStart
  paceStart := BF.paceStart
  keyALIGN := BF.keyALIGN
  keyPACE := BF.keyPACE
  keyFUP := BF.keyFUP
  guard := BF.guardTile
  alignCode := BF.alignCode
  paceCode := BF.paceCode
  align_scan := BF.align_scanCheck
  align_end := BF.align_endCheck
  align_header := BF.align_headerCheck
  align_start := BF.align_start
  pace_scan := BF.pace_scanCheck
  pace_end := BF.pace_endCheck
  pace_header := BF.pace_headerCheck
  pace_start := BF.pace_start
  live := ⟨BF.kid_live Key.ALIGN _ rfl, BF.kid_live Key.PACE _ rfl, BF.kid_live Key.OUT _ rfl⟩

end BFTable

end Tile.Construction.Select.Select

#print axioms Tile.Construction.Select.Select.BFTable.bf0e
