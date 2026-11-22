/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Reach
public import Tile.Construction.Select.Generated

@[expose] public section


/-!
# The ALIGN, PACE and SELECT code tables of the BF table, computed

The three passes' alphabets, admissibility and start states (moved here from
`Tile.Construction.Select.Align`, `Tile.Construction.Passes.Pace`,
`Tile.Construction.Select.SelectTable`, names unchanged), and the code tables `BF.alignCode`,
`BF.paceCode`, `BF.selCode` as the reachable pairs of the wrapped scans on the `BF` machine table
(`Tile.Construction.Select.Reach`), in the tuple form the checks read. The side and parity modules
use these tables (their machines agree with `BF` on every state these passes reach). They replace
the literal lists of `gen_round5_bf_lean.py`; `gen_round5_bf_codes.py` checked the equality entry
for entry.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- The symbols an ALIGN pass reads: digits, undaggered headers, segment
headers, flags, and the auxiliary symbols of the wrapper. -/
def alignAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B true false, Sym.SEG false, Sym.SEG true] ++
    flagAlphabet ++ auxAlphabet

/-- The steps `b2.py` `al` accepts: no second `B*`, no EM flag in the LIVE
segment after the EM cursor was met. -/
def alignAdm (q : AState) : Sym → Bool
  | Sym.B true _ => decide (q.bst = 0)
  | Sym.flag _ true _ => !q.live || decide (q.em = 0)
  | _ => true

/-- The initial ALIGN state. -/
def aq0 : AState := ⟨0, 0, false⟩

/-- The symbols a PACE pass reads: digits, all four headers, segment headers,
flags, and the auxiliary symbols of the wrapper. -/
def paceAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B false true, Sym.B true false,
    Sym.B true true, Sym.SEG false, Sym.SEG true] ++ flagAlphabet ++ auxAlphabet

/-- The steps `b2.py` `pace` accepts: no second `B*`. -/
def paceAdm (q : PState) : Sym → Bool
  | Sym.B true _ => decide (q.wk = 0)
  | _ => true

/-- The initial PACE state. -/
def pq0 : PState := ⟨false, 0⟩

/-- The symbols SELECT reads on the BF table: the SELECT body alphabet (marks
clear) and the auxiliary symbols of the wrapper. -/
def selAlphabetF : List Sym := alphabet ++ auxAlphabet

namespace BF

/-- ALIGN symbol codes: ((phase), (bst, em, live)) ↦ table state. -/
def alignCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ) :=
  (scanReach (gstep alignStep) (admG alignAdm) alignAlphabet data alignKeyCode alignStart
      (ph0, aq0)).map
    fun x => (x.1.1, (x.1.2.bst, x.1.2.em, x.1.2.live), x.2)

/-- SELECT symbol codes: ((phase), (b0, live, first, taken)) ↦ table state. -/
def selCode : List ((ℕ × ℕ × Bool) × (Bool × Bool × Bool × Bool) × ℕ) :=
  (selReach selAlphabetF data selKeyCode selStart).map fun x => (x.1.1, x.1.2, x.2)

/-- PACE symbol codes: ((phase), (ds, wk)) ↦ table state. -/
def paceCode : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ) :=
  (scanReach (gstep paceStep) (admG paceAdm) paceAlphabet data paceKeyCode paceStart (ph0, pq0)).map
    fun x => (x.1.1, (x.1.2.ds, x.1.2.wk), x.2)

end BF

end Tile.Construction.Select.Select
