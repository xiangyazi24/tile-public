/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

@[expose] public section

/-!
# Round 3, logical core item 2: the counter kernel on a marked field

**Status (ROUND3 修订 4, 2026-09-23).**  The first part of this file (up to the `V2` namespace)
is the **legacy model of the pre-修订-4 ABI**: `S*` *after* the counter it selects, and a
terminal pass that decrements the zero counter and moves the star.  Its theorems are kept
unchanged; `travelWord_not_prefixCausal` is the reason that ABI was abandoned.  The adopted ABI
(ROUND3 修订 4, §1.6, §6.12; `.tilecc/rebuild/tables/design-round3/TRAVEL/trv.py`
`make_step_v2`, ~166–239) is modelled in namespace `V2` at the end of the file: `S*` *before*
its counter and a DEC/TERM mode in every TRAVEL key.  The description below is of the legacy
model.

**Design round 4 (2026-09-24).**  `.tilecc/rebuild/R4.md` supersedes ROUND3 修订 4 and keeps its
word ABI, so `V2` is the model of record for TRAVEL.  Two R4 rulings fix its boundaries:
the first configuration of a chain (star on stage 0, first mode) is produced by the marking pass
`LIFT_1`, not by OUT_k (X-5; `CarriedWord.lift1_pass`); and TRAVEL's decrements are not undone by
DROP — the working digits are reset by PFX's `a := b` on all 15 counters (X-2 withdraws "restore
is identity"; `CarriedWord.pfx_pass`).  Nothing in this file restores a counter.

ROUND3 §10.2 item 2 and §6.12 (TRAVEL).  The word `R` carries, for the output chain, a block of
stage counters

  `CB = (c_1 S)(c_2 S) … (c_r S)`,   `c_i = (b_0 a_0)(b_1 a_1) …`

(ROUND3 §1.6): every counter is a list of digit symbols, each carrying a pristine digit `b` and
a working digit `a`, least significant digit first, and it is closed by a separator `S`.  Exactly
one separator is starred, `S*`, and the counter it closes is the *current* stage counter.

A TRAVEL pass copies the word and

* decrements the working copy of the `S*`-selected counter (the kernel of
  `C43R1CounterPass`: `dec`, borrow from the least significant digit),
* leaves every pristine digit, every other counter, and everything outside `CB` unchanged,
* is *terminal* exactly when the selected working counter reads zero, and on the terminal pass
  moves the star from this stage's `S` to the next stage's `S`.

## Architecture

* `Field` is the structured content of `CB`: the list of stages and the index of the starred
  separator; `encode` lays it out as symbols between an arbitrary prefix and suffix of `R`.
* `travel` is the TRAVEL pass on the field, `travelWord` on the whole word.
* **Frame embedding** (`kernel_embed`): running the proved bare-frame driver `run initial` on
  `countedFrame (selWorking f) payload` gives exactly the frame of the selected working counter
  after `travel`, and ends in `tc` iff the field pass is terminal.  The field pass therefore *is*
  one kernel pass on the selected counter.
* `FieldPasses` is §0.4's pass sequence on the field.  `fieldPasses_of_passes` transports the
  kernel's `Passes` along the embedding, so `fieldPasses_value` (exactly `value` continue passes
  then one terminal pass) is obtained from `passes_countedFrame`, not reproved.
* `stage_run`: after the `m + 1` passes of the stage the star sits on the next stage, all
  pristine digits and all foreign counters are unchanged.
* `travelWord_not_prefixCausal`: with the star *after* the counter it selects (ROUND3 §1.6,
  R0 §2.4), the TRAVEL map is not computable by a left-to-right pass that writes each symbol
  before reading later ones.  See the docstring there: a realizing driver has to know the
  current stage before reading its counter (e.g. a bounded stage index carried in the key).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.MarkedCounter




/-! ## Symbols and the counter block -/

/-- A stage counter: its digit pairs `(b, a)` (pristine, working), least significant first. -/
abbrev Stage := List (Bool × Bool)

/-! ## The TRAVEL pass on the field -/

/-- Decrement of the working digits of a stage (the kernel's `dec` on the `a` digits),
pristine digits copied. -/
def decPairs : Stage → Stage
  | [] => []
  | (b, false) :: cs => (b, true) :: decPairs cs
  | (b, true) :: cs => (b, false) :: cs

/-! ## Local facts: decrement, pristine copy, foreign counters -/

theorem map_fst_decPairs (s : Stage) : (decPairs s).map Prod.fst = s.map Prod.fst := by
  induction s with
  | nil => rfl
  | cons p cs ih =>
      obtain ⟨b, a⟩ := p
      cases a <;> simp [decPairs, ih]

/-! ## The frame embedding: the field pass is one kernel pass -/

/-! ## The pass sequence on the field (§0.4 convention) -/

/-! ## A whole stage: `m + 1` passes, pristine copy intact, star moved -/

/-! ## The word level: exactly one `S*`, and the terminal-pass move -/

/-! ## Causality check of the `S*`-after-counter convention

A physical pass reads the word left to right and writes each output bit after the bits that
decide it (ROUND3 §1.6, R0 §2.4 "decidability").  A map realized that way is *prefix-causal*:
the output on a prefix depends only on that prefix.  With the star placed after the counter it
selects, TRAVEL is not prefix-causal on the word: the first digit of a counter must be
decremented or copied according to a separator read later. -/

/-! # v2 (ROUND3 修订 4): `S*` before its counter, DEC/TERM pass modes

Everything above this point is the **legacy model** of the pre-修订-4 ABI (`S*` after the counter
it selects; the terminal pass decrements the zero counter and moves the star to the next stage).
`travelWord_not_prefixCausal` shows that ABI is not realizable by a left-to-right pass, which is
why ROUND3 修订 4 (lines ~58–75; §1.6 near line 255; §6.12 near line 770) adopted **v2**:

* the word is `CB_k = (S c_{k,1})(S c_{k,2})…(S c_{k,5})`: the separator `S*` *precedes* the
  counter it selects (`TRAVEL/trv.py` `full_word`, ~401–418);
* every pass-end key carries a mode, DEC or TERM, computed by the pass from the counter it hands
  on, so the next pass knows at the west edge whether it is terminal;
* a **DEC** pass (`trv.py` `make_step_v2`, state `dec`, ~194–205) decrements the working copy of
  the starred counter, keeps the star, and at the end of the counter chooses the next mode:
  TERM iff the decremented counter is zero;
* a **TERM** pass (states `term` / `scan`, ~206–228) clears the old `S*`, copies the (zero)
  counter, stars the next `S`, scans the next counter and chooses the next stage's first mode
  from it; if the stage was the chain's last (`PROGRAM` gives `TRVtdn`, ~46–48, 217–218) it sets
  no star and emits the TRANSFER_DOWN key.

The chain's last stage is the parameter `last` (the stage index whose TERM emits `TRVtdn`; in
`trv.py` it is a constant of the driver's `PROGRAM` table, so the driver is finite; R4's per-chain
keys `TRVtdn_k`, §6.12, are one such constant per chain).

The starting configuration (star on the chain's stage 0, mode = `modeOf` of that stage) is what
`LIFT_1` writes (R4 X-5, §6.11); OUT_k places no star.

Main results:
* `stepV2` is the Mealy step of the v2 pass on symbols; `travelV2_scan` shows that one left-to-right
  scan from the start state `pre m 0` (`m` = the mode in the incoming key) computes exactly the
  structured pass `travelV2` and the key it emits; hence `travelV2_prefixCausal` — in contrast with
  the legacy `travelWord_not_prefixCausal`.
* `starCount_encodeV2_iter` (exactly one `S*` in the word at every pass boundary until the chain's
  final TERM pass, none after it) and `travelV2_cut_star` (at every cut *inside* a pass: the stars
  of the written prefix + the unread suffix + **the star held by the driver's TERM state** = 1, and
  0 once the chain-final TERM has closed its counter).  "One `S*` at every cut" holds only with the
  driver-held star counted: inside the spent counter of a TERM pass the word itself (prefix plus
  suffix) has no `S*` at all.
* `stage_runV2`: a stage whose starred working counter has value `m` runs exactly `m` DEC passes and
  then one TERM pass (`m + 1` passes, ROUND3 §0.4, the convention `trv.py`/`chain.py` census checks:
  "the stage with stored `m` runs exactly `m + 1` passes"); after it the spent counter reads 0
  (TERM does not decrement, no wrap), all pristine digits and all other counters are unchanged, and
  the star is on the next stage (or gone after the last).
-/

namespace V2

/-! ## The configuration and the structured pass -/

/-- The mode carried by a TRAVEL key (ROUND3 修订 4): `dec` — the starred counter is known to be
positive and this pass decrements it; `term` — it is known to be zero and this pass is the
stage's terminal pass. (`trv.py` start states `D`, `T`.) -/
inductive Mode
  | dec
  | term
  deriving DecidableEq, Repr

/-- The mode from a "some working digit is nonzero" flag (`trv.py`'s `nz`). -/
def modeB (nz : Bool) : Mode := if nz then Mode.dec else Mode.term

/-! ## (a) Exactly one `S*` at every pass boundary -/

/-! ## (b) A stage: `m` DEC passes, then one TERM pass -/

/-! ## (c) The v2 pass is one left-to-right Mealy scan

Contrast with `travelWord_not_prefixCausal`: with the star before its counter and the mode in the
start key, the whole pass — including the TERM pass's clear-and-reset of the star — is a
left-to-right scan that writes each symbol when it reads it. -/

/-- A deterministic left-to-right pass: a Mealy machine read over the word. -/
def mealy {σ β : Type} (f : σ → β → β × σ) : σ → List β → List β × σ
  | q, [] => ([], q)
  | q, x :: l => ((f q x).1 :: (mealy f (f q x).2 l).1, (mealy f (f q x).2 l).2)

section Mealy

variable {σ β : Type} (f : σ → β → β × σ)

theorem mealy_cons_eq {q q1 q2 : σ} {x y : β} {l o : List β}
    (h1 : f q x = (y, q1)) (h2 : mealy f q1 l = (o, q2)) :
    mealy f q (x :: l) = (y :: o, q2) := by
  simp [mealy, h1, h2]

theorem mealy_append (q : σ) (l1 l2 : List β) :
    mealy f q (l1 ++ l2) =
      ((mealy f q l1).1 ++ (mealy f (mealy f q l1).2 l2).1, (mealy f (mealy f q l1).2 l2).2) := by
  induction l1 generalizing q with
  | nil => rfl
  | cons x l ih => simp [mealy, ih]

theorem mealy_append_eq {q q1 q2 : σ} {l1 l2 o1 o2 : List β}
    (h1 : mealy f q l1 = (o1, q1)) (h2 : mealy f q1 l2 = (o2, q2)) :
    mealy f q (l1 ++ l2) = (o1 ++ o2, q2) := by
  rw [mealy_append, h1]; simp [h2]

theorem mealy_length (q : σ) (l : List β) : (mealy f q l).1.length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons x l ih => simp [mealy, ih]

theorem mealy_id {q : σ} {l : List β} (h : ∀ x ∈ l, f q x = (x, q)) : mealy f q l = (l, q) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact mealy_cons_eq f (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end Mealy

/-! ## (a′) One `S*` at every cut inside a pass

A cut of a pass on input `u ++ v` after reading `u` shows the written prefix `out(u)`, the unread
suffix `v`, and the driver state.  On a TERM pass the old star is cleared when read and the new
one written only at the next `S`; in between the star is held by the state `term`.  Counting it,
every cut has exactly one star, until the chain-final TERM pass closes its counter (state
`post none`), after which there is none.  The written word alone has **zero** stars at the cuts
of a TERM pass inside the spent counter. -/

/-! ## A concrete run (non-vacuity)

Chain of two stages, `last = 1`: stage 0 stores `1`, stage 1 stores `0`.  LIFT_1 (R4 X-5) stars
stage 0 and publishes mode DEC.  Pass 1 (DEC) leaves stage 0 at `0` and emits TERM; pass 2 (TERM) moves the
star to stage 1, whose counter is `0`, so it emits TERM; pass 3 (TERM, last stage) removes the
star and emits `TRVtdn`. -/

end V2

end Tile.Section4.Round3.MarkedCounter
