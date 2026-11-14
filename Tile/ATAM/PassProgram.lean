/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.DeclaredPass

@[expose] public section


/-!
# Pass programs: dependent sequencing with a residue ledger

A whole block is not a list of passes.  Which pass runs next depends on what
the previous one produced: the centre race outputs a winner (`Fin 4`) and the
continuation is winner-specific; SELECT outputs a take/skip record and ALIGN /
PACE run on the selected record.  `PassProgram` is therefore a control graph:
each control node carries one `DeclaredPass`, and `next c o` picks the next
node (or a final `Result`) from the *outcome* `o` of the pass at `c`.  Finite
branching is nothing more than a pass with a finite `Outcome` type.

## The ledger rides along the control graph

`Reach c L` says control node `c` is reached with accumulated ledger `L`: the
initial ledger advanced by the effect of every completed pass on the way.  The
ledger is a fold over the whole history, not over the immediate predecessor,
so a residue left several passes back is still visible at the gate.

## What a program owes (`Sound`)

* `covers` — at every reachable `(c, L)`, `L` covers the entry requirement of
  pass `c` (both halves: blockers known occupied, route cells known vacant);
* `guard` — at every reachable `(c, L)`, every known-vacant cell outside the
  running pass's writes is guarded by that pass (no step can fill it while the
  pass is active);
* `port` — at every seam, the exit frontier claim and extra of pass `c` give
  the entry frontier claim and extra of the next pass.  The positional part of
  the next entry is *never* supplied here: it must come through the ledger.

## The theorem

`mem_or_handoff`: from a producible state meeting the first entry cut and the
initial ledger, every finite production is either *active* — in some active
phase of some reachable pass, with that pass's ledger frame — or lies beyond a
*ready* leaf, a state at which some pass has completed with an outcome that
`next` sends to a final result.  The proof is the `FiniteProduces` induction
of `RegionForced.invariant_of_finiteProduces`, generalized: an active step is
classified by the running pass's `phase_of_step`, and completed passes are
normalized by zero physical steps (`normalize`, well founded by `rank`).
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A pass program**: a control graph whose nodes carry declared passes and
whose edges are chosen by pass outcomes. -/
structure PassProgram (S : System d Label) where
  /-- Control nodes (they may carry semantic data: a winner, a selection). -/
  Control : Type
  /-- Final results (the block's outgoing handoffs). -/
  Result : Type
  /-- The pass at each node. -/
  pass : Control → DeclaredPass S
  /-- The first node. -/
  first : Control
  /-- The ledger at the first entry: incoming seed/blockers occupied, the block
  reserve vacant. -/
  init : Ledger d
  /-- The dependent bind: where a completed pass with outcome `o` goes. -/
  next : (c : Control) → (pass c).Outcome → Control ⊕ Result
  /-- Remaining work. -/
  rank : Control → ℕ
  /-- Every internal seam decreases the remaining work. -/
  rank_next : ∀ c o c', next c o = Sum.inl c' → rank c' < rank c

namespace PassProgram

variable {S : System d Label} (P : PassProgram S)

/-- **Reachable control with its accumulated ledger.** -/
inductive Reach : P.Control → Ledger d → Prop
  | first : Reach P.first P.init
  | step {c : P.Control} {L : Ledger d} (o : (P.pass c).Outcome) {c' : P.Control} :
      Reach c L → P.next c o = Sum.inl c' →
        Reach c' (L.advance ((P.pass c).effect o))

/-- **The obligations of a program** (see the module docstring). -/
structure Sound : Prop where
  /-- The ledger gate at every reachable entry. -/
  covers : ∀ c L, P.Reach c L → L.Covers (P.pass c).entry.need
  /-- Known-vacant cells outside the running pass are guarded by it. -/
  guard : ∀ c L, P.Reach c L → ∀ p ∈ L.vacant, p ∉ (P.pass c).mayWrite →
    p ∈ (P.pass c).guard
  /-- The seam: exit frontier claim and extra give the next entry's. -/
  port : ∀ c o c', P.next c o = Sum.inl c' → ∀ st, S.Producible st →
    ((P.pass c).exit o).frontier.Holds st → ((P.pass c).exit o).extra st →
      (P.pass c').entry.frontier.Holds st ∧ (P.pass c').entry.extra st

/-- The seam condition in the equality form: identical frontier claims and an
implication between the extras. -/
theorem port_of_eq {c : P.Control} {o : (P.pass c).Outcome} {c' : P.Control}
    (hfr : ((P.pass c).exit o).frontier = (P.pass c').entry.frontier)
    (hex : ∀ st, ((P.pass c).exit o).extra st → (P.pass c').entry.extra st)
    (st : S.State) (hfrst : ((P.pass c).exit o).frontier.Holds st)
    (hexst : ((P.pass c).exit o).extra st) :
    (P.pass c').entry.frontier.Holds st ∧ (P.pass c').entry.extra st :=
  ⟨hfr ▸ hfrst, hex st hexst⟩

/-- **In pass `c` at phase `q`** with ledger `L`: `c` is reached with `L`, the
pass classifier holds, and the ledger frame holds outside the pass's writes. -/
def InPass (c : P.Control) (L : Ledger d) (q : (P.pass c).Phase) (st : S.State) : Prop :=
  P.Reach c L ∧ (P.pass c).At q st ∧ L.Frame (P.pass c).mayWrite st.1

/-- **Active**: in some active phase of some reachable pass. -/
def Active (st : S.State) : Prop :=
  ∃ c L q, P.InPass c L q st ∧ (P.pass c).done q = none

/-- **Ready at result `r`**: some reachable pass has completed at `st` with an
outcome that `next` sends to `r`. -/
def Ready (r : P.Result) (st : S.State) : Prop :=
  ∃ c L q o, P.InPass c L q st ∧ (P.pass c).done q = some o ∧ P.next c o = Sum.inr r

/-- **Normalization at a seam**: a state in any phase of a reachable pass is
active, or ready.  Completed passes hand over by zero physical steps: exit cut,
advanced ledger, gate, port, `start_at` of the next pass; `rank` makes the
chain of zero-length hand-overs finite. -/
theorem normalize (hs : P.Sound) :
    ∀ n c, P.rank c = n → ∀ L q st, S.Producible st → P.InPass c L q st →
      P.Active st ∨ ∃ r, P.Ready r st := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih c hc L q st hprod hin
  cases hdone : (P.pass c).done q with
  | none => exact Or.inl ⟨c, L, q, hin, hdone⟩
  | some o =>
    cases hnext : P.next c o with
    | inr r => exact Or.inr ⟨r, c, L, q, o, hin, hdone, hnext⟩
    | inl c' =>
      have hexit := (P.pass c).done_exit q st o hin.2.1 hdone
      have hreach : P.Reach c' (L.advance ((P.pass c).effect o)) :=
        Reach.step o hin.1 hnext
      have hL : (L.advance ((P.pass c).effect o)).Holds st.1 :=
        Ledger.holds_advance_of_frame hin.2.2 ((P.pass c).done_must q st o hin.2.1 hdone)
      obtain ⟨hfr, hex⟩ := hs.port c o c' hnext st hprod hexit.2.1 hexit.2.2
      have hentry : (P.pass c').entry.Holds st :=
        ⟨CutNeed.holds_of_ledger hL (hs.covers _ _ hreach), hfr, hex⟩
      have hat := (P.pass c').start_at st hprod hentry
      exact ih (P.rank c') (hc ▸ P.rank_next c o c' hnext) c' rfl _ _ st hprod
        ⟨hreach, hat, hL.frame _⟩

/-- A predicate closed under one-steps is closed under finite productions. -/
theorem closed_of_reflTransGen (I : S.State → Prop) (hI : ∀ x y, I x → S.OneStep x y → I y)
    {x y : S.State} (hx : I x) (h : Relation.ReflTransGen S.OneStep x y) : I y := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact hI _ _ ih hs

/-- **The whole-block phase theorem** (generic form).  From a producible state
meeting the first entry cut and the initial ledger, every finite production is
active in some reachable pass, or is produced from a ready leaf: a state at
which the block has completed with some result.  This is the dependent
generalization of `ForcedPrefix.mem_or_beyond` and
`RegionForced.invariant_of_finiteProduces`. -/
theorem wholeBlock_mem_or_handoff_on (hs : P.Sound) (I : S.State → Prop)
    (hI : ∀ x y, I x → S.OneStep x y → I y)
    (hadm : ∀ c st, I st → (P.pass c).Admitted st) {st₀ st : S.State}
    (hI₀ : I st₀) (hprod : S.Producible st₀) (hentry : (P.pass P.first).entry.Holds st₀)
    (hinit : P.init.Holds st₀.1) (h : S.FiniteProduces st₀ st) :
    P.Active st ∨ ∃ r leaf, P.Ready r leaf ∧ S.FiniteProduces leaf st := by
  change Relation.ReflTransGen S.OneStep st₀ st at h
  induction h with
  | refl =>
      rcases P.normalize hs _ P.first rfl P.init _ st₀ hprod
          ⟨Reach.first, (P.pass P.first).start_at st₀ hprod hentry, hinit.frame _⟩ with
        h | ⟨r, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, st₀, hr, Relation.ReflTransGen.refl⟩
  | @tail mid fin hchain hstep ih =>
      have hmid : S.Producible mid := producible_finiteProduces hprod hchain
      have hfin : S.Producible fin := producible_oneStep hmid hstep
      have hImid : I mid := PassProgram.closed_of_reflTransGen I hI hI₀ hchain
      rcases ih with ⟨c, L, q, ⟨hreach, hat, hF⟩, hdone⟩ | ⟨r, leaf, hr, hbeyond⟩
      · have hadm' := hadm c mid hImid
        obtain ⟨q', hat'⟩ := (P.pass c).phase_of_step q mid fin hdone hadm' hat hstep
        have hF' := (P.pass c).frame_step hdone hadm' hat (hs.guard c L hreach) hF hstep
        rcases P.normalize hs _ c rfl L q' fin hfin ⟨hreach, hat', hF'⟩ with h | ⟨r, hr⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, fin, hr, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨r, leaf, hr, Relation.ReflTransGen.tail hbeyond hstep⟩

/-- **The whole-block phase theorem for a universal program** (every pass admits
every producible state, the default of `DeclaredPass.Admitted`). -/
theorem wholeBlock_mem_or_handoff (hs : P.Sound) (hU : ∀ c, (P.pass c).Universal)
    {st₀ st : S.State}
    (hprod : S.Producible st₀) (hentry : (P.pass P.first).entry.Holds st₀)
    (hinit : P.init.Holds st₀.1) (h : S.FiniteProduces st₀ st) :
    P.Active st ∨ ∃ r leaf, P.Ready r leaf ∧ S.FiniteProduces leaf st :=
  P.wholeBlock_mem_or_handoff_on hs S.Producible (fun _ _ hx hs' => producible_oneStep hx hs')
    (fun c st h => hU c st h) hprod hprod hentry hinit h

/-- **What a ready leaf carries**: the exit cut of the completed pass, and the
ledger advanced past it (every must-residue present, every surviving reserve
cell vacant). -/
theorem Ready.spec {P : PassProgram S} {r : P.Result} {st : S.State} (h : P.Ready r st) :
    ∃ c L o, P.Reach c L ∧ P.next c o = Sum.inr r ∧ ((P.pass c).exit o).Holds st ∧
      (L.advance ((P.pass c).effect o)).Holds st.1 := by
  obtain ⟨c, L, q, o, ⟨hreach, hat, hF⟩, hdone, hnext⟩ := h
  exact ⟨c, L, o, hreach, hnext, (P.pass c).done_exit q st o hat hdone,
    Ledger.holds_advance_of_frame hF ((P.pass c).done_must q st o hat hdone)⟩

end PassProgram

end ATAM
end Tile

#print axioms Tile.ATAM.PassProgram.normalize
#print axioms Tile.ATAM.PassProgram.wholeBlock_mem_or_handoff
#print axioms Tile.ATAM.PassProgram.wholeBlock_mem_or_handoff_on
#print axioms Tile.ATAM.PassProgram.Ready.spec
