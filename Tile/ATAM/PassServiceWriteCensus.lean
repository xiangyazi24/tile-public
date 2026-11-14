/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PassService

@[expose] public section


/-!
# Per-control frontier write census (the source analysis §2.1–§2.2)

The service-cover composers (`StepSeam`, `SeamStep`, the window and seam
censuses, the activation/claim/SELECT events and the program census of
`R5WorldSupply`) used to authorize a running pass by **ordinary ownership of
its whole footprint**: every `mayWrite` cell of every control lies in
`(M.blk b).own`.  By static disjointness of `.block b` and `.handoff e`
(`Model.compatible`) that excludes every handoff frontier move
(`R5HandoffFrontierRegression`), so it cannot be the contract of a pass that
writes a delivery-edge handoff guard.

`ControlWriteCensus M b s a ctrl` is the smallest state-free replacement used
here: every **advertised frontier move** of control `ctrl`, at every ledger
and phase, is either an ordinary cell of `b` or a handoff action of the job
running at **the exact cursor** `⟨ctrl, L, ph⟩`.  The ledger and the phase are
quantified because `Model.handoffActor` receives the whole job mode; nothing
in the generic API says that it ignores them.

## Contents

* `ControlWriteCensus` — the per-control frontier classifier.
* `ControlWriteCensus.acts` — a frontier move has some spatial owner `o` with
  `Model.Acts` at that exact running mode.
* `serves_of_acts` — the `Serves` tuple from a running job, an actor and a
  frontier move (the actor-preserving companion of `serves_of_own`).
* `controlWriteCensus_of_ordinary` — the ordinary footprint-ownership census
  implies the classifier (via `PassService.frontier_inside`), so existing
  ordinary producers keep working.
-/

set_option autoImplicit false

namespace Tile.ATAM.R5Service

variable {SL TT : Type} [DecidableEq SL] {U : System 3 SL}

/-- **Per-control frontier write census.**  For the job `(b, s)` on argument
`a`, every move `(p, t)` advertised by the service of control `ctrl` at any
phase `ph`, with any accumulated ledger `L`, is authorized at the exact cursor
`⟨ctrl, L, ph⟩`: either `p` is an ordinary cell of macroblock `b`, or the job
running at that cursor is a declared handoff actor at `p` for some delivery
edge `e`.  The classification may vary by cell, phase and ledger; nothing is
asserted about non-advertised `mayWrite` cells. -/
def ControlWriteCensus
    (M : Model U TT) (b : Macro) (s : Slot M.auxCount)
    (a : (M.family b s).Args)
    (ctrl : ((M.family b s).program a).Control) : Prop :=
  ∀ (L : Ledger 3)
    (ph : (((M.family b s).program a).pass ctrl).Phase)
    (p : Cell) (t : Tile3 SL),
    (p, t) ∈ ((M.family b s).service a ctrl).frontier ph →
      p ∈ (M.blk b).own ∨
      ∃ e : Edge, M.handoffActor b s (.running a ⟨ctrl, L, ph⟩) p e

section Census

variable {M : Model U TT} {b : Macro} {s : Slot M.auxCount}
variable {a : (M.family b s).Args}
variable {ctrl : ((M.family b s).program a).Control}

/-- **A census-covered frontier move has an actor.**  Splitting the census
disjunction: an ordinary cell is acted on with owner `.block b`
(`Model.acts_macro_of_mem_own`), a handoff action with owner `.handoff e`.
The running mode is exactly the cursor `⟨ctrl, L, ph⟩`. -/
theorem ControlWriteCensus.acts
    (H : ControlWriteCensus M b s a ctrl)
    (L : Ledger 3)
    (ph : (((M.family b s).program a).pass ctrl).Phase)
    {p : Cell} {t : Tile3 SL}
    (hfr : (p, t) ∈ ((M.family b s).service a ctrl).frontier ph) :
    ∃ o : SpatialOwner, M.Acts b s (.running a ⟨ctrl, L, ph⟩) p o := by
  rcases H L ph p t hfr with hown | ⟨e, he⟩
  · exact ⟨.block b, Model.acts_macro_of_mem_own hown⟩
  · exact ⟨.handoff e, he⟩

/-- **The ordinary footprint census implies the frontier census.**  If every
`mayWrite` cell of control `ctrl` is an ordinary cell of `b`, then every
advertised frontier move lies there (`PassService.frontier_inside`), so the
left disjunct holds at every ledger and phase.  This is the adapter that keeps
ordinary-ownership producers valid. -/
theorem controlWriteCensus_of_ordinary
    (hown : ∀ p ∈ (((M.family b s).program a).pass ctrl).mayWrite,
      p ∈ (M.blk b).own) :
    ControlWriteCensus M b s a ctrl :=
  fun _ ph p t hfr =>
    Or.inl (hown p (((M.family b s).service a ctrl).frontier_inside ph (p, t) hfr))

end Census

/-- **A running actor serves an advertised move.**  If job `(b, s)` is running
on `a` at cursor `c`, is authorized at `p` with spatial owner `o`
(`Model.Acts`, ordinary or handoff) in exactly that mode, and `(p, t)` is on
the frontier of the cursor's phase, then the job serves `(p, t)`.  Unlike
`serves_of_own`, the owner is not forced to be `.block b`. -/
theorem serves_of_acts
    {M : Model U TT} {w : World M} {b : Macro} {s : Slot M.auxCount}
    (a : (M.family b s).Args)
    (c : Cursor ((M.family b s).program a))
    {p : Cell} {t : Tile3 SL} {o : SpatialOwner}
    (hjob : w.jobs b s = .running a c)
    (hact : M.Acts b s (.running a c) p o)
    (hfr : (p, t) ∈ ((M.family b s).service a c.control).frontier c.phase) :
    Serves M w b s p t :=
  ⟨a, c, o, hjob, hact, hfr⟩

end Tile.ATAM.R5Service

#print axioms Tile.ATAM.R5Service.ControlWriteCensus.acts
#print axioms Tile.ATAM.R5Service.controlWriteCensus_of_ordinary
#print axioms Tile.ATAM.R5Service.serves_of_acts
