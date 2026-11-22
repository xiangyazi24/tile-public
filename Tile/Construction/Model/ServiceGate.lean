/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.ServiceInstallLayout

@[expose] public section


/-!
# R5 service model: one complete gate transaction (BOARD I2, milestone 1)

The first productive milestone of an earlier analysis §4: a single real gate
transaction against the real service API of `Tile.ATAM.R5Service`, before the
whole `Model` is assembled.  The transaction is one physical attachment, the
sender's final TDN gate tile of its outgoing chain `j : Fin 3` at
`gateCell n e.1 e.2`, followed by zero physical steps of bookkeeping.  The
chain index is a parameter of `outSlot`, `Fo`, `GateSeam`, `gateWorld` and
`gate_transaction` (chain 0 was the only case before; `Tile.Construction.Model.ServiceModel`
instantiates `j` with the chain of `gEdge`).

## The two-family fragment

Only two slots change:

* the sender's `Slot.outgoing j` (chain `j`, `slotSite j`) of `e.1`: it is
  running at a post-commit control whose pass writes the gate; placing the gate
  completes that pass with an outcome that `next` sends to a final result, so the
  job **retires** (`Cursor.step`, `PassProgram.Ready`, `Family.retire`);
* the receiver's `Slot.intake (receivingSide e)` of `destination e`: it is
  **activated** at its first control, initial ledger and start phase
  (`Activation.good_running`); its first pass owns the Q6SER first reader cell
  `readerCell n e.1 e.2` directly above the gate.

The records change at exactly one edge and one input: `publications e := v` and
`(obs (destination e)).input (receivingSide e) := v` (`gateWorld`).  Every other
job keeps its mode literally (`setJob_ne`) and stays good by locality
(`good_frame`).

## What is proved (all against the real `Family`/`JobMode.Good`/`Serves` API)

`gate_transaction` (headline), from a realized world with the sender running:

1. the gate move is served by the sender (`Serves`), via the real
   `PassService.frontier_exact`;
2. `M.publishedAt e v` holds after the step, and the new world's publication at
   `e` is exact (payload functionality);
3. **authenticated publication**: `R.represented slice st'.1 e.1 ≠ none`, from the
   sender job's `post → Committed` clause and `Representation.represented_mono`
   (`WorldAt.publication_authorized` at `e`);
4. `M.inputAt (destination e) (receivingSide e) v` holds, the new input record is
   exact, and its provenance is the edge `e` with that publication
   (`WorldAt.input_provenance` at the receiver, alternative (B) of
   `Tile.Construction.Chain.RetentionCommit.TransitServedAfterCommit`);
5. the sender job is retired and good; the receiver intake is running at its
   entry and good;
6. every other job keeps its mode and stays good;
7. `reader_served`: every enabled reader move at `readerCell` is served by the new
   intake job (the receiver owns the exposed handoff; the seam rule).

## Named open certificates (fields of `GateSeam`)

Each is a physical fact about the installed R5 stock that is not yet in Lean
because the platform label type is still a parameter (`Tile.Construction.Model.Witness`, "The
platform is a parameter").  None restates a conclusion above.

*Model wiring (`rfl` once `r5Model` is defined with these fields):*
`destination_eq`, `receivingSide_eq` (the layout's `destination`/`receivingSide`),
`publishedAt_of_receipt`/`receipt_of_publishedAt`/`gate_of_publishedAt` (the
job's keyed word receipt plus its placed gate tile is a publication; a
publication whose gate cell carries **this job's** gate tile carries the job's
keyed word; every publication occupies the gate cell; the gate is the
**placed** last TDN tile, not an exposed exit, the source analysis §1.4; the directions are
separate because the model's publication accepts the gate of either `TDN_12`
parity while one job places the gate of its own parity, and the keys and the
marker are parity-indexed too, an earlier analysis §B, so the reverse direction needs the
job's literal gate to pin the hidden parity),
`inputAt_iff` (at the receiving side, which has no seed-supplied input, the
input receipt is the publication receipt of the unique incoming edge
`Tile.Construction.Model.ServiceInstallLayout.incoming`; publication and input complete at the same
placement because the reader bonds onto the gate).  It is stated for this one
side only: a nonseed block next to the seed can hold seed-supplied inputs
(the source analysis §1.4 `seedInput`), so a model-wide "nonseed input = incoming
publication" would be false.

*Sender certificates.*
* `word_functional`: two keyed word receipts at one producible state name the
  same payload. Discharge: the word bits sit at fixed cells with bit-dependent
  tiles (`Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.inputReadCells`: `readGuard (bitAt I
  j)`), lengths are fixed (`Payload.length_eq`).
* `destination_word_before_gate`: at the sender's final (gate) control, the keyed
  word receipt of the delivered word is present.  This is a phase fact of the
  final TDN control, not argument backing: an outgoing job's arguments are backed
  by its launch receipt (I2-WORLD-PRODUCER.md §5), since its LIFT/TRAVEL/TDN
  work runs before the delivered key row exists.  Discharge: the key row is
  written by the earlier TDN work, so it is present whenever the cursor holds at
  the gate control.
* `gate_owned`, `gate_mayWrite`: the gate is in the sender's logical writer set
  and in its final TDN pass's writes. Discharge: `portOwn` (`gateCell_mem_portOwn`)
  once `blk` is built from the logical ownership of `Tile.Construction.Model.ServiceInstallLayout`.
* `gate_post`: the final TDN control is post-commit. Discharge: the outgoing
  family's `post := fun _ _ => True` (the source analysis §1.4).
* `gate_next`, `gate_completes`: placing the gate completes the final TDN pass
  with an outcome sent to a result. Discharge: the regionalized TDN driver's
  last station (`PassDriverTdnPass`), phase `Fin.last`.

*Receiver certificates.*
* `in_backed`: the intake arguments are backed by the complete receipt (word
  plus gate). Discharge: `IntakeArgs` = side and delivered word.
* `in_entry`, `in_init`: after the gate, the intake's first entry cut and initial
  ledger hold. Discharge:
  `Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.writer_entry_of_tdn12_run` (the
  `writerEntryCut` of the real Q6SER regional cut), transported along the installed label map.
* `in_start`, `in_reserve`, `in_pre`: the start phase is active, the reserve
  outside the first footprint is in the initial vacant ledger, and the intake is
  pre-commit (the source analysis §1.3: `post := False`). Discharge: finite checks on the
  intake program.
* `reader_owned`, `reader_mayWrite`: the reader cell is owned by the receiver and
  written by its first pass. Discharge: `readerCell_mem_portOwn`.

*Frame certificates.*
* `view`, `view_local`: every other family's waiting predicate, argument backing
  and cursor classifier read only a fixed finite view. Discharge: regionalized
  passes with halo views (the source analysis §1.5(b), §2.6 locality); global
  `Tile.Construction.Passes.Driver` adapters do not satisfy it.
* `gate_unobserved`: no other job's view contains the gate cell. Discharge: the
  finite observer census at the gate (the gate is a sender-owned port cell,
  `portOwn_disjoint`; its readers are the sender and the receiver intake only).

Non-vacuity: every certificate is a uniform statement about states and
programs; the premises of the conditional ones (`outCursor.Holds x`, the gate
enabled at `x`) are exactly the state the sender is in when it places the gate,
and none of them is the conclusion of the transaction.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceGate

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service
open Tile.Construction.Model.ServiceInstallLayout

variable {SL : Type} [DecidableEq SL] {TT : Type}

/-! ## 1. Positive keyed receipts -/

/-- A positive finite receipt: finitely many cells, each with its required tile. -/
structure Receipt (SL : Type) where
  /-- The required placements. -/
  cells : Finset (Cell × Tile3 SL)

/-- The receipt is present in a raw assembly. -/
def Receipt.Holds (K : Receipt SL) (X : RawAssembly 3 (GluePort SL)) : Prop :=
  ∀ m ∈ K.cells, X m.1 = some m.2

/-- A receipt completed by a gate tile. -/
def Receipt.withGate (K : Receipt SL) (G : Cell) (g : Tile3 SL) : Receipt SL :=
  ⟨insert (G, g) K.cells⟩

/-! ## 2. Locality and the frame of an unrelated job -/

section Frame

variable {S : System 3 SL}

/-- Two states agree on a finite view. -/
def AgreeOn (V : Finset Cell) (x y : S.State) : Prop := ∀ p ∈ V, x.1 p = y.1 p

/-- **Locality of a family** on a fixed finite view: its waiting predicate, its
argument backing and its cursor classifier (`Cursor.Holds`: reach, phase,
ledger frame) are determined, between producible states, by the view. -/
structure FamilyLocal (F : Family S) (V : Finset Cell) : Prop where
  /-- The waiting predicate reads only the view. -/
  idle : ∀ x y : S.State, S.Producible x → S.Producible y → AgreeOn V x y →
    F.idle x → F.idle y
  /-- Argument backing reads only the view. -/
  backed : ∀ a (x y : S.State), S.Producible x → S.Producible y → AgreeOn V x y →
    F.argsBacked a x → F.argsBacked a y
  /-- The cursor classifier reads only the view. -/
  holds : ∀ a (c : Cursor (F.program a)) (x y : S.State), S.Producible x →
    S.Producible y → AgreeOn V x y → c.Holds x → c.Holds y

end Frame

/-! ## 3. World updates -/

section Update

variable {S : System 3 SL} {M : Model S TT} {j : Fin 3}

/-- Replace the job of one slot. -/
def setJob (w : World M) (b₀ : Macro) (s₀ : Slot M.auxCount)
    (j : JobMode (M.family b₀ s₀)) : World M :=
  { w with
    jobs := fun b s =>
      Function.update (β := fun p : Macro × Slot M.auxCount => JobMode (M.family p.1 p.2))
        (fun p => w.jobs p.1 p.2) (b₀, s₀) j (b, s) }

/-- Record an authenticated input on one side of one block. -/
def setInput (w : World M) (b₀ : Macro) (s₀ : Side) (v : M.Payload) : World M :=
  { w with
    obs := Function.update w.obs b₀
      { w.obs b₀ with input := Function.update (w.obs b₀).input s₀ (some v) } }

/-- Record a publication on one edge. -/
def setPub (w : World M) (e : Edge) (v : M.Payload) : World M :=
  { w with publications := Function.update w.publications e (some v) }

/-- The sender's slot of outgoing chain `j`. -/
abbrev outSlot (M : Model S TT) (j : Fin 3) : Slot M.auxCount := .outgoing j

/-- The receiver's intake slot of edge `e`. -/
abbrev inSlot (M : Model S TT) (e : Edge) : Slot M.auxCount := .intake (receivingSide e)

/-- **The world after the gate transaction**: the publication of `e`, the input of
the receiving side, the sender's new job and the receiver's new job. -/
def gateWorld (w : World M) (e : Edge) (v : M.Payload)
    (jOut : JobMode (M.family e.1 (outSlot M j)))
    (jIn : JobMode (M.family (destination e) (inSlot M e))) : World M :=
  setJob (setJob (setInput (setPub w e v) (destination e) (receivingSide e) v) e.1 (outSlot M j)
    jOut) (destination e) (inSlot M e) jIn

theorem gateWorld_publications (w : World M) (e : Edge) (v : M.Payload)
    (jOut : JobMode (M.family e.1 (outSlot M j)))
    (jIn : JobMode (M.family (destination e) (inSlot M e))) :
    (gateWorld w e v jOut jIn).publications = Function.update w.publications e (some v) :=
  rfl

end Update

/-! ## 4. The gate seam certificates -/

section Seam

variable {S : System 3 SL}

/-- The sender's family of outgoing chain `j`. -/
abbrev Fo (M : Model S TT) (e : Edge) (j : Fin 3) : Family S := M.family e.1 (outSlot M j)

/-- The receiver's intake family. -/
abbrev Fi (M : Model S TT) (e : Edge) : Family S := M.family (destination e) (inSlot M e)

/-- **The certificates of one chain-`j` gate transaction** on edge `e` delivering
payload `v`, for the R5 layout at size `n`.  See the module docstring for the
meaning and planned discharge of every field. -/
structure GateSeam (M : Model S TT) (n : ℕ) (e : Edge) (v : M.Payload) (j : Fin 3) where
  /-- Wiring: the model's destination is the layout's. -/
  destination_eq : ∀ e', M.destination e' = destination e'
  /-- Wiring: the model's receiving side is the layout's. -/
  receivingSide_eq : ∀ e', M.receivingSide e' = receivingSide e'
  /-- The keyed word receipt of each payload on `e`. -/
  word : M.Payload → Receipt SL
  /-- The final TDN gate tile. -/
  gateTile : Tile3 SL
  /-- Wiring: the word receipt completed by this job's placed gate is a publication
  on `e`. -/
  publishedAt_of_receipt : ∀ v' (x : S.State),
    ((word v').withGate (gateCell n e.1 e.2) gateTile).Holds x.1 → M.publishedAt e v' x
  /-- Wiring: a publication on `e` whose gate cell carries this job's gate tile
  carries the job's word receipt (the gate tile pins the publication's hidden
  `TDN_12` parity to the job's; an earlier analysis §B). -/
  receipt_of_publishedAt : ∀ v' (x : S.State),
    M.publishedAt e v' x → x.1 (gateCell n e.1 e.2) = some gateTile → (word v').Holds x.1
  /-- Wiring: a publication on `e` occupies the gate cell (with the gate of either
  parity). -/
  gate_of_publishedAt : ∀ v' (x : S.State),
    M.publishedAt e v' x → x.1 (gateCell n e.1 e.2) ≠ none
  /-- Wiring: at the receiving side (which has no seed-supplied input), the input
  receipt is the publication of the unique incoming edge. -/
  inputAt_iff : ∀ v' (x : S.State),
    M.inputAt (destination e) (receivingSide e) v' x ↔
      M.publishedAt (incoming (destination e) (receivingSide e)) v' x
  /-- Keyed words are functional in the payload. -/
  word_functional : ∀ v' (x : S.State), S.Producible x →
    (word v).Holds x.1 → (word v').Holds x.1 → v' = v
  /-- The sender job's arguments. -/
  outArgs : (Fo M e j).Args
  /-- The sender job's cursor (at its final TDN control). -/
  outCursor : Cursor ((Fo M e j).program outArgs)
  /-- The gate is in the sender's logical writer set. -/
  gate_owned : gateCell n e.1 e.2 ∈ (M.blk e.1).own
  /-- The gate is written by the final TDN pass. -/
  gate_mayWrite : gateCell n e.1 e.2 ∈
    (((Fo M e j).program outArgs).pass outCursor.control).mayWrite
  /-- The final TDN control is post-commit. -/
  gate_post : (Fo M e j).post outArgs outCursor.control
  /-- **The delivered word before the gate**: at the gate control the keyed word
  of `v` is present (a phase fact of the final TDN control). -/
  destination_word_before_gate : ∀ x, S.Producible x → outCursor.Holds x → (word v).Holds x.1
  /-- The outcome of the final TDN pass. -/
  gateOutcome : (((Fo M e j).program outArgs).pass outCursor.control).Outcome
  /-- The sender's final result. -/
  gateResult : ((Fo M e j).program outArgs).Result
  /-- The final TDN outcome ends the sender's program. -/
  gate_next : ((Fo M e j).program outArgs).next outCursor.control gateOutcome =
    Sum.inr gateResult
  /-- Placing the gate completes the final TDN pass. -/
  gate_completes : ∀ (x : S.State) (hc : S.CanAttach x (gateCell n e.1 e.2) gateTile)
    (q' : (((Fo M e j).program outArgs).pass outCursor.control).Phase),
    S.Producible x → outCursor.Holds x →
    (((Fo M e j).program outArgs).pass outCursor.control).At q'
      (S.attachState x (gateCell n e.1 e.2) gateTile hc) →
    (((Fo M e j).program outArgs).pass outCursor.control).done q' = some gateOutcome
  /-- The receiver intake's arguments. -/
  inArgs : (Fi M e).Args
  /-- The intake arguments are backed by the complete receipt. -/
  in_backed : ∀ x : S.State,
    ((word v).withGate (gateCell n e.1 e.2) gateTile).Holds x.1 → (Fi M e).argsBacked inArgs x
  /-- After the gate, the intake's first entry cut holds. -/
  in_entry : ∀ (x : S.State) (hc : S.CanAttach x (gateCell n e.1 e.2) gateTile),
    S.Producible x → outCursor.Holds x → (word v).Holds x.1 →
    (((Fi M e).program inArgs).pass ((Fi M e).program inArgs).first).entry.Holds
      (S.attachState x (gateCell n e.1 e.2) gateTile hc)
  /-- After the gate, the intake's initial ledger holds. -/
  in_init : ∀ (x : S.State) (hc : S.CanAttach x (gateCell n e.1 e.2) gateTile),
    S.Producible x → outCursor.Holds x → (word v).Holds x.1 →
    ((Fi M e).program inArgs).init.Holds (S.attachState x (gateCell n e.1 e.2) gateTile hc).1
  /-- The intake's start phase is active. -/
  in_start : (((Fi M e).program inArgs).pass ((Fi M e).program inArgs).first).done
    (((Fi M e).program inArgs).pass ((Fi M e).program inArgs).first).start = none
  /-- The intake's reserve outside its first footprint is initially vacant. -/
  in_reserve : ∀ p ∈ ((Fi M e).service inArgs ((Fi M e).program inArgs).first).reserve,
    p ∉ (((Fi M e).program inArgs).pass ((Fi M e).program inArgs).first).mayWrite →
    p ∈ ((Fi M e).program inArgs).init.vacant
  /-- The intake's first control is pre-commit. -/
  in_pre : ¬ (Fi M e).post inArgs ((Fi M e).program inArgs).first
  /-- The reader cell is in the receiver's logical writer set. -/
  reader_owned : readerCell n e.1 e.2 ∈ (M.blk (destination e)).own
  /-- The reader cell is written by the intake's first pass. -/
  reader_mayWrite : readerCell n e.1 e.2 ∈
    (((Fi M e).program inArgs).pass ((Fi M e).program inArgs).first).mayWrite
  /-- The observation view of every job. -/
  view : (b : Macro) → Slot M.auxCount → Finset Cell
  /-- Every other family is local on its view. -/
  view_local : ∀ b s, (b, s) ≠ (e.1, outSlot M j) → (b, s) ≠ (destination e, inSlot M e) →
    FamilyLocal (M.family b s) (view b s)
  /-- No other job observes the gate cell. -/
  gate_unobserved : ∀ b s, (b, s) ≠ (e.1, outSlot M j) → (b, s) ≠ (destination e, inSlot M e) →
    gateCell n e.1 e.2 ∉ view b s

/-! ## 5. The headline -/

end Seam

end Tile.Construction.Model.ServiceGate
