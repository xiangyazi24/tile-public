/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectCube
import Tile.Section4.Round3.MacroSeedR5Word
import Tile.Section4.Round3.CarriedWordSelection
import Tile.Section4.Round3.R5StarRenderFields

/-! # The dispatch half of `DispatchOutgoingEnvelope`: root anchoring

Every native dispatch occurrence (ALIGN/PACE rows, extras and returns, the nine
FUP passes, the FAN trunk, head and gates) is a piece of one `Dispatch.Root`.
The only edge into dispatch is `AuthSourceEdge.selectDispatch`, which fixes that
root's word, sender, side, parity and frame to the anchored SELECT return it
continues (`anchoredRoot_entry`). Every dispatch source edge keeps the root
(`root_of_successor`: serial, pending refinement, every `PieceJoin` constructor
and the FAN branch all name the same root).

So the dispatch invariant of `R5StarEnvelopeInduction.DispatchOutgoingEnvelope` is
`AnchoredRoot`, and the structure reduces (`dispatchOutgoingEnvelope_of`) to

* `DispatchCube`: OPEN, static: every piece of an anchored root lies in the
  receiver cube (paper: RECEIVER-ENVELOPE §7, the dispatch box
  `[-32L-77,11]×[-a+20,-a+17n+230]×[-60,74]` in the SELECT frame);
* `OutgoingFromDispatch`: OPEN: an outgoing invariant created at an anchored
  FAN gate, closed under outgoing source edges, with the outgoing envelope.

`registrationEnvelope_of_static` composes this with the proved receiver and
SELECT cube lemmas.

**Canonical content (2026-10-17, `docs/r5-outgoing-envelope-proof.md` §§4–5).**
`AnchoredRoot` leaves the root's counter and probe digits free, while the TRAVEL
pass count of a stage is its working counter plus one and the TDN notch depth is
tight (`RetentionR5Notch.notch_is_tdn12`). So the outgoing entry also assumes
`CanonicalRoot` (the root content is `codeContent` with `seedCB n`/`seedProbe n`),
and `RootsCanonical` (every registered dispatch occurrence has a canonical root) is
a separate history residual, owned by the sender induction.

**Rendered equality (2026-10-17, `docs/r5-transport-proof.md` §0.1 item 5, §1.7).** `Content.tab` is
total and `render` reads it only on records `1..n`, so no source record constrains `root.content`
literally; `CanonicalRoot` asks for `R5StarRenderFields.RenderedEq` with `codeContent` (same record
count, digits, counters, probe and tables on `1..n`), which by `render_congr` gives the same words. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Section4.Round3.R5StarDispatchAnchor
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator

open R5StarOutgoingSource.Dispatch (Root SourcePiece PieceJoin)

/-- A dispatch root continuing an anchored SELECT return: exactly the data
fixed by `AuthSourceEdge.selectDispatch`. -/
def AnchoredRoot (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (root : Root) : Prop :=
  ∃ (context : ReceiverContext code) (before : SelectReturnRole),
    before.word = context.selectWord ∧ before.side = context.selectSide ∧
    before.odd = false ∧ before.frame = context.selectFrame hcode hseed ∧
    root.word.bits = before.exit.output ∧ root.word.sender = before.word.sender ∧
    root.side = before.side ∧ root.parity = before.odd ∧ root.frame = before.frame

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The SELECT→dispatch edge creates an anchored root. -/
theorem anchoredRoot_entry {ref : R5StarOutgoingSource.EntryRef} {before : SelectReturnRole}
    {choice : R5StarOutgoingSource.EntryRef} {after : R5StarOutgoingSource.Dispatch.Occurrence}
    (hedge : AuthSourceEdge (code := code) (hcode := hcode) (hseed := hseed) ref
      (.selectReturn before choice) (.dispatch after))
    (hb : R5StarEnvelopeInduction.SelectReturnAnchored code hcode hseed before) :
    AnchoredRoot code hcode hseed after.source.root := by
  cases hedge with
  | selectDispatch _ _ _ root phase column trace piece body last word sender job version anchor
      side parity frame phaseZero columnZero first pending =>
    obtain ⟨context,hw,hsd,ho,hf⟩ := hb
    rw [piece]
    exact ⟨context,_,hw,hsd,ho,hf,word,sender,side,parity,frame⟩

/-- Every piece join stays inside one root. -/
theorem join_root {a b : SourcePiece} (h : PieceJoin a b) : a.root = b.root := by
  cases h <;> rfl

theorem pending_root {parent child : R5StarOutgoingSource.Dispatch.Occurrence}
    (h : R5StarOutgoingSource.Dispatch.PendingRefinement parent child) :
    parent.source.root = child.source.root := by
  unfold R5StarOutgoingSource.Dispatch.PendingRefinement at h
  split at h
  next root phase c before root' phase' c' after hp hc =>
    rw [hp, hc]
    exact h.1
  next => exact h.elim

theorem branch_root {parent child : R5StarOutgoingSource.Dispatch.Occurrence}
    (h : R5StarOutgoingSource.Dispatch.FanBranch parent child) :
    parent.source.root = child.source.root := by
  unfold R5StarOutgoingSource.Dispatch.FanBranch at h
  split at h
  next root live root' live' bay hp hc =>
    rw [hp, hc]
    exact h.1
  next => exact h.elim

/-- Every dispatch source edge keeps the root. -/
theorem root_of_successor {before after : R5StarOutgoingSource.Dispatch.Occurrence}
    (h : R5StarOutgoingSource.Dispatch.SourceSuccessor before after) :
    before.source.root = after.source.root := by
  obtain g := h.graph
  cases g with
  | serial source _ _ => rw [source]
  | pending _ refine _ => exact pending_root refine
  | join join _ _ _ => exact join_root join
  | fanBranch branch => exact branch_root branch

/-- The owner of a dispatch occurrence is its root's sender. -/
theorem owner_eq (r : R5StarOutgoingSource.Dispatch.Occurrence) :
    r.owner = r.source.root.word.sender := by
  rcases r with ⟨ref,parent,source,index,choice,ce⟩
  cases source <;> rfl

/-- OPEN, static: every piece of an anchored dispatch root is in the owner's cube. -/
def DispatchCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ role : R5StarOutgoingSource.Dispatch.Occurrence, AnchoredRoot code hcode hseed role.source.root →
    Blocks.blockIndex (ReprR5.blockScale code.tiles.length) role.position =
      Paper.GridLayout.slice.embed role.owner

/-- **Canonical root content**: the root content renders as `codeContent` with the seed's
counters and probe (`MacroSeedR5Word.seedCB`, `seedProbe`); the digits are free (FAN writes them).
Rendered equality (`R5StarRenderFields.RenderedEq`), not literal equality: `render` never reads
`tab` outside the records `1..n`. -/
def CanonicalRoot (code : CanonicalTargetCode 2) (hcode : code.Valid) (root : Root) : Prop :=
  ∃ dig : Bool × Bool, R5StarRenderFields.RenderedEq root.content
    (CarriedWordSelection.codeContent code hcode dig
      (MacroSeedR5Word.seedCB code.tiles.length) (MacroSeedR5Word.seedProbe code.tiles.length))

/-- OPEN (history; owner: the sender induction, `docs/r5-sender-fibre-proof.md`
SenderWord with `cb := seedCB n`, `probe := seedProbe n`): every registered
dispatch occurrence has a canonical root. -/
def RootsCanonical (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  R5StarEnvelopeInduction.RegisteredCanon code hcode hseed
    (fun r => CanonicalRoot code hcode r.source.root)

/-- OPEN: the outgoing half, entered only at a gate of an anchored canonical dispatch root. -/
structure OutgoingFromDispatch (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  O : R5StarOutgoingSource.Occurrence → Prop
  outgoing_entry : ∀ (before : R5StarOutgoingSource.Dispatch.Occurrence)
    (after : R5StarOutgoingSource.Occurrence),
    R5StarOutgoingSource.Dispatch.OutgoingSuccessor before after →
    AnchoredRoot code hcode hseed before.source.root →
    CanonicalRoot code hcode before.source.root → O after
  outgoing_step : ∀ before after : R5StarOutgoingSource.Occurrence,
    R5StarOutgoingSource.SourceSuccessor before after → O before → O after
  outgoing_envelope : ∀ role : R5StarOutgoingSource.Occurrence, O role →
    R5StarRootOwnership.EnvelopeAt code.tiles.length role.owner True role.position

/-- **`DispatchOutgoingEnvelope` from the dispatch cube and the outgoing half.** -/
def dispatchOutgoingEnvelope_of (cube : DispatchCube code hcode hseed)
    (out : OutgoingFromDispatch code hcode hseed) :
    R5StarEnvelopeInduction.DispatchOutgoingEnvelope code hcode hseed where
  D := fun r => AnchoredRoot code hcode hseed r.source.root ∧ CanonicalRoot code hcode r.source.root
  O := out.O
  C := fun r => CanonicalRoot code hcode r.source.root
  entry := fun _ _ _ _ hedge hb hc => ⟨anchoredRoot_entry hedge hb, hc⟩
  dispatch_step := fun _ _ h hb => (root_of_successor h) ▸ hb
  outgoing_entry := fun before after edge hb => out.outgoing_entry before after edge hb.1 hb.2
  outgoing_step := out.outgoing_step
  dispatch_cube := fun role hb => cube role hb.1
  outgoing_envelope := out.outgoing_envelope

/-- **`RegistrationEnvelope` from the two remaining static/outgoing leaves.** -/
theorem registrationEnvelope_of_static (cube : DispatchCube code hcode hseed)
    (out : OutgoingFromDispatch code hcode hseed) (roots : RootsCanonical code hcode hseed) :
    R5StarRootOwnership.RegistrationEnvelope code hcode hseed :=
  R5StarSelectCube.registrationEnvelope_of_dispatch (dispatchOutgoingEnvelope_of cube out) roots

end Tile.Section4.Round3.R5StarDispatchAnchor

#print axioms Tile.Section4.Round3.R5StarDispatchAnchor.anchoredRoot_entry
#print axioms Tile.Section4.Round3.R5StarDispatchAnchor.join_root
#print axioms Tile.Section4.Round3.R5StarDispatchAnchor.root_of_successor
#print axioms Tile.Section4.Round3.R5StarDispatchAnchor.owner_eq
#print axioms Tile.Section4.Round3.R5StarDispatchAnchor.dispatchOutgoingEnvelope_of
#print axioms Tile.Section4.Round3.R5StarDispatchAnchor.registrationEnvelope_of_static
