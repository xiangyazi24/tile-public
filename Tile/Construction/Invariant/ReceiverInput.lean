/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.Source

/-!
# The actual input word of an authenticated receiver

`docs/r5-m1m2-proof.md` §2.4 (AnchoredQ6Input): a receiver HEAD is fed either by its
own exposed native seed port or by its own new TDN.12 parent; in the latter case the
actual TDN suffix is reversed to the TRAVEL route that launched it.  This file proves
the word part of that reversal on the exact authenticated source graph of one history.

* `tdn_output`: every TDN pass is the identity on bits (`Engine.delta (.tdn _)` copies).
* `handoff_q6`: only the twelfth TDN route hands a word to Q6, and the handed word has
  the TDN word's bits.
* `handoff_tdn`: a handoff into a TDN pass comes from an earlier TDN route (same bits)
  or from a TRAVEL route whose key's receiver is TDN (bits = the TRAVEL output).
* `tdn_from_travel`: every registered TDN-pass occurrence carries the bits written by an
  actual strictly earlier registered TRAVEL route occurrence that hands off to TDN.
* `receiver_input`: every registered receiver context is either `SeedAnchored` (word,
  receiving block and side of an exposed native seed branch), or its original word is the
  output bits of an actual
  strictly earlier registered TRAVEL route occurrence handing off to TDN.

All proofs are inversions of the closed constructors `AuthSourceEdge`, `SourceGraph`,
`PieceJoin` and `SourcePiece.handoff`, with strong induction on the history's birth
rank along the authenticated parent (`AuthenticatedAncestry.source_edge`).  No word
shape, completion, world or future event is assumed.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.ReceiverInput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece RunContext RunKind
    WordVersion NativeFrame
  Engine HandoffTarget)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. TDN passes copy their word -/

private theorem tdn_bitRun (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    ∀ w : List Bool,
      Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta (.tdn j))
          (Engine.initial (.tdn j)) w =
        (w, Engine.initial (.tdn j))
  | [] => rfl
  | b :: w => by
      have h := tdn_bitRun j w
      simp only [Engine.initial] at h ⊢
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, Engine.delta, h]

/-- A TDN pass writes exactly the bits it reads. -/
theorem tdn_output (j : Tile.Construction.Passes.Tdn.Core.Pass) (w : List Bool) :
    Engine.output (.tdn j) w = w := by
  unfold Engine.output
  rw [tdn_bitRun j w]

/-! ## 2. Handoff inversions -/

/-- **Only TDN.12 hands a word to Q6**, and that word has the TDN word's bits. -/
theorem handoff_q6 {piece : SourcePiece} {frame : NativeFrame} {word : WordVersion}
    {parity : Bool} {frame' : NativeFrame}
    (h : piece.handoff frame = some (.q6 word parity frame')) :
    ∃ (w : WordVersion) (pass : Fin 12) (p : Bool),
      piece = .tdnRoute w pass p ∧ word.bits = w.bits := by
  cases piece with
  | tdnRoute w pass p =>
      refine ⟨w, pass, p, rfl, ?_⟩
      simp only [SourcePiece.handoff] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, HandoffTarget.q6.injEq] at h
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output, tdn_output]
  | travelRoute w p mode key live =>
      simp only [SourcePiece.handoff, Tile.Construction.Passes.Out.OutgoingSource.travelReceiver]
          at h
      split at h <;> simp at h
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | tdmRoute w pass mode p =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | copy w p pass mode =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | _ => simp [SourcePiece.handoff] at h

/-- **A handoff into a TDN pass** comes from a TDN route (bits unchanged) or from a
TRAVEL route whose key's receiver is TDN (bits are the TRAVEL output). -/
theorem handoff_tdn {piece : SourcePiece} {frame : NativeFrame} {ctx : RunContext}
    {frame' : NativeFrame} (h : piece.handoff frame = some (.outgoing ctx frame'))
    {j : Fin 12} {p : Bool} (hk : ctx.kind = .tdn j p) :
    (∃ (w : WordVersion) (pass : Fin 12) (q : Bool),
        piece = .tdnRoute w pass q ∧ ctx.word.bits = w.bits) ∨
    (∃ (w : WordVersion) (par : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
        (key : Tile.Construction.Travel.TrvKey.Key)
        (live : Tile.Construction.Travel.TrvControl.finalKey
          (Engine.finalState (.travel mode) w.bits) = some (.live key)),
        piece = .travelRoute w par mode key live ∧
        (∃ pass, Tile.Construction.Travel.TrvKey.receiver key = .tdn pass) ∧
        ctx.word.bits = Engine.output (.travel mode) w.bits) := by
  cases piece with
  | tdnRoute w pass q =>
      left
      refine ⟨w, pass, q, rfl, ?_⟩
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output, tdn_output]
      · simp at h
  | travelRoute w par mode key live =>
      right
      refine ⟨w, par, mode, key, live, rfl, ?_⟩
      simp only [SourcePiece.handoff, Tile.Construction.Passes.Out.OutgoingSource.travelReceiver]
          at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · rename_i pass hrec
        simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        refine ⟨⟨pass, hrec⟩, ?_⟩
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output]
  | bterm w side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | lift1 w par key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | copy w par pass mode =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp at h
  | tdmRoute w pass mode q =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
  | _ => simp [SourcePiece.handoff] at h

/-! ## 3. Source pieces of a TDN pass -/

/-- A source piece of TDN kind is a TDN station or a TDN route. -/
theorem tdn_piece {piece : SourcePiece} {j : Fin 12} {p : Bool}
    (hk : piece.context.kind = .tdn j p) :
    (∃ (w : WordVersion) (c : Fin w.bits.length), piece = .tdnStation w j p c) ∨
    (∃ w : WordVersion, piece = .tdnRoute w j p) := by
  cases piece <;> simp [SourcePiece.context] at hk
  · obtain ⟨rfl, rfl⟩ := hk
    exact Or.inl ⟨_, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hk
    exact Or.inr ⟨_, rfl⟩

/-- A serial predecessor's PRE-choice refinement exists only between OUT stations. -/
private theorem not_pending_tdn {parent child : Occurrence} {j : Fin 12} {p : Bool}
    (hk : child.source.context.kind = .tdn j p) :
    ¬ Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement parent child := by
  intro hpend
  unfold Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement at hpend
  rcases tdn_piece hk with ⟨w, c, hc⟩ | ⟨w, hc⟩ <;>
    · rw [hc] at hpend
      cases hb : parent.source <;> simp only [hb] at hpend

/-- A FAN-to-OUT join enters an OUT station, never a TDN pass. -/
private theorem not_dispatch_tdn
    {parent : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {child : Occurrence} {j : Fin 12} {p : Bool}
    (hk : child.source.context.kind = .tdn j p) :
    ¬ Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin parent child := by
  intro hjoin
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at hjoin
  split at hjoin
  · rcases tdn_piece hk with ⟨w, c, hc⟩ | ⟨w, hc⟩ <;> simp_all
  · exact hjoin

/-- Within a TDN pass, every nonserial join keeps the same word and pass. -/
private theorem pieceJoin_tdn {before after : SourcePiece}
    (hjoin : Tile.Construction.Passes.Out.OutgoingSource.PieceJoin before after)
    {j : Fin 12} {p : Bool} (hk : after.context.kind = .tdn j p) :
    before.context.kind = .tdn j p ∧ before.context.word = after.context.word := by
  cases hjoin <;> simp_all [SourcePiece.context]

/-! ## 4. TDN words come from an actual TRAVEL route -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- The authenticated parent of a nonseed occurrence is strictly earlier. -/
private theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

/-- The conclusion of `tdn_from_travel`: an actual strictly earlier registered TRAVEL
route occurrence, handing off to TDN, wrote exactly these bits. -/
def TravelOrigin (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    (bits : List Bool) : Prop :=
  ∃ (origin : history.NonseedOccurrence) (tr : Occurrence) (w : WordVersion)
    (par : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) = some (.live key)),
    history.rank origin < history.rank child ∧
    (ancestry.registration origin).source = .outgoing tr ∧
    tr.source = .travelRoute w par mode key live ∧
    (∃ pass, Tile.Construction.Travel.TrvKey.receiver key = .tdn pass) ∧
    bits = Engine.output (.travel mode) w.bits

private theorem travelOrigin_mono (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence} {bits : List Bool}
    (hlt : history.rank parent < history.rank child) (h : TravelOrigin ancestry parent bits) :
    TravelOrigin ancestry child bits := by
  obtain ⟨origin, tr, w, par, mode, key, live, hr, rest⟩ := h
  exact ⟨origin, tr, w, par, mode, key, live, lt_trans hr hlt, rest⟩

/-- **Every registered TDN occurrence carries an actual earlier TRAVEL output.** -/
theorem tdn_from_travel (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (r : Occurrence) (j : Fin 12) (p : Bool),
      (ancestry.registration child).source = .outgoing r →
      r.source.context.kind = .tdn j p →
      TravelOrigin ancestry child r.source.context.word.bits := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro r j p hsrc hk
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | dispatchOutgoing before after edge =>
        exact absurd edge.graph (not_dispatch_tdn hk)
    | outgoing before after edge =>
        rw [← hn] at ih
        cases edge.graph with
        | serial hsource _ _ _ =>
            rw [← hsource] at hk ⊢
            exact travelOrigin_mono ancestry hlt
              (ih _ hlt parent rfl before j p hps hk)
        | pending _ _ refine _ =>
            exact absurd refine (not_pending_tdn hk)
        | join hjoin _ _ _ _ =>
            obtain ⟨hk', hword⟩ := pieceJoin_tdn hjoin hk
            rw [← hword]
            exact travelOrigin_mono ancestry hlt
              (ih _ hlt parent rfl before j p hps hk')
        | handoff target _ _ _ =>
            rcases handoff_tdn target hk with ⟨w, pass, q, hb, hbits⟩ |
                ⟨w, par, mode, key, live, hb, hrec, hbits⟩
            · have hk' : before.source.context.kind = .tdn pass q := by
                rw [hb]; rfl
              have hw : before.source.context.word.bits = w.bits := by
                rw [hb]; rfl
              rw [hbits, ← hw]
              exact travelOrigin_mono ancestry hlt
                (ih _ hlt parent rfl before pass q hps hk')
            · exact ⟨parent, before, w, par, mode, key, live, hlt, hps, hb, hrec, hbits⟩

/-! ## 5. The receiver's original word -/

/-- A receiver context anchored at an exposed native seed branch: its original word,
receiving block and incoming side are those of that literal seed branch. -/
def SeedAnchored (context : ReceiverContext code) : Prop :=
  ∃ anchor : SeedQ6Anchor code hcode hseed,
    context.original = seedQ6Word code hcode hseed anchor.branch ∧
    context.receiver = seedQ6Receiver code hseed anchor.branch ∧
    context.side = Tile.Construction.Model.ServiceInstallLayout.opp
        (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch)

/-- **The actual input of a registered receiver.**  Its original word is the literal
word of an exposed native seed anchor, or the output of an actual strictly earlier
registered TRAVEL route occurrence that hands off to the TDN chain ending at this
receiver's Q6 HEAD. -/
theorem receiver_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (context : ReceiverContext code)
      (role : ReceiverRole hcode hseed context),
      (ancestry.registration child).source = .receiver context role →
      SeedAnchored (hcode := hcode) (hseed := hseed) context ∨
      TravelOrigin ancestry child context.original.bits := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro context role hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    cases role with
    | q6 column index =>
        obtain ⟨anchor, hword, hrecv, hside, -⟩ := hinit
        exact Or.inl ⟨anchor, hword, hrecv, hside⟩
    | _ => simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiver _ before _ _ =>
        rw [← hn] at ih
        rcases ih _ hlt parent rfl context before hps with hseedw | horigin
        · exact Or.inl hseedw
        · exact Or.inr (travelOrigin_mono ancestry hlt horigin)
    | outgoingReceiver before _ _ _ target _ _ _ _ =>
        right
        obtain ⟨w, pass, q, hb, hbits⟩ := handoff_q6 target
        have hk : before.source.context.kind = .tdn pass q := by
          rw [hb]; rfl
        have hw : before.source.context.word.bits = w.bits := by
          rw [hb]; rfl
        rw [hbits, ← hw]
        exact travelOrigin_mono ancestry hlt
          (tdn_from_travel ancestry parent before pass q hps hk)

end

#print axioms tdn_output
#print axioms handoff_q6
#print axioms handoff_tdn
#print axioms tdn_from_travel
#print axioms receiver_input

end Tile.Construction.Invariant.ReceiverInput
