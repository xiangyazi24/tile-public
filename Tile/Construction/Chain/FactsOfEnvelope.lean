/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Transport.SenderPrime
import Tile.Construction.Passes.Out.OutgoingEnvelope
import Tile.Construction.Passes.Lift.Word

/-!
# The chain facts of the sender induction from the outgoing envelope `O`

`Tile.Construction.Transport.SenderPrime.ChainFacts` is instantiated by the root-indexed invariant
`Tile.Construction.Passes.Out.OutgoingEnvelope.O_at` (transport proof §2.3): its entry (`o_entry`),
its step (`o_step`, with the LIFT₁ word facts W3 supplied by `Tile.Construction.Passes.Lift.Word`),
its owner clause and its envelope (`o_envelope`), and at the TDN.12 → Q6 handoff the delivered word
(`wFin`, §1.6) rewritten to the spent `outMarks` word of the pristine content with the bay's chain
digits (`render_congr` across the `RenderedEq` of `CanonicalRoot`).

The one remaining geometric fact of the handoff — the receiver block handed by TDN.12 is the face
neighbour of the sender block across the chain's exit side (TdnFrameLanding/LanePlace, §2.4 and
§4.3 "[OL, 4 cases]") — is the named premise `ReceiverGeometry`, owned by the envelope lane.

With it, `travelSourceEncoded` discharges the residual of `first_decode_legality`
(`Tile.Construction.Invariant.FirstDecodeReduced.first_decode_legality_of`):
`first_decode_legality`.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.FactsOfEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks
    outSide digVal sTarget)
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Transport.SenderPrime Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. W3 in the envelope's form -/

/-- `Lift1Output` from `Tile.Construction.Passes.Lift.Word.lift1_word`. -/
theorem lift1Output : Lift1Output := by
  intro c mk hc hs hdig
  have hk : c.dig ≠ (true, false) := by
    intro h
    rw [h] at hdig
    simp [digVal] at hdig
  have hcb : sTarget (digVal c.dig) < c.cb.length := by
    rw [hc.1]
    rcases hdig with h | h | h <;> rw [h] <;> decide
  exact (Tile.Construction.Passes.Lift.Word.lift1_word c mk hs hk hcb).1

/-- `Lift1Key` from `Tile.Construction.Passes.Lift.Word.lift1_routeKey`. -/
theorem lift1Key : Lift1Key := by
  intro c mk hc hs hdig
  have hk : c.dig ≠ (true, false) := by
    intro h
    rw [h] at hdig
    simp [digVal] at hdig
  have hcb : sTarget (digVal c.dig) < c.cb.length := by
    rw [hc.1]
    rcases hdig with h | h | h <;> rw [h] <;> decide
  exact Tile.Construction.Passes.Lift.Word.lift1_routeKey c mk hs hk hcb

/-! ## 2. The delivered word -/

/-- Spending respects rendered equality. -/
theorem renderedEq_spent {c c' : Content} (h : Tile.Construction.Transport.RenderFields.RenderedEq c
    c') (k : ℕ) :
    Tile.Construction.Transport.RenderFields.RenderedEq
        (Tile.Construction.Chain.Word.spentContent k c) (Tile.Construction.Chain.Word.spentContent k
        c') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, by simp [Tile.Construction.Chain.Word.spentContent, h3], h4, h5⟩

/-- The chain content `cK ρ bay` of a canonical root renders like the pristine content with the
bay's chain digits. -/
theorem renderedEq_cK {ρ : Root} (hC : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ)
    (bay : Fin 3) :
    Tile.Construction.Transport.RenderFields.RenderedEq (cK ρ bay)
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode (chainDigits bay)
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) := by
  obtain ⟨dig, h1, -, h3, h4, h5⟩ := hC
  exact ⟨h1, rfl, h3, h4, h5⟩

/-- **The word handed to Q6 by TDN.12 of the chain of bay `bay`** is the spent `outMarks` word of
the pristine content with the chain digits, at the root's record `chosen + 1` on the root's side. -/
theorem original_of_handoff {ρ : Root} {bay : Fin 3} {x : Occurrence} {r : ReceiverContext code}
    (hO : O_at code hcode hseed ρ bay x)
    (target : x.source.handoff x.frame = some (.q6 r.original true r.firstFrame)) :
    r.original.bits = true :: bits (render (Tile.Construction.Chain.Word.spentContent (chainId bay)
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode (chainDigits bay)
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)))
      (outMarks ρ.side (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode
          (chainDigits bay)
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (ρ.chosen.val + 1))) := by
  obtain ⟨-, hC, s, -, idx, i, -, -, -, -, hcl⟩ := hO
  obtain ⟨w, pass, p, hsrc, hbits⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have hctx : x.source.context = ⟨w, .tdn pass p⟩ := by rw [hsrc]; rfl
  rw [hctx] at hcl
  have hw : w.bits = wFin ρ bay := by
    cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx <;> rw [hseg] at hcl
    · obtain ⟨-, -, hkind, -⟩ := hcl
      simp at hkind
    · obtain ⟨-, h | h | h⟩ := hcl <;> obtain ⟨-, ⟨q, hkind⟩, -⟩ := h <;> simp at hkind
    · obtain ⟨-, -, ⟨q, hkind⟩, -⟩ := hcl
      simp at hkind
    · obtain ⟨run, hrun, -⟩ := hcl
      simp at hrun
    · obtain ⟨-, h, q, hkind, -⟩ := hcl
      simp at hkind
    · obtain ⟨-, h, q, -, hw⟩ := hcl
      exact hw
  rw [hbits, hw]
  unfold wFin
  rw [Tile.Construction.Transport.RenderFields.render_congr
      (renderedEq_spent (renderedEq_cK hC bay) (chainId bay))]
  rfl

/-! ## 2b. The OUT exit along the chain (for `ActualHeadHasBinder`, transport proof §4.4) -/

/-- **OutExited**: the occurrence is still in the OUT family, or the chain has left OUT through an
actual `OutExit` of the bay word (`bterm` → LIFT₁ is the only handoff out of OUT). -/
def OutExited (ρ : Root) (bay : Fin 3) (x : Occurrence) : Prop :=
  (∃ (side : Fin 4) (odd : Bool), x.source.context.kind = .out side odd) ∨
  ∃ w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion, w.bits = wOut ρ bay ∧
    Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit w ρ.side (!ρ.fanParity))

/-- At the FAN gate the chain enters OUT. -/
theorem outExited_entry {φ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {x : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor φ x) (ρ : Root)
        (bay : Fin 3) :
    OutExited ρ bay x := by
  left
  have hg := h.graph
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at hg
  split at hg
  next root live bay' word side odd column trace hb hx =>
    exact ⟨side, odd, by rw [hx]; rfl⟩
  next => exact hg.elim

/-- Every outgoing source edge keeps `OutExited`: the run context is kept, or the edge is a handoff;
the only handoff out of the OUT family is `bterm`'s, which carries its `OutExit` on the bay word. -/
theorem outExited_step {x y : Occurrence}
    (e : Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor x y)
    {ρ : Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) (hx : OutExited ρ bay x) :
    OutExited ρ bay y := by
  rcases Tile.Construction.Passes.Out.OutgoingParity.sourceGraph_local_or_handoff e.graph with
      hctx | hhand
  · rcases hx with ⟨side, odd, hk⟩ | hr
    · exact Or.inl ⟨side, odd, by rw [← hctx]; exact hk⟩
    · exact Or.inr hr
  · rcases hx with ⟨side, odd, hk⟩ | hr
    · right
      obtain ⟨-, -, s, -, idx, i, -, -, -, -, hcl⟩ := hO
      -- the OUT clause of `O` at `x`
      have hout : x.source.context.kind = .out ρ.side (!ρ.fanParity) ∧
          x.source.context.word.bits = wOut ρ bay := by
        cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx <;> rw [hseg] at hcl
        · obtain ⟨-, -, hkind, hbits⟩ := hcl
          exact ⟨hkind, hbits⟩
        · obtain ⟨-, h | h | h⟩ := hcl <;> obtain ⟨-, ⟨q, hkind⟩, -⟩ := h <;>
            (rw [hk] at hkind; simp at hkind)
        · obtain ⟨-, -, ⟨q, hkind⟩, -⟩ := hcl
          rw [hk] at hkind; simp at hkind
        · obtain ⟨run, hrun, -⟩ := hcl
          rw [hrun] at hk; simp at hk
        · obtain ⟨-, h, q, hkind, -⟩ := hcl
          rw [hk] at hkind; simp at hkind
        · obtain ⟨-, h, q, hkind, -⟩ := hcl
          rw [hk] at hkind; simp at hkind
      -- the OUT piece with a handoff is `bterm`
      generalize hsrc : x.source = piece at hhand hout
      cases piece with
      | bterm w side' odd' exit =>
        have hk' : side' = ρ.side ∧ odd' = !ρ.fanParity := by
          have := hout.1
          simp [SourcePiece.context] at this
          exact this
        obtain ⟨rfl, rfl⟩ := hk'
        exact ⟨w, hout.2, ⟨exit⟩⟩
      | outStation w side' odd' col hcol => simp [SourcePiece.handoff] at hhand
      | outExtra w side' odd' exit => simp [SourcePiece.handoff] at hhand
      | _ => simp [SourcePiece.context] at hout
    · exact Or.inr hr

/-! ## 3. The receiver geometry of the handoff (named premise, envelope lane) -/

/-- **ReceiverGeometry** (transport proof §2.4 LanePlace, §4.3 "[OL, 4 cases]"): the receiver whose
HEAD is handed by TDN.12 of the chain of bay `bay` of `ρ` has its block one `segDir (outSide ρ.side
(chainId bay))` step from the sender block, i.e. the sender block is the face neighbour of the
receiver block across the chain's exit side. -/
def ReceiverGeometry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (ρ : Root) (bay : Fin 3) (x : Occurrence) (r : ReceiverContext code),
    O_at code hcode hseed ρ bay x →
    x.source.handoff x.frame = some (.q6 r.original true r.firstFrame) →
    Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
        (outSide ρ.side (chainId bay))).step r.receiver =
      ρ.word.sender

/-! ## 4. The chain facts -/

/-- **`ChainFacts` from the envelope `O`** and the receiver geometry of the handoff. -/
def chainFacts (hgeo : ReceiverGeometry code hcode hseed) : ChainFacts code hcode hseed where
  O ρ bay x := ∃ b : Fin 3, b.val = bay ∧ O_at code hcode hseed ρ b x ∧ OutExited ρ b x
  entry φ x h hA hC := by
    obtain ⟨b, hb⟩ := o_entry h hA hC
    exact ⟨b.val, b, rfl, hb, outExited_entry h _ b⟩
  step ρ bay x y e := by
    rintro ⟨b, hb, hO, hx⟩
    exact ⟨b, hb, o_step lift1Output lift1Key e hO, outExited_step e hO hx⟩
  owner ρ bay x := by
    rintro ⟨b, -, ⟨-, -, s, -, idx, i, -, hsend, -⟩, -⟩
    exact hsend
  envelope ρ bay x := by
    rintro ⟨b, -, hO, -⟩
    exact o_envelope ⟨ρ, b, hO⟩
  handoff ρ bay x r := by
    rintro ⟨b, -, hO, -⟩ target
    refine ⟨chainDigits b, chainId b, original_of_handoff hO target, ?_⟩
    rw [Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits]
    exact hgeo ρ b x r hO target

/-- The chain facts carry `O_at` and `OutExited`. -/
theorem O_of_chainFacts (hgeo : ReceiverGeometry code hcode hseed) {ρ : Root} {bay : ℕ}
    {x : Occurrence}
    (h : (chainFacts hgeo).O ρ bay x) :
    ∃ b : Fin 3, b.val = bay ∧ O_at code hcode hseed ρ b x ∧ OutExited ρ b x := h

/-! ## 5. The field -/

/-- **`TravelSourceEncoded`** from the envelope and the receiver geometry. -/
theorem travelSourceEncoded (hgeo : ReceiverGeometry code hcode hseed)
    (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate) :
    Tile.Construction.Invariant.FirstDecodeReduced.TravelSourceEncoded code hcode hseed :=
  Tile.Construction.Transport.SenderPrime.travelSourceEncoded (chainFacts hgeo) htemp valid

/-- **The exact type of `I2Open.first_decode_legality`** from the receiver geometry of the handoff
(every code), through `Tile.Construction.Invariant.FirstDecodeReduced.first_decode_legality_of`. -/
theorem first_decode_legality
    (hgeo : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1),
      ReceiverGeometry code hcode hseed) :
    ∀ (certificate : Certificate), Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice after.1 x =
              some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented
                  Tile.Construction.Encoding.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile :=
  Tile.Construction.Invariant.FirstDecodeReduced.first_decode_legality_of
    (fun _certificate valid _ _ _ _ _ _ _ code hcode h1 hseed =>
      travelSourceEncoded (hgeo code hcode hseed) h1 valid)

end

#print axioms lift1Output
#print axioms lift1Key
#print axioms original_of_handoff
#print axioms outExited_entry
#print axioms outExited_step
#print axioms chainFacts
#print axioms travelSourceEncoded
#print axioms first_decode_legality

end Tile.Construction.Chain.FactsOfEnvelope
