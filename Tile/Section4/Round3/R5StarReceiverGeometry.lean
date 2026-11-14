/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarChainFactsOfEnvelope

/-!
# TdnFrameLanding: the receiver geometry of the TDN.12 → Q6 handoff

`docs/r5-transport-proof.md` §2.4 (TdnFrameLanding, LanePlace) and §4.3 "[OL, 4 cases]": the
named premise `R5StarChainFactsOfEnvelope.ReceiverGeometry` holds (`receiverGeometry`).

Route. At the TDN.12 handoff of the chain of bay `bay` of `ρ` the source is `tdnRoute w 11 p`
on the last leg of the chain, so

* the delivered word is `w.write _`, whose sender is `w.sender = ρ.word.sender` (clause O1 of
  `O_at`), and a receiver context's sender is `(incoming r.receiver r.side).1 =
  r.receiver + sideStep r.side` (`ReceiverContext.sender_eq`);
* the delivered frame is `x.frame.shift (0, 17, -7)`, whose turn is the leg frame's turn
  `(ℓ.j + s) % 4`; the last leg of chain `k = chainId bay` has `ℓ.j = k` (`tdn_leg_j`), and the
  root frame turn is `s % 4 = cbpFrameIndex ρ.side = -ρ.side` (`Root.frame_eq`); the receiver
  context's first frame has turn `r.side + 2`.

So `r.side + 2 = k - ρ.side`, and the face step of the chain's exit segment
`segDir (outSide ρ.side k)` is `sideStep r.side` (`exit_step`: one check on each of the
`4 · 3` pairs (side, bay) of compass directions). No placement or lane-cell injectivity is used:
the sender block is carried by the word, the side by the frame turn.

With it `first_decode_legality` has the exact type of `I2Open.first_decode_legality` and no
premise.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarReceiverGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarOutgoingEnvelope R5StarOutgoingLegs
open R5StarOutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)
open R5StarOutgoingSource.Dispatch (Root)
open FanStructuralWord (chainId)
open CarriedWord (outSide)
open R5StarOutgoingSource.PaperStatic (Certificate Valid)

/-- The last leg of the chain of bay `bay` turns by the chain index `chainId bay ∈ {0, 1, 3}`. -/
theorem tdn_leg_j (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    (legAt n bay idx).j = chainId bay := by
  legcases bay idx h <;> first | rfl | (exfalso; simp_all) | simp_all [chainId]

/-- **The exit step** (the four compass cases of §4.3): if the receiver's turn `t + 2` is the
chain turn `k + (-d)` of a root on side `d`, the face step of the chain's exit segment is the
receiver's side step. -/
theorem exit_step (d : Fin 4) (bay : Fin 3) (t : Fin 4)
    (ht : (t + 2 : Fin 4).val = (chainId bay + (CBPElbow.cbpFrameIndex d).val) % 4) :
    (CarriedWordSelection.segDir (outSide d (chainId bay))).step =
      R5ServiceInstallLayout.sideStep t := by
  revert ht
  fin_cases d <;> fin_cases bay <;> fin_cases t <;> decide

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- At a TDN → Q6 handoff of `O[ρ,bay]` the occurrence is on the chain's TDN leg, at its leg frame. -/
theorem tdn_at {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {w : R5StarOutgoingSource.WordVersion}
    {pass : Fin 12} {p : Bool} {frame : NativeFrame}
    (hcl : Clause code.tiles.length ρ bay s idx i ⟨w, .tdn pass p⟩ frame (segAt bay idx)) :
    segAt bay idx = .tdn ∧ frame = fr code.tiles.length ρ bay s idx i := by
  cases hseg : segAt bay idx <;> rw [hseg] at hcl
  · obtain ⟨-, -, hkind, -⟩ := hcl
    simp at hkind
  · obtain ⟨-, h | h | h⟩ := hcl <;> obtain ⟨-, ⟨q, hkind⟩, -⟩ := h <;> simp at hkind
  · obtain ⟨-, -, ⟨q, hkind⟩, -⟩ := hcl
    simp at hkind
  · obtain ⟨run, hrun, -⟩ := hcl
    simp at hrun
  · obtain ⟨-, h, q, hkind, -⟩ := hcl
    simp at hkind
  · exact ⟨rfl, hcl.1⟩

/-- **ReceiverGeometry** (TdnFrameLanding, §2.4/§4.3): the receiver block handed by TDN.12 of the
chain of bay `bay` of `ρ` is one `segDir (outSide ρ.side (chainId bay))` step from the sender
block. -/
theorem receiverGeometry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    R5StarChainFactsOfEnvelope.ReceiverGeometry code hcode hseed := by
  intro ρ bay x r hO target
  obtain ⟨-, -, s, hs, idx, i, hidx, hsend, -, -, hcl⟩ := hO
  obtain ⟨w, pass, p, hsrc, -⟩ := R5StarReceiverInput.handoff_q6 target
  have hctx : x.source.context = ⟨w, .tdn pass p⟩ := by rw [hsrc]; rfl
  rw [hctx] at hcl hsend
  obtain ⟨hseg, hfr⟩ := tdn_at hcl
  rw [hsrc] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp at target
  · simp only [Option.some.injEq, HandoffTarget.q6.injEq] at target
    obtain ⟨hw, -, hf⟩ := target
    have hsender : r.original.sender = ρ.word.sender := by rw [← hw]; exact hsend
    have hturn : r.side + 2 = x.frame.turn := congrArg NativeFrame.turn hf.symm
    rw [hfr] at hturn
    have hk : (CBPElbow.cbpFrameIndex ρ.side).val = s % 4 := by rw [← ρ.frame_eq]; exact hs
    have ht : (r.side + 2 : Fin 4).val = (chainId bay + (CBPElbow.cbpFrameIndex ρ.side).val) % 4 := by
      rw [hturn, hk, Nat.add_mod_mod]
      show ((legAt code.tiles.length bay idx).j + s) % 4 = _
      rw [tdn_leg_j _ bay hidx hseg]
    rw [exit_step ρ.side bay r.side ht, ← hsender, r.sender_eq]
    rfl

/-- **`I2Open.first_decode_legality`**, exact type, no premise. -/
theorem first_decode_legality :
    ∀ (certificate : Certificate), Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          R5StarAdm0.SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented Paper.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented Paper.GridLayout.slice after.1 x =
              some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented Paper.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile :=
  R5StarChainFactsOfEnvelope.first_decode_legality receiverGeometry

end Tile.Section4.Round3.R5StarReceiverGeometry

#print axioms Tile.Section4.Round3.R5StarReceiverGeometry.tdn_leg_j
#print axioms Tile.Section4.Round3.R5StarReceiverGeometry.exit_step
#print axioms Tile.Section4.Round3.R5StarReceiverGeometry.receiverGeometry
#print axioms Tile.Section4.Round3.R5StarReceiverGeometry.first_decode_legality
