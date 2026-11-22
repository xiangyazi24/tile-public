/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fan.OutApart
import Tile.Construction.Arm.RootApart
import Tile.Construction.Dispatch.RootPhysicalFields
import Tile.Construction.Arm.Geometry
import Tile.Construction.Intake.DeliveryPrefixStock

/-! # No outgoing occurrence of the source block on another bay sits on a delivery prefix site

`docs/r5-m3-proof.md` §7.2 (P9 + P14). This is the outgoing half of AMB-O ("OwnOtherRoleApart");
the receiver half is `Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart`.

Let `o` be an old occurrence registered as an outgoing occurrence `z` of owner
`x = sel.root.word.sender`, carried by a registered dispatch `d` on bay `b ≠ bay`
(`Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch` supplies `src, d,
b`). The registered root `d.source.root` has the bits, side, parity and frame of `sel.root`
(`registered_prospective_original_program`), hence its physical FAN program
(`registered_prospective_physical_program`).

* `pre = delivery ++ armMoves sel.root bay fork`.
* An arm site of bay `bay` carries an outgoing occurrence of `sel.root` on `bay`
  (`armMoves_O`); outgoing passes of different bays are apart (`o_cross_ne`, P9).
* A delivery site lies in the root box of height `17n+195`, or is a FAN site (height `17n+212`)
  (`delivery_rpt`, `fanMoves_rpt`). Every outgoing pass misses the first box; every pass but the
  OUT pass misses the second (`at_rpt_apart`); the OUT pass misses the FAN row
  (`Tile.Construction.Passes.Fan.OutApart.fan_cell_apart`, the coupled FAN/OUT level check).
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.OwnOutgoingPreApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef Occurrence NativeFrame SourcePiece
    StringMove)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingLegs (segAt)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At O_at)
open Tile.Construction.Dispatch.RootPhysicalFields (PhysicalProgramEq)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Equal FAN programs have equal FAN column bits. -/
theorem fanBeta_eq {ρ σ : Root} (hpe : PhysicalProgramEq ρ σ) :
    Tile.Construction.Passes.Fan.Consistent.fanBeta ρ =
        Tile.Construction.Passes.Fan.Consistent.fanBeta σ := by
  funext a
  unfold Tile.Construction.Passes.Fan.Consistent.fanBeta
  by_cases h : a < ρ.fanWord.bits.length
  · have h' : a < σ.fanWord.bits.length := by rw [← hpe.fanWordBits]; exact h
    rw [dif_pos h, dif_pos h', hpe.fanStateAt a, List.getElem_of_eq hpe.fanWordBits h]
  · have h' : ¬ a < σ.fanWord.bits.length := by rw [← hpe.fanWordBits]; exact h
    rw [dif_neg h, dif_neg h']

/-- **The FAN row of a root `σ` with the FAN program of `ρ` misses every OUT pass of `ρ`.** -/
theorem fan_apart_transfer {ρ σ : Root} (hpe : PhysicalProgramEq ρ σ)
    (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) :
    ∀ m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves σ bay, m.1 ≠ f.place a.1 := by
  intro m hm
  obtain ⟨q, hq, hc⟩ := Tile.Construction.Passes.Fan.OutApart.fan_move_cell σ bay hm
  rw [hq, ← hpe.fanFrame]
  rw [← hpe.fanParity, ← fanBeta_eq hpe, ← hpe.fanWordBits] at hc
  exact Tile.Construction.Passes.Fan.OutApart.fan_cell_apart hanch hcan bay b hs hA hout ha q hc

/-- **AMB-O, outgoing sources on another bay.** No old occurrence registered as an outgoing
occurrence of the source block on a bay `b ≠ bay` sits on a site of the delivery prefix
`pre sel bay fork`. -/
theorem outgoing_pre_apart (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ z : Occurrence, (cert.ancestry.registration o).source = .outgoing z →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      ∀ (src : cert.history.NonseedOccurrence)
          (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
        (b : Fin 3), (cert.ancestry.registration src).source = .dispatch d →
      O_at code hcode hseed d.source.root b z → b ≠ bay →
      (cert.history.placement o).position = a.1 → False := by
  intro a ha o z hreg hown src d b hsrc hO hb hpos
  rw [hreg] at hown
  change z.owner = sel.root.word.sender at hown
  have n := (cert.ancestry.registration o).node_eq
  rw [hreg] at n
  have hzp : z.position = a.1 := by
    have h1 := congrArg Prod.fst n
    simp only [AuthSource.move] at h1
    rw [h1, hpos]
  have hO' := hO
  obtain ⟨hanch', hcan', s, hs, idx, i, hA⟩ := hO
  have howner : d.source.root.word.sender = sel.root.word.sender := hA.2.1.symm.trans hown
  have hPE := Tile.Construction.Dispatch.RootPhysicalFields.registered_prospective_physical_program
      cert sel src d
    hsrc howner
  have hfr :=
      (Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
      cert sel
    src d hsrc howner).2.2.2
  have hturn : sel.root.frame.turn.val = s % 4 := by rw [← hfr]; exact hs
  have hm : z.localMove ∈ z.source.moves z.frame.turn := List.getElem_mem _
  have hsite : a.1 = z.frame.place z.localMove.1 := hzp.symm
  have hn := Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_n sel.canonical
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  · rcases Tile.Construction.Intake.DeliveryRootBox.delivery_rpt sel bay a hd with hr | hf
    · rw [hn] at hr
      exact Tile.Construction.Arm.RootApart.at_rpt_apart sel.anchored hA hm howner hturn
          (Or.inl le_rfl) hr
        hsite
    · by_cases hout : segAt b idx = .out
      · exact fan_apart_transfer hPE hanch' hcan' bay b hs hA hout hm a hf hsite
      · have hr := Tile.Construction.Intake.DeliveryRootBox.fanMoves_rpt sel.anchored bay a hf
        rw [hn] at hr
        exact Tile.Construction.Arm.RootApart.at_rpt_apart sel.anchored hA hm howner hturn
          (Or.inr ⟨hout, le_rfl⟩) hr hsite
  · obtain ⟨y, hOy, hypos, -⟩ :=
      Tile.Construction.Arm.Geometry.armMoves_O sel.anchored sel.canonical bay fork harm
    exact Tile.Construction.Arm.CrossBay.o_cross_ne hOy hO' howner (by rw [hfr]) (Ne.symm hb)
      (hypos.trans hzp.symm)

end Tile.Construction.Intake.OwnOutgoingPreApart

#print axioms Tile.Construction.Intake.OwnOutgoingPreApart.fanBeta_eq
#print axioms Tile.Construction.Intake.OwnOutgoingPreApart.fan_apart_transfer
#print axioms Tile.Construction.Intake.OwnOutgoingPreApart.outgoing_pre_apart
