/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Chain.FactsOfEnvelope
import Tile.Construction.Tower.DecoratedCommit

/-!
# `ActualHeadHasBinder` at every actual incoming HEAD (transport proof §4.4, consumer 3)

`docs/r5-m4-proof.md` §1 ActualHeadHasBinder: every registered HEAD occurrence of a receiver
context `c` has an encoded canonical input `(p, s)` whose LIVE segment carries an `f` mark (the
binding set of `recTile p` across `segDir s` is nonempty), and its source tile is already
represented one `segDir s` step from the receiver in the HEAD's finite past.

* seed HEAD: the exposed port's mask (`SeedQ6Anchor.active`, `r5Mask`) is the `any (≠ n)` of the
  seed record's segment; the source is the seed block (`seed_source_represented`);
* delivered HEAD: the TDN.12 word of the chain of bay `bay` of root `ρ` (`original_of_handoff`,
  `encodes_delivered`); the chain left OUT through an `OutExit` of the bay word (`OutExited`), so by
  W2-halt (`Tile.Construction.Passes.Out.Word.outExit_halt`) the LIVE segment `codeTab (chosen+1)
  (outSide …)` is active; the source is the sender Commit of the FAN gate's root (`DispatchInv`),
  moved into the HEAD's past.

Stated under the named premise `ReceiverGeometry` of the chain facts (the receiver block of the
handoff), as the field consumers are.
-/

set_option autoImplicit false

namespace Tile.Construction.Head.Binder

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (bindingSet markAt Mark)
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks outSide digVal)
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Prefix.DecoderWitness
  Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit
      Tile.Construction.Transport.SenderPrime Tile.Construction.Tower.DecoratedCommit
  Tile.Construction.Chain.FactsOfEnvelope Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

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

/-- An active segment of a real record has an `f` mark. -/
theorem f_of_active (r : ℕ) (hr : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4)
    (h : (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode r s).any
        (fun x => decide (x ≠ Mark.n)) =
      true) :
    ∃ j : Fin code.tiles.length,
      markAt code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code r hr)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j =
        Mark.f := by
  rw [List.any_eq_true] at h
  obtain ⟨m, hm, hne⟩ := h
  rw [List.mem_iff_getElem] at hm
  obtain ⟨j, hj, rfl⟩ := hm
  have hlen : (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode r s).length =
      code.tiles.length := by
    rw [Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode r hr s,
        List.length_ofFn]
  have hjn : j < code.tiles.length := hlen ▸ hj
  have hmem := (Tile.Construction.Select.CarriedWordSelection.takeable_iff_mem_bindingSet code hcode
      r hr s ⟨j, hjn⟩).mp
    (by simpa using hne)
  exact (Tile.Construction.Encoding.SideEncoder.exists_f_iff code hcode _ _).mpr ⟨_, hmem⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **ActualHeadHasBinder.** -/
theorem actualHeadHasBinder (hgeo : ReceiverGeometry code hcode hseed)
    (ancestry : AuthenticatedAncestry raw) (head : history.NonseedOccurrence)
    (c : ReceiverContext code) (col : Fin c.original.bits.length) (idx : Fin (c.q6Moves col).length)
    (hreg : (ancestry.registration head).source = .receiver c (.q6 col idx))
    (hcol : col.val = 0) (hidx : idx.val = 0) :
    ∃ (p : ℕ) (s : Fin 4)
      (h : Tile.Construction.Select.Payload.Encodes code hcode
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 c.original.bits p s),
      (∃ j : Fin code.tiles.length,
        markAt code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p h.1)
            (Tile.Construction.Select.CarriedWordSelection.segDir s) j =
          Mark.f) ∧
      ∃ past : history.FinitePast head,
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            past.state.1
          (Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir s).step
              c.receiver) =
          some (Tile.Construction.Select.CarriedWordSelection.recTile code p h.1) := by
  obtain ⟨past⟩ := history.finitePast_nonempty head
  rcases ancestry.source_edge head with hinit | ⟨parent, href, hedge⟩
  · -- the seed HEAD
    rw [hreg] at hinit
    obtain ⟨anchor, hword, hrecv, -, -, -, -, -, -, -⟩ := hinit
    have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        c.original.bits ((nativeSeedInput code hseed).tileId + 1)
        (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch) := by
      rw [hword]; exact Tile.Construction.Seed.Receiver.seed_word_encodes code hcode hseed
          anchor.branch
    refine ⟨_, _, hEnc, ?_, past, ?_⟩
    · apply f_of_active
      have hact := anchor.active
      change Tile.Construction.Seed.Input.r5Mask code hcode (nativeSeedInput code hseed).tileId
          anchor.branch = true
        at hact
      unfold Tile.Construction.Seed.Input.r5Mask at hact
      simpa [bne_iff_ne] using hact
    · rw [hrecv, Tile.Construction.Seed.Receiver.seed_recTile code hcode hseed hEnc.1]
      exact Tile.Construction.Seed.Receiver.seed_source_represented code hcode hseed anchor.branch
          past.state
        (Or.inl (past.run.toFiniteProduces (simulator code hcode hseed)))
  · have hpc : ParentOf raw parent head := href
    have hedge0 := hedge
    rw [hreg] at hedge hedge0
    generalize hps : (ancestry.registration parent).source = ps at hedge hedge0
    cases hedge with
    | receiver _ before _ edge =>
      exfalso
      cases edge <;> omega
    | outgoingReceiver θo _ _ _ target _ _ _ _ =>
      -- the chain feeding the HEAD
      have hinvθ := inv_all (chainFacts hgeo) ancestry parent
      rw [hps] at hinvθ
      obtain ⟨ρ, bay, φ, φd, hφ, hroot, hancφ, hO⟩ := hinvθ
      obtain ⟨b, -, hOat, hex⟩ := O_of_chainFacts hgeo hO
      have hbits := original_of_handoff hOat target
      have hgeo' := hgeo ρ b θo c hOat target
      -- the sender Commit of the root
      have hinvφ := inv_all (chainFacts hgeo) ancestry φ
      rw [hφ] at hinvφ
      change DispatchInv raw φ φd.source.root at hinvφ
      rw [hroot] at hinvφ
      obtain ⟨-, hC, a, ha, haeq, b', hb', w, hback⟩ := hinvφ
      rw [← haeq] at hbits
      have hEnc := encodes_delivered (chainDigits b) (chainId b) a ρ.side ha hbits
      rw [Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits] at hEnc
      refine ⟨a, outSide ρ.side (chainId b), hEnc, ?_, past, ?_⟩
      · -- the binder, from the OUT exit of the bay word
        rcases hex with ⟨side, odd, hk⟩ | ⟨wd, hwd, ⟨exit⟩⟩
        · exfalso
          obtain ⟨w', pass, p, hsrc, -⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6
              target
          rw [hsrc] at hk
          simp [Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.context] at hk
        · have hn : (cK ρ b).n = code.tiles.length := canonical_n (code := code) (hcode := hcode)
            hOat.2.1
          have hlt : ρ.chosen.val < ρ.content.n := ρ.chosen.isLt
          have hseg : ((cK ρ b).tab (ρ.chosen.val + 1) (outSide ρ.side (digVal (cK ρ b).dig))).any
              (fun x => decide (x ≠ Mark.n)) = true := by
            by_contra hfalse
            have hfalse' : ((cK ρ b).tab (ρ.chosen.val + 1)
                (outSide ρ.side (digVal (cK ρ b).dig))).any
                  (fun x => decide (x ≠ Mark.n)) = false := by
              cases h : ((cK ρ b).tab (ρ.chosen.val + 1) (outSide ρ.side (digVal (cK ρ b).dig))).any
                (fun x => decide (x ≠ Mark.n))
              · rfl
              · exact absurd h hfalse
            have hempty := Tile.Construction.Passes.Out.Word.outExit_halt (side := ρ.side)
                (odd := !ρ.fanParity) wd (cK ρ b)
              (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)) (ρ.chosen.val + 1) hwd
              (framed_cK ρ b) (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ hlt)
              (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ hlt) (Nat.succ_pos _)
                  (by rw [cK_n]; exact hlt)
              hfalse'
            exact hempty.false exit
          -- the segment of the root content is the code's segment
          rw [digVal_cK] at hseg
          obtain ⟨dig, hRE⟩ := hOat.2.1
          have htab : (cK ρ b).tab (ρ.chosen.val + 1) (outSide ρ.side (chainId b)) =
              Tile.Construction.Select.CarriedWordSelection.codeTab code hcode (ρ.chosen.val + 1)
                  (outSide ρ.side (chainId b)) :=
            hRE.2.2.2.2 (ρ.chosen.val + 1) (outSide ρ.side (chainId b)) (Nat.succ_pos _) hlt
          rw [htab, ← haeq] at hseg
          exact f_of_active a ha _ hseg
      · -- the represented source: the root's Commit in the HEAD's past
        have hback' : BackedBelow raw head w := hback.trans (hancφ.tail hpc)
        have hsub : Configuration.IsSubconfiguration past.state.1 finish.1 := past_sub head past
        have hw := (w.of_present past.state hsub (present_past hback' past)).represented_eq
        rw [hgeo', ← hb']
        exact hw

end

#print axioms f_of_active
#print axioms actualHeadHasBinder

end Tile.Construction.Head.Binder
