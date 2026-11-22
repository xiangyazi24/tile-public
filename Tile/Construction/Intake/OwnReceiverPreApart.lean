/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.OwnReceiverApart
import Tile.Construction.Intake.ProspectiveWordCoupling
import Tile.Construction.Intake.DeliveryPrefixStock

/-! # No receiver occurrence of the source block sits on a delivery prefix site

`docs/r5-m3-proof.md` §7.2 (same-owner intake versus SELECT/dispatch and versus `Oₓᵧ`) and §7.5.
This is the receiver half of AMB-O ("OwnOtherRoleApart").

Let `o` be an old occurrence registered as a receiver role `r` of a context `c` whose receiver is
the source block `x = sel.root.word.sender`. The TAKE's registered C′/D′ ancestor fixes the
winning context `c₀` with `ScriptRole c₀ sel.role` (`select_station_ancestor`), and its claim.

* `c.side = c₀.side`: `c = c₀` (`context_unique_any`); the SELECT continuation and the trunk miss
  `r` (`delivery_ne_own`).
* otherwise a claim/RET/C′/D′ role would give a second claim of the same block
  (`retCd_own_claim`, `claim_context_unique_any`), contradicting the sides; a non-claim intake
  role misses the SELECT continuation and the trunk by the side band (`delivery_ne_losing`).
* every receiver role misses the outgoing arm (`arm_ne_role`).
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.OwnReceiverPreApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry
open Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Construction.Progress.CaseClaimNoEntry (IsRetCd retCd_own_claim)
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **AMB-O, receiver sources.** No old occurrence registered as a receiver role of the source
block sits on a site of the delivery prefix `pre sel bay fork`. -/
theorem receiver_pre_apart (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ (c : ReceiverContext code) (r : ReceiverRole hcode hseed c),
      (cert.ancestry.registration o).source = .receiver c r →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      (cert.history.placement o).position = a.1 → False := by
  intro a ha o c r hreg hown hpos
  rw [hreg] at hown
  change c.receiver = sel.root.word.sender at hown
  have n := (cert.ancestry.registration o).node_eq
  rw [hreg] at n
  have hp : a.1 = r.move.1 := by
    have h1 := congrArg Prod.fst n
    simp only [AuthSource.move] at h1
    rw [h1, hpos]
  obtain ⟨src, c0, idx, -, hcd, hw, hs, ho, hf⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry sel.take
        sel.role sel.choice
      sel.take_reg
  have hsr : ScriptRole hcode hseed c0 sel.role := ⟨hw, hs, ho, hf⟩
  have h0 : c0.receiver = sel.root.word.sender := by
    rw [sel.root_sender, ← sel.receiver_eq]
    have h1 : sel.role.word.sender = c0.receiver :=
      congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender hw
    have h2 : sel.role.word.sender = sel.context.receiver :=
      congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender sel.word_eq
    exact h1.symm.trans h2
  obtain ⟨q0, -, hq0⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry src c0 (.cd idx) hcd
        trivial
  have hrec : c.receiver = c0.receiver := hown.trans h0.symm
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  · by_cases hside : c.side = c0.side
    · have hc := Tile.Construction.Progress.ContextUnique.context_unique_any cert.ancestry hreg hq0
        hrec hside
      subst hc
      exact Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_own sel bay c hsr r a hd
          hp
    · by_cases hrc : IsRetCd r ∨ IsClaim r
      · obtain ⟨q, hq⟩ := retCd_own_claim cert.ancestry hreg hrc
        exact hside (congrArg ReceiverContext.side
          (Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any cert.ancestry
              hq hq0 hrec))
      · have hi : IsIntake r := by
          cases r <;> simp_all [IsRetCd, IsIntake, IsClaim]
        have hnc : ¬IsClaim r := fun h => hrc (Or.inr h)
        exact Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_losing sel bay c0 c hsr
            r hrec hside hi
          hnc a hd hp
  · exact Tile.Construction.Arm.OwnReceiverApart.arm_ne_role sel.anchored sel.canonical bay fork c
      hown r a
      harm hp

end Tile.Construction.Intake.OwnReceiverPreApart

#print axioms Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart
