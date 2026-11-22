/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.InteriorLift
import Tile.Construction.Race.Contact
import Tile.Construction.Intake.Parents
import Tile.Construction.Intake.PreEntryScript
import Tile.Construction.Prefix.InteriorGeometry

/-!
# SourceRegistration: births whose raw parent is an APEX role or the claim

For a receiver context `r`, the APEX bridge roles `apex k` and the centre claim are framed
RACE55 serial roles (frame `2`, side `r.side`).  The whole-U* contact of these roles is
`Tile.Construction.Race.Contact` (`apex_positive_contact`, `apex54_positive_contact`,
`claim_positive_contact`): every positive bond is the role's input face, or the exact
successor tile on the successor's input face.  This module turns that into the receiver
contact `Tile.Construction.Select.InteriorLift.ReceiverContact` of each role:

* the input face of `apex (k+1)` looks at `apex k`; the input face of `apex 0` looks at the
  last PROBE fork of the terminal row (`Tile.Construction.Intake.Parents.apex_zero_eq`,
  `probeLast`); the input face of the claim looks at `apex 54`.  Each is the role's source
  predecessor cell, hence blocked;
* the successor tile sits at the successor role's site: `apex k → apex (k+1)` by the race
  offsets (`Tile.Construction.Intake.TailRuns.geo_out`), `apex 54 → claim` at the centre
  (`apexOff_last`), `claim → ret 0` directly above the centre
  (`Tile.Construction.Intake.PreEntryScript.ret_moves_cons`).

`receiver_interior` then admits every birth whose registered parent is `apex k` or the claim
(`raw_apex_admitted`, `raw_claim_admitted`).  No stock or table enumeration; the only finite
checks are the two direction maps on four sides.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.ApexClaimRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell
open Tile.Construction.Race.Race55Source (aIn aOut sIn)
open Tile.Construction.Race.Labels (theta raceTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. Direction maps -/

/-- The RACE55 face map of frame `2` is the RET/lane direction map `rotD 2`. -/
theorem theta_two (s : Fin 4) (d : Direction 3) : theta 2 s d =
    Tile.Construction.Return.RetNativeJ.rotD 2 s d := by
  fin_cases s <;> rcases d with ⟨a, sign⟩ <;> fin_cases a <;> cases sign <;> rfl

/-- The lane's southward face is the frame-2 image of the race `ym`. -/
theorem turn_ym (s : Fin 4) :
    Tile.Construction.Family.OwnedFrame.turnJ (s + 2) Race55Source.ym =
        Tile.Construction.Return.RetNativeJ.rotD 2 s Race55Source.ym := by
  fin_cases s <;> rfl

theorem aIn_succ (k : ℕ) (hk : k + 1 < 55) :
    aIn ⟨k + 1, hk⟩ = (aOut ⟨k, by omega⟩).opposite :=
  (Tile.Construction.Race.Contact.apex_link k hk).symm

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 2. Sites of the APEX bridge and the claim -/

theorem apex_site (r : ReceiverContext code) (k : Fin 55) :
    (ReceiverRole.apex k : ReceiverRole hcode hseed r).move.1 =
      Position.translate (r.centre hcode hseed)
        (Tile.Construction.Return.RetNativeJ.rotP 2 r.side
            (Tile.Construction.Intake.TailConcrete.apexOff k)) := rfl

/-- The output face of `apex k` looks at `apex (k+1)`. -/
theorem apex_next_site (r : ReceiverContext code) (k : ℕ) (hk : k + 1 < 55) :
    nbr (ReceiverRole.apex ⟨k, by omega⟩ : ReceiverRole hcode hseed r).move.1
        (Tile.Construction.Return.RetNativeJ.rotD 2 r.side (aOut ⟨k, by omega⟩)) =
      (ReceiverRole.apex ⟨k + 1, hk⟩ : ReceiverRole hcode hseed r).move.1 := by
  have hgeo := Tile.Construction.Intake.TailRuns.geo_out ⟨k, by omega⟩
  rw [Tile.Construction.Intake.TailRuns.offN_eq ⟨k, by omega⟩] at hgeo
  have hoff : Tile.Construction.Intake.TailConcrete.apexOff ⟨k + 1, hk⟩ =
      Tile.Construction.Intake.TailConcrete.apexOff ⟨k, by omega⟩ + (aOut ⟨k, by omega⟩).step := by
    rw [← Tile.Construction.Intake.TailRuns.offN_eq ⟨k + 1, hk⟩]
    exact hgeo.symm
  rw [apex_site, apex_site, hoff, Tile.Construction.Return.RetNativeJ.rotP_add]
  simp only [nbr, Position.translate, Tile.Construction.Return.RetNativeJ.rotD_step]
  abel

/-- The input face of `apex (k+1)` looks at `apex k`. -/
theorem apex_back_site (r : ReceiverContext code) (k : ℕ) (hk : k + 1 < 55) :
    nbr (ReceiverRole.apex ⟨k + 1, hk⟩ : ReceiverRole hcode hseed r).move.1
        (Tile.Construction.Return.RetNativeJ.rotD 2 r.side (aIn ⟨k + 1, hk⟩)) =
      (ReceiverRole.apex ⟨k, by omega⟩ : ReceiverRole hcode hseed r).move.1 := by
  rw [aIn_succ k hk, Tile.Construction.Return.CdInstalledRepair.rotD_opposite, ← apex_next_site r k
      hk]
  exact nbr_nbr_opposite _ _

/-- One lane step south of `v + (31,2,0)` is the fork cell `v + (31,1,0)`. -/
theorem fork_below (v : Position 3) :
    nbr (Position.translate v (Tile.Checker.TreeStock.pos 31 2 0)) Race55Source.ym =
      Position.translate v (Tile.Checker.TreeStock.pos 31 1 0) := by
  have hstep : Race55Source.ym.step = Tile.Checker.TreeStock.pos 0 (-1) 0 := by
    funext a
    fin_cases a <;> rfl
  simp only [nbr, hstep]
  funext a
  fin_cases a
  · change (0 : ℤ) + (v 0 + 31) = v 0 + 31
    omega
  · change (-1 : ℤ) + (v 1 + 2) = v 1 + 1
    omega
  · change (0 : ℤ) + (v 2 + 0) = v 2 + 0
    omega

/-- The input face of `apex 0` looks at the terminal row's last PROBE fork. -/
theorem apex_zero_back_site (r : ReceiverContext code) :
    nbr (ReceiverRole.apex 0 : ReceiverRole hcode hseed r).move.1
        (Tile.Construction.Return.RetNativeJ.rotD 2 r.side (aIn 0)) =
      (Tile.Construction.Intake.Parents.probeLast r r.height).1 := by
  rw [Tile.Construction.Intake.Parents.apex_zero_eq]
  have h0 : aIn 0 = Race55Source.ym := rfl
  rw [h0, ← turn_ym r.side]
  change nbr (r.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.turn Race55Source.ym) = _
  rw [Tile.Construction.Prefix.InteriorGeometry.place_nbr]
  change r.place _ = r.place _
  congr 1
  exact fork_below _

/-- The input face of the claim looks at `apex 54`. -/
theorem claim_back_site (r : ReceiverContext code) :
    nbr (ReceiverRole.claim : ReceiverRole hcode hseed r).move.1
        (Tile.Construction.Return.RetNativeJ.rotD 2 r.side Race55Source.ym) =
      (ReceiverRole.apex ⟨54, by omega⟩ : ReceiverRole hcode hseed r).move.1 := by
  rw [apex_site]
  have hlast : Tile.Construction.Intake.TailConcrete.apexOff ⟨54, by omega⟩ =
      Direction.step Race55Source.ym :=
    Tile.Construction.Intake.TailConcrete.apexOff_last
  rw [hlast]
  change nbr (r.centre hcode hseed) _ = _
  simp only [nbr, Position.translate, Tile.Construction.Return.RetNativeJ.rotD_step]
  abel

/-- The output face of `apex 54` looks at the claim. -/
theorem apex54_next_site (r : ReceiverContext code) :
    nbr (ReceiverRole.apex ⟨54, by omega⟩ : ReceiverRole hcode hseed r).move.1
        (Tile.Construction.Return.RetNativeJ.rotD 2 r.side Race55Source.ym).opposite =
      (ReceiverRole.claim : ReceiverRole hcode hseed r).move.1 := by
  rw [← claim_back_site r]
  exact nbr_nbr_opposite _ _

/-- The first RET move is the RACE55 `start 0` tile directly above the claim. -/
theorem ret_first (r : ReceiverContext code) :
    ∃ h : 0 < (r.retMoves hcode hseed).length,
      (r.retMoves hcode hseed).get ⟨0, h⟩ =
        (nbr (r.centre hcode hseed) Race55Source.zp,
          raceTile 2 r.side (.start ⟨0, by omega⟩)) := by
  obtain ⟨rest, hrest⟩ := Tile.Construction.Intake.PreEntryScript.ret_moves_cons (hcode := hcode)
      (hseed := hseed) r
  have hlen : 0 < (r.retMoves hcode hseed).length := by rw [hrest]; simp
  have hhead : (r.retMoves hcode hseed)[0]? =
      some (nbr (r.centre hcode hseed) Race55Source.zp,
        raceTile 2 r.side (.start ⟨0, by omega⟩)) := by
    rw [hrest]
    rfl
  refine ⟨hlen, ?_⟩
  rw [List.get_eq_getElem]
  exact Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans hhead)

/-! ## 3. Receiver contact of the APEX roles and the claim -/

/-- The last PROBE row's last move is the APEX bridge's source predecessor cell. -/
theorem apex_zero_pred (r : ReceiverContext code) :
    (AuthSource.receiver r (.apex 0) : AuthSource code hcode hseed).predCell =
      (Tile.Construction.Intake.Parents.probeLast r r.height).1 := by
  change receiverPred r (.apex 0) = _
  rw [receiverPred, dif_neg (by simp)]
  have hl := Tile.Construction.Intake.Parents.context_probe_last (hcode := hcode) (hseed := hseed) r
    ⟨r.height, by omega⟩
  unfold lastCell
  rw [hl]

/-- **Receiver contact of every APEX role.** -/
theorem apex_contact (r : ReceiverContext code) (k : Fin 55) :
    ReceiverContact (hcode := hcode) (hseed := hseed) r (.apex k) := by
  intro e t ht hpos
  obtain ⟨k, hk⟩ := k
  -- the input face is the source predecessor cell
  have hinput : nbr (ReceiverRole.apex ⟨k, hk⟩ : ReceiverRole hcode hseed r).move.1
      (Tile.Construction.Return.RetNativeJ.rotD 2 r.side (aIn ⟨k, hk⟩)) ∈
        (AuthSource.receiver r (.apex ⟨k, hk⟩) : AuthSource code hcode hseed).Blk := by
    have hpred : (AuthSource.receiver r (.apex ⟨k, hk⟩) : AuthSource code hcode hseed).predCell =
        nbr (ReceiverRole.apex ⟨k, hk⟩ : ReceiverRole hcode hseed r).move.1
          (Tile.Construction.Return.RetNativeJ.rotD 2 r.side (aIn ⟨k, hk⟩)) := by
      cases k with
      | zero => exact (apex_zero_pred r).trans (apex_zero_back_site r).symm
      | succ k =>
        change receiverPred r (.apex ⟨k + 1, hk⟩) = _
        rw [receiverPred, dif_pos (by simp)]
        exact (apex_back_site r k hk).symm
    rw [← hpred]
    exact predCell_mem_Blk _
  by_cases hlast : k + 1 < 55
  · rcases Tile.Construction.Race.Contact.apex_positive_contact 2 r.side
        (Tile.Construction.Prefix.ProbeTailDrivers.bitOf (Tile.Construction.Probe.RowFrame.rowParity
            r.height)) k hlast t e ht hpos with
      ⟨he, -⟩ | ⟨htile, he⟩
    · left
      rw [he, theta_two]
      exact hinput
    · right
      refine ⟨.apex ⟨k + 1, hlast⟩, ReceiverEdge.apex _ _ rfl, ?_⟩
      have he' : e = Tile.Construction.Return.RetNativeJ.rotD 2 r.side (aOut ⟨k, by omega⟩) := by
        have := congrArg Direction.opposite he
        rw [Direction.opposite_opposite, theta_two, aIn_succ k hlast,
          Tile.Construction.Return.CdInstalledRepair.rotD_opposite,
              Direction.opposite_opposite] at this
        exact this
      refine Prod.ext ?_ ?_
      · rw [he']
        exact (apex_next_site r k hlast).symm
      · exact htile.symm
  · have h54 : k = 54 := by omega
    subst h54
    rcases Tile.Construction.Race.Contact.apex54_positive_contact 2 r.side
        (Tile.Construction.Prefix.ProbeTailDrivers.bitOf (Tile.Construction.Probe.RowFrame.rowParity
            r.height)) t e ht hpos with
      ⟨he, -⟩ | ⟨htile, he⟩
    · left
      rw [he, theta_two]
      exact hinput
    · right
      refine ⟨.claim, ReceiverEdge.claim _ rfl, ?_⟩
      have he' : e = (Tile.Construction.Return.RetNativeJ.rotD 2 r.side
          Race55Source.ym).opposite := by
        have := congrArg Direction.opposite he
        rw [Direction.opposite_opposite, theta_two] at this
        exact this
      refine Prod.ext ?_ ?_
      · rw [he']
        exact (apex54_next_site r).symm
      · exact htile.symm

/-- **Receiver contact of the claim.** -/
theorem claim_contact (r : ReceiverContext code) :
    ReceiverContact (hcode := hcode) (hseed := hseed) r .claim := by
  intro e t ht hpos
  rcases Tile.Construction.Race.Contact.claim_positive_contact 2 r.side t e ht hpos with
    ⟨he, -⟩ | ⟨htile, he⟩
  · left
    rw [he, theta_two, claim_back_site]
    have hpred : (AuthSource.receiver r .claim : AuthSource code hcode hseed).predCell =
        (ReceiverRole.apex ⟨54, by omega⟩ : ReceiverRole hcode hseed r).move.1 := rfl
    rw [← hpred]
    exact predCell_mem_Blk _
  · right
    obtain ⟨hlen, hget⟩ := ret_first (hcode := hcode) (hseed := hseed) r
    refine ⟨.ret ⟨0, hlen⟩, ReceiverEdge.claimRet _ rfl, ?_⟩
    have he' : e = Race55Source.zp := by
      have := congrArg Direction.opposite he
      rw [Direction.opposite_opposite] at this
      rw [this]
      have hs : sIn ⟨0, by omega⟩ = Race55Source.zm := rfl
      rw [hs, ← Tile.Construction.Race.Labels.theta_opposite]
      exact Tile.Construction.Race.Labels.theta_zp 2 r.side
    change (r.retMoves hcode hseed).get ⟨0, hlen⟩ = _
    rw [hget, he', htile]
    rfl

/-! ## 4. The registrations -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **APEX parent.** A birth whose registered raw parent is the APEX role `apex k` of a
receiver context is admitted (as `apex (k+1)`, or the claim for `k = 54`). -/
theorem raw_apex_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code) (k : Fin 55)
    (hs : (prevOf T c hc p hp).source = .receiver r (.apex k)) :
    Admitted raw c (prevOf T c hc) :=
  receiver_interior T c hc p hp hpar r (.apex k) hs (apex_contact r k)

/-- **Claim parent.** A birth whose registered raw parent is the claim of a receiver context
is admitted (as the first RET move). -/
theorem raw_claim_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code)
    (hs : (prevOf T c hc p hp).source = .receiver r .claim) :
    Admitted raw c (prevOf T c hc) :=
  receiver_interior T c hc p hp hpar r .claim hs (claim_contact r)

end

end Tile.Construction.Race.ApexClaimRegistration

#print axioms Tile.Construction.Race.ApexClaimRegistration.theta_two
#print axioms Tile.Construction.Race.ApexClaimRegistration.apex_zero_back_site
#print axioms Tile.Construction.Race.ApexClaimRegistration.ret_first
#print axioms Tile.Construction.Race.ApexClaimRegistration.apex_contact
#print axioms Tile.Construction.Race.ApexClaimRegistration.claim_contact
#print axioms Tile.Construction.Race.ApexClaimRegistration.raw_apex_admitted
#print axioms Tile.Construction.Race.ApexClaimRegistration.raw_claim_admitted
