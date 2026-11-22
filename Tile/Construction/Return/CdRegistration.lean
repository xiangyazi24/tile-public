/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Return.RetRegistration
import Tile.Construction.Family.Owners
import Tile.Construction.Native.CD

/-!
# SourceRegistration: births whose raw parent is a non-terminal CD role

The receiver's C′/D′ list is the installed image of the checked route C′/D′:
`cdMoves = (routeM k).map (cdPlace, nativeCd side)`
(`Tile.Construction.Intake.PreEntryScript.cd_moves_eq`), with `cdPlace` the CD placement (direction
map `rotD 2 side`, `cd_place_step`) and `nativeCd side` the KONN-patched native C′/D′ spelling.  The
route is certified in the C′/D′ reference stock relative to the C′/D′ blockers
(`Tile.Construction.Return.CdNativeJ.routeOK_ref`); every entry before the final gate is a C′/D′
source role (`Tile.Construction.Return.CdNativeJ.bodyM_role`).

**Whole-U* receiver transfer** (`cd_star_receiver`).  A spelled C′/D′ port label is in the RET
namespace, so a U* tile receiving it is in U5
(`Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam`, no fresh deposit tile carries an
outgoing head); the existing C′/D′ ownership law (`Owners.cdOwned`) makes it the spelling of a
reference tile, and the spelling relation
(`Tile.Construction.Return.CdInstalledRepair.cdSpellRel_native`) makes that tile a reference
receiver of the same face.

**Receiver contact** (`cd_contact`).  At a non-terminal CD index the route step gives the exit
face with the next route tile as its only reference receiver; every other face looks at a C′/D′
blocker or an earlier route cell, or has no reference receiver.  Transported, every positive
contact is a CD receiver need, a source-earlier CD move, or the next CD move.  The terminal gate
(CD → SELECT) is `Tile.Construction.Select.CdSelectRawRegistration`.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.CdRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Return.RetNativeJ (rotD)
open Tile.Construction.Race.Labels (OutHead)
open Tile.Construction.Return.RetLabels (RetNs)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. Whole-U* receivers of a C′/D′ role face -/

theorem cd_spell_rel (s : Fin 4) : Tile.Construction.Native.GateFibre4.CdSpellRel s
    (Tile.Construction.Native.BoardS.nativeCd s) := by
  rw [Tile.Construction.Native.CD.nativeCd_eq_repaired]
  exact Tile.Construction.Return.CdInstalledRepair.cdSpellRel_native
      Tile.Construction.Native.CD.start_shape92 s

/-- **Whole-U* receiver transfer.**  A U* tile in positive contact with the installed spelling of
a C′/D′ role, on the image of face `d`, is the installed spelling of a reference receiver of
face `d` of that role. -/
theorem cd_star_receiver (s : Fin 4) (r : Tile.Construction.Labels.CDprime.Role) (d : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Native.BoardS.nativeCd s (Tile.Construction.Labels.CDprime.sourceFaces r))
          x (rotD 2 s d)) :
    ∃ t, t ∈ incomingTiles Tile.Construction.Return.CdNativeJ.refSys
        (Tile.Construction.Labels.CDprime.sourceFaces r) d ∧
      x = Tile.Construction.Native.BoardS.nativeCd s t := by
  obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hsome : (Tile.Construction.Native.BoardS.nativeCd s
      (Tile.Construction.Labels.CDprime.sourceFaces r) (rotD 2 s d)).isSome := by
    rw [hX]
    rfl
  have hface : x (rotD 2 s d).opposite =
      Tile.Construction.Native.BoardS.nativeCd s (Tile.Construction.Labels.CDprime.sourceFaces r)
          (rotD 2 s d) := hT.trans hX.symm
  have hX' := hX
  rw [Tile.Construction.Family.Owners.nativeCd_role,
      Tile.Construction.Return.CdCoherence.spellCD_face] at hX'
  obtain ⟨p, -, hl⟩ := Option.map_eq_some_iff.mp hX'
  rw [Tile.Construction.Family.Owners.cdLabel_eq] at hl
  have hR : RetNs ("c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++
      "]") := by
    unfold RetNs
    rw [String.toList_append, String.toList_append, List.append_assoc]
    exact List.prefix_append _ _
  have hOut : OutHead l := by
    rw [← hl]
    exact ((Tile.Construction.Return.RetContact.outHead_of_retNs hR).append _).append _
  have hseam : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
    (Tile.Construction.Family.Inventory.mem_fibre.mp
        (Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam _ l
      (fun u hu he => Tile.Construction.Race.Labels.OutHead.ne hOut
          (Tile.Construction.Race.Labels.N_foreign u hu _ l he) rfl)
      (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hx, hT⟩))).1
  obtain ⟨t, ht, htx⟩ := Tile.Construction.Family.Owners.cdOwned s r d x hseam hface hsome
  refine ⟨t, ?_, htx.symm⟩
  have hrel := cd_spell_rel s (Tile.Construction.Labels.CDprime.sourceFaces r) ⟨r, rfl⟩ d t ht
  rw [htx] at hrel
  rw [mem_incomingTiles]
  exact ⟨ht, (Tile.Construction.Native.GateFibre4.refSys_bond _ _).mpr (hrel.mp ⟨hface, hsome⟩)⟩

/-! ## 2. The installed CD list as the transported route -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The installed transport of a reference C′/D′ move. -/
def placeMove (r : ReceiverContext code) (a : PhysicalMove 3
    Tile.Construction.Labels.CDprime.Port) :
    Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (r.cdPlace hcode hseed a.1, Tile.Construction.Native.BoardS.nativeCd r.side a.2)

theorem route_length (r : ReceiverContext code) :
    (Tile.Construction.Return.CdNativeJ.routeM r.cdWidth).length =
        (r.cdMoves hcode hseed).length := by
  rw [Tile.Construction.Intake.PreEntryScript.cd_moves_eq, List.length_map]

theorem moves_get (r : ReceiverContext code) (i : ℕ) (hi : i < (r.cdMoves hcode hseed).length) :
    (r.cdMoves hcode hseed)[i] =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)[i]'(by
          rw [route_length (hcode := hcode) (hseed := hseed)]; exact hi)) := by
  have h2 := congrArg (fun l => l[i]?)
    (Tile.Construction.Intake.PreEntryScript.cd_moves_eq (hcode := hcode) (hseed := hseed) r)
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at h2
  rw [List.getElem?_eq_getElem (l := Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)
    (by rw [route_length (hcode := hcode) (hseed := hseed)]; exact hi)] at h2
  exact Option.some.inj h2

theorem moves_take (r : ReceiverContext code) (i : ℕ) :
    (r.cdMoves hcode hseed).take i =
      ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth).take i).map
          (placeMove (hcode := hcode) (hseed := hseed) r) := by
  rw [Tile.Construction.Intake.PreEntryScript.cd_moves_eq, ← List.map_take]
  rfl

/-- Every non-terminal C′/D′ route entry is a source role. -/
theorem route_role (r : ReceiverContext code) (i : ℕ)
    (hi : i + 1 < (r.cdMoves hcode hseed).length) :
    ∃ role, ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)[i]'(by
        rw [route_length (hcode := hcode) (hseed := hseed)]; omega)).2 =
      Tile.Construction.Labels.CDprime.sourceFaces role := by
  have hb : i < (Tile.Construction.Return.CdNativeJ.bodyM r.cdWidth).length := by
    have h := route_length (hcode := hcode) (hseed := hseed) r
    rw [Tile.Construction.Return.CdNativeJ.routeM_eq, List.length_append, List.length_singleton]
        at h
    omega
  have hget : (Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)[i]'(by
      rw [route_length (hcode := hcode) (hseed := hseed)]; omega) =
      (Tile.Construction.Return.CdNativeJ.bodyM r.cdWidth)[i] := by
    simp only [Tile.Construction.Return.CdNativeJ.routeM_eq]
    rw [List.getElem_append_left hb]
  rw [hget]
  exact Tile.Construction.Return.CdNativeJ.bodyM_role _ _ (List.getElem_mem hb)

theorem place_nbr (r : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    nbr (r.cdPlace hcode hseed p) (rotD 2 r.side d) = r.cdPlace hcode hseed (nbr p d) :=
  (Tile.Construction.Intake.PreEntryScript.cd_place_step (hcode := hcode) (hseed := hseed) r p
      d).symm

/-! ## 3. Blocked cells of a CD role -/

/-- A C′/D′ blocker, placed, is a receiver need of every CD role. -/
theorem blocker_mem_Blk (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (p : Position 3) (hp : p ∈ Tile.Construction.Return.CdNativeJ.blockers r.cdWidth) :
    r.cdPlace hcode hseed p ∈
      (AuthSource.receiver r (.cd i) : AuthSource code hcode hseed).Blk := by
  unfold Tile.Construction.Return.CdNativeJ.blockers at hp
  obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change _ ∈ (needs hcode hseed (.receiver r .cd)).map Need.position
  unfold needs
  have need : (⟨.cut, r.cdPlace hcode hseed (Tile.Construction.Passes.Out.BtermLiftJ.P pt)⟩ :
      Need) ∈
      receiverNeeds hcode hseed r .cd := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨pt, hpt, rfl⟩
  exact List.mem_map.mpr ⟨_, need, rfl⟩

/-- A placed earlier route cell is a source-earlier CD move. -/
theorem prior_mem_Blk (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (p : Position 3)
    (hp : p ∈ ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth).take i.val).map Prod.fst) :
    r.cdPlace hcode hseed p ∈
      (AuthSource.receiver r (.cd i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change _ ∈ cellsBefore (r.cdMoves hcode hseed) i.val
  unfold cellsBefore
  rw [moves_take (hcode := hcode) (hseed := hseed) r i.val, List.map_map]
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-! ## 4. Receiver contact of every non-terminal CD role -/

/-- **Receiver contact of every non-terminal CD role.** -/
theorem cd_contact (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (hnext : i.val + 1 < (r.cdMoves hcode hseed).length) :
    ReceiverContact (hcode := hcode) (hseed := hseed) r (.cd i) := by
  intro e x hx hpos
  obtain ⟨d, rfl⟩ := Tile.Construction.Return.RetContact.rotD_surjective 2 r.side e
  have hlen := route_length (hcode := hcode) (hseed := hseed) r
  have hi1 : i.val + 1 < (Tile.Construction.Return.CdNativeJ.routeM r.cdWidth).length := by omega
  have hparent : (ReceiverRole.cd i : ReceiverRole hcode hseed r).move =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)[i.val]'(by omega)) := by
    change (r.cdMoves hcode hseed).get i = _
    rw [List.get_eq_getElem]
    exact moves_get (hcode := hcode) (hseed := hseed) r i.val i.isLt
  rw [hparent] at hpos ⊢
  obtain ⟨role, hrole⟩ := route_role (hcode := hcode) (hseed := hseed) r i.val hnext
  dsimp only [placeMove] at hpos
  rw [hrole] at hpos
  obtain ⟨t, ht, hxt⟩ := cd_star_receiver r.side role d x hx hpos
  obtain ⟨occ', out, hstep, hocc⟩ := Tile.Construction.Return.RetRegistration.routeOK_step_occ _ _
      i.val hi1
    (Tile.Construction.Return.CdNativeJ.routeOK_ref r.cdWidth)
  have hinc : ∀ dir, indexedIncoming Tile.Construction.Return.CdNativeJ.refSys
      (canonicalIndex Tile.Construction.Return.CdNativeJ.refSys.tileSet)
      ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)[i.val]'(by omega)).2 dir =
      incomingTiles Tile.Construction.Return.CdNativeJ.refSys
          (Tile.Construction.Labels.CDprime.sourceFaces role) dir := by
    intro dir
    rw [indexedIncoming_eq_incomingTiles _ _ (canonicalIndex_checkB _), hrole]
  by_cases hd : d = out
  · subst hd
    right
    have hsingle := hstep.2.2.1
    rw [hinc] at hsingle
    rw [hsingle] at ht
    have htile : t = ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)[i.val + 1]'hi1).2 :=
      Finset.mem_singleton.mp ht
    refine ⟨.cd ⟨i.val + 1, hnext⟩, ReceiverEdge.cd i ⟨i.val + 1, hnext⟩ rfl, ?_⟩
    change (r.cdMoves hcode hseed).get ⟨i.val + 1, hnext⟩ = _
    rw [List.get_eq_getElem, moves_get (hcode := hcode) (hseed := hseed) r (i.val + 1) hnext]
    unfold placeMove
    rw [place_nbr, hxt, htile]
    congr 2
    exact hstep.1.symm
  · left
    rcases hstep.2.2.2 d hd with hocc' | hempty
    · change nbr (r.cdPlace hcode hseed
        ((Tile.Construction.Return.CdNativeJ.routeM r.cdWidth)[i.val]'(by omega)).1)
            (rotD 2 r.side d) ∈ _
      rw [place_nbr]
      rcases hocc _ hocc' with hb | hpr
      · exact blocker_mem_Blk (hcode := hcode) (hseed := hseed) r i _ hb
      · exact prior_mem_Blk (hcode := hcode) (hseed := hseed) r i _ hpr
    · rw [hinc] at hempty
      rw [hempty] at ht
      exact absurd ht (Finset.notMem_empty _)

/-! ## 5. The registration -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Non-terminal CD parent.** A birth whose registered raw parent is a non-terminal CD role of
a receiver context is admitted (as the next CD move). -/
theorem raw_cd_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (hnext : i.val + 1 < (r.cdMoves hcode hseed).length)
    (hs : (prevOf T c hc p hp).source = .receiver r (.cd i)) :
    Admitted raw c (prevOf T c hc) :=
  receiver_interior T c hc p hp hpar r (.cd i) hs (cd_contact r i hnext)

end

end Tile.Construction.Return.CdRegistration

#print axioms Tile.Construction.Return.CdRegistration.cd_star_receiver
#print axioms Tile.Construction.Return.CdRegistration.cd_contact
#print axioms Tile.Construction.Return.CdRegistration.raw_cd_admitted
