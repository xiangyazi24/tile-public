/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.InteriorLift
import Tile.Construction.Intake.PreEntryScript
import Tile.Construction.Return.RetContact

/-!
# SourceRegistration: births whose raw parent is a RET role

The receiver's RET list is the installed image of the checked winner-return route:
`retMoves ++ [retExit] = (retRoute n m).map (ρ, fS 2 side)`
(`Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq`), with `ρ` the native RET frame
(direction map `rotD 2 side`) and `fS 2 side` the installed RET spelling (RACE55 `start
k`/`ain0`/claim on those rows, the repaired RET tile otherwise).  The route is certified in the RET
reference stock relative to the RET blockers (`Tile.Construction.Return.RetNativeJ.retRoute_ok`).
Its last entry is the C′ input, which is the first CD move (`ret_exit_eq_cd_first`).

**Whole-U* receiver transfer** (`star_receiver`).  Every face label of a RET template row is the
climb or in the RET namespace (`Tile.Construction.Return.RetRows.ret_faces`,
`Tile.Construction.Return.RetLabels.stripped_ret`), so a U* tile receiving it is in U0
(`Tile.Construction.Race.Labels.star_fibre_subset_U0`) and, by the RET owner law
`Tile.Construction.Race.RetFibre.owner_cases_frame`, a repaired RET row, a RACE55 role or the side
gate.  The side gate carries the D gate code, which no template row carries; a RACE55 role receiving
a RET-namespace or climb label is `start k`, `ain0` or the claim.  In every case the receiver is
`fS 2 side` of a RET stock row, and by the face law `fS_face` and spelling injectivity that row
is a reference receiver of the same face.

**Receiver contact** (`ret_contact`).  At walk index `i`, the route step gives the exit face with
the next route tile as its only reference receiver, and every other face either looks at a
blocker or an earlier route cell, or has no reference receiver.  Transported by `ρ`: the exit
face's U* receiver is the next RET move (or the first CD move after the last RET move); a blocker
is a RET receiver need; an earlier route cell is a source-earlier RET move.  So every positive
contact is blocked or the exact successor.  `raw_ret_admitted` follows by `receiver_interior`.

No new stock, table or catalogue evaluation; the reused RET row facts are the existing checked
ones of `Tile.Construction.Return.RetRows`.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Return.Generated (Label inventoryTileAt)
open Tile.Construction.Return.RetNativeJ (rotD fN)
open Tile.Construction.Return.RetResidue (fS)
open Tile.Construction.Return.RetLabels
open Tile.Construction.Return.RetRows
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)
open Tile.Construction.Race.Labels (theta raceTile OutHead)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. A checked route step, with its occupied set -/

/-- Consecutive moves of a checked route are local steps, and the step's occupied set is the
route's initial occupied set together with the cells of the earlier route moves. -/
theorem routeOK_step_occ {La : Type} [DecidableEq La] {S : System 3 La} {idx : PortIndex 3 La} :
    ∀ (l : List (Position 3 × PhysicalTile 3 La))
      (occ : Finset (Position 3)) (n : ℕ) (hn : n + 1 < l.length),
      RouteOK S idx occ l →
        ∃ occ' out, LocalStepOK S idx occ' ⟨l[n], out, l[n + 1]⟩ ∧
          ∀ p ∈ occ', p ∈ occ ∨ p ∈ (l.take n).map Prod.fst
  | [], _, n, hn, _ => absurd hn (by simp)
  | [_], _, n, hn, _ => absurd hn (by simp)
  | a :: b :: rest, occ, 0, _, h => by
    obtain ⟨out, hout⟩ := h.1
    exact ⟨occ, out, hout, fun p hp => Or.inl hp⟩
  | a :: b :: rest, occ, n + 1, hn, h => by
    obtain ⟨occ', out, hstep, hocc⟩ :=
      routeOK_step_occ (b :: rest) (insert a.1 occ) n (by simpa using hn) h.2
    refine ⟨occ', out, hstep, fun p hp => ?_⟩
    rcases hocc p hp with h1 | h1
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · right
        rw [h2]
        simp
      · exact Or.inl h2
    · right
      simp only [List.take_succ_cons, List.map_cons, List.mem_cons]
      exact Or.inr h1

/-! ## 2. Whole-U* receivers of a RET template face -/

theorem climb_head : OutHead "c43-r1-win-climb[in]" := by
  unfold OutHead
  decide

theorem baseSpell_climb : Tile.Construction.Race.Race55Source.baseSpell .climb =
    "c43-r1-win-climb[in]" := by
  rw [← stripped_code_climb]
  exact stripped_zero

/-- A RACE55 role receiving a RET-namespace or climb label is a RET stock row. -/
theorem race_rep (s : Fin 4) (r : Role) (f : Direction 3) (y : String)
    (hy : RetNs y ∨ y = "c43-r1-win-climb[in]") (hyh : '#' ∉ y.toList)
    (h : raceTile 2 s r f = some ((y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix 2)) :
    ∃ k, k < 305 ∧ raceTile 2 s r = fS 2 s (inventoryTileAt k) := by
  obtain ⟨d', rfl⟩ : ∃ d', theta 2 s d' = f := ⟨_, Tile.Construction.Race.Labels.theta_surjective 2
      s f⟩
  rw [Tile.Construction.Race.Labels.raceTile_theta] at h
  obtain ⟨b, hb, hbl⟩ := Option.map_eq_some_iff.mp h
  rw [Tile.Construction.Race.RetFibre.target_eq] at hbl
  obtain ⟨hs, -, -⟩ := Tile.Construction.Race.RetFibre.tag_parse_frame
      (Tile.Construction.Family.Owners.baseSpell_no_hash b) hyh
    s 2 s 2 hbl
  have hb' : (∃ k, b = .startEdge k) ∨ b = .aEntry ∨ b = .ainEdge0 ∨ b = .climb := by
    rcases hy with hy | hy
    · rcases Tile.Construction.Return.RetContact.retNs_baseSpell b (hs ▸ hy) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · right; right; right
      apply Tile.Construction.Race.Spell.baseSpell_inj_out (b := .climb) trivial
      rw [hs, hy, baseSpell_climb]
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb
  cases hp with
  | forkGuide p => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | forkReset p => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | forkLaunch p => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | apexIn p k =>
    exfalso
    rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;>
      (unfold Tile.Construction.Race.Race55Source.aInLabel at h1; split at h1 <;> cases h1)
  | apexOut p k =>
    exfalso
    rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;>
      (unfold Tile.Construction.Race.Race55Source.aOutLabel at h1; split at h1 <;> cases h1)
  | claimIn => rcases hb' with ⟨_, h1⟩ | h1 | h1 | h1 <;> cases h1
  | claimOut => exact ⟨72, by decide, (fS_claim s).symm⟩
  | startIn k => exact ⟨startRow k, startRow_lt k, (fS_start s k).symm⟩
  | startOut k => exact ⟨startRow k, startRow_lt k, (fS_start s k).symm⟩
  | ainIn => exact ⟨199, by decide, (fS_ain0 s).symm⟩
  | ainOut => exact ⟨199, by decide, (fS_ain0 s).symm⟩

/-- **Whole-U* receiver transfer.**  A U* tile in positive contact with the installed RET
spelling of a template row, on the image of face `d`, is the installed spelling of a reference
receiver of face `d` of that row. -/
theorem star_receiver (s : Fin 4) (row : ℕ) (hrow : row ∈
    Tile.Construction.Return.RetNativeJ.retRows)
    (d : Direction 3) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fS 2 s (inventoryTileAt row)) t
      (rotD 2 s d)) :
    ∃ k, k < 305 ∧ t = fS 2 s (inventoryTileAt k) ∧
      inventoryTileAt k ∈ Tile.Construction.Return.Generated.receivers (inventoryTileAt row) d := by
  have hlt : row < 305 := ret_lt row hrow
  obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rw [fS_face s hlt] at hX
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨h1, h286, h289⟩ := ret_faces row hrow d
  have hc1 : c.val ≠ 1 := fun h => h1 (by rw [hc]; exact congrArg some (Fin.ext h))
  have hc289 : c.val ≠ 289 := fun h => h289 (by rw [hc]; exact congrArg some (Fin.ext h))
  have hT' : t (rotD 2 s d).opposite = some ((stripped c ++ tag s) ++
      Tile.Construction.Frames.Frozen.suffix 2) := by
    rw [hT, spellL_eq, suffix_two]
  have hR : RetNs (stripped c) ∨ stripped c = "c43-r1-win-climb[in]" := by
    by_cases h0 : c.val = 0
    · right
      have : c = 0 := Fin.ext h0
      rw [this, stripped_zero]
    · exact Or.inl (stripped_ret c h0 hc1 hc289)
  have hOut : OutHead ((stripped c ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    rcases hR with hR | hR
    · exact ((Tile.Construction.Return.RetContact.outHead_of_retNs hR).append _).append _
    · rw [hR]
      exact (climb_head.append _).append _
  have hU0 : t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    (Tile.Construction.Family.Inventory.mem_fibre.mp
        (Tile.Construction.Race.Labels.star_fibre_subset_U0 _ _ hOut
      (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, hT'⟩))).1
  have hrep : ∃ k, k < 305 ∧ t = fS 2 s (inventoryTileAt k) := by
    rcases Tile.Construction.Race.RetFibre.owner_cases_frame t hU0 _ (stripped c) s 2
        (stripped_no_hash c)
        hR hT' with ⟨k, hk, hk199, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, rfl⟩
    · exact ⟨k.val, k.isLt,
        (fS_nonstart s k.isLt (repair_not_start k hk) hk199).symm⟩
    · exact race_rep s r _ (stripped c) hR (stripped_no_hash c) hT'
    · exfalso
      have hcg : c = Tile.Construction.Return.RetRows.cdCode .dGate :=
        stripped_injective (hg.trans Tile.Construction.Family.Owners.stripped_gate.symm)
      exact h286 (by rw [hc, hcg]; rfl)
  obtain ⟨k, hk, htk⟩ := hrep
  refine ⟨k, hk, htk, ?_⟩
  rw [htk, rotD_opposite, fS_face s hk] at hT
  obtain ⟨c', hc', hcc⟩ := Option.map_eq_some_iff.mp hT
  have hceq : c' = c := spellL_injective s hcc
  subst hceq
  exact (Tile.Construction.Race.RetFibre.mem_receivers _ _ _).mpr
    ⟨c', hc, Tile.Construction.Race.RetFibre.row_mem ⟨k, hk⟩, hc'⟩

/-! ## 3. The installed RET list as the transported route -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The installed transport of a reference route move. -/
def placeMove (r : ReceiverContext code)
    (a : Position 3 × Tile.Construction.Return.Generated.PhysicalTile) :
        Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  ((r.retFrame hcode hseed).ρ a.1, fS 2 r.side a.2)

theorem route_length (r : ReceiverContext code) :
    (Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height).length =
        (r.retMoves hcode hseed).length + 1 := by
  have h := congrArg List.length (Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq
      (hcode := hcode)
    (hseed := hseed) r)
  simp only [List.length_append, List.length_singleton, List.length_map] at h
  exact h.symm

theorem moves_get (r : ReceiverContext code) (i : ℕ) (hi : i < (r.retMoves hcode hseed).length) :
    (r.retMoves hcode hseed)[i] =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
          rw [route_length (hcode := hcode) (hseed := hseed)]; omega)) := by
  have h := Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq (hcode := hcode)
      (hseed := hseed) r
  have h2 := congrArg (fun l => l[i]?) h
  rw [List.getElem?_append_left hi, List.getElem?_map,
    List.getElem?_eq_getElem hi] at h2
  rw [List.getElem?_eq_getElem (by rw [route_length (hcode := hcode) (hseed := hseed)]; omega)]
    at h2
  exact Option.some.inj h2

theorem exit_get (r : ReceiverContext code) (i : ℕ)
    (hi : i = (r.retMoves hcode hseed).length) :
    Tile.Construction.Intake.PreEntryScript.retExit (hcode := hcode) (hseed := hseed) r =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
          rw [route_length (hcode := hcode) (hseed := hseed)]; omega)) := by
  have h := Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq (hcode := hcode)
      (hseed := hseed) r
  have h2 := congrArg (fun l => l[i]?) h
  have hz : i - (r.retMoves hcode hseed).length = 0 := by omega
  rw [List.getElem?_append_right (by omega), hz, List.getElem?_map] at h2
  rw [List.getElem?_eq_getElem (l := Tile.Construction.Return.RetNativeJ.retRoute r.retWidth
      r.height)
    (by rw [route_length (hcode := hcode) (hseed := hseed)]; omega)] at h2
  exact Option.some.inj h2

theorem moves_take (r : ReceiverContext code) (i : ℕ) (hi : i ≤ (r.retMoves hcode hseed).length) :
    (r.retMoves hcode hseed).take i =
      ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height).take i).map
        (placeMove (hcode := hcode) (hseed := hseed) r) := by
  have h := Tile.Construction.Intake.PreEntryScript.ret_moves_exit_eq (hcode := hcode)
      (hseed := hseed) r
  have h2 := congrArg (List.take i) h
  rw [List.take_append_of_le_length hi, ← List.map_take] at h2
  exact h2

/-- A RET walk entry of the reference route is a template row. -/
theorem route_row (r : ReceiverContext code) (i : ℕ) (hi : i < (r.retMoves hcode hseed).length) :
    ∃ row, row ∈ Tile.Construction.Return.RetNativeJ.retRows ∧
      ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
        rw [route_length (hcode := hcode) (hseed := hseed)]; omega)).2 = inventoryTileAt row := by
  have hw : i < (Tile.Construction.Return.WinnerReturnForced.mv
      (Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height)).length := by
    have h := route_length (hcode := hcode) (hseed := hseed) r
    simp only [Tile.Construction.Return.RetNativeJ.retRoute, List.length_append,
        List.length_singleton] at h
    omega
  have hget : (Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i]'(by
      rw [route_length (hcode := hcode) (hseed := hseed)]; omega) =
      (Tile.Construction.Return.WinnerReturnForced.mv
          (Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height))[i] := by
    simp only [Tile.Construction.Return.RetNativeJ.retRoute]
    rw [List.getElem_append_left hw]
  rw [hget]
  have hw' : i < (Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height).length := by
    simpa [Tile.Construction.Return.WinnerReturnForced.mv] using hw
  refine ⟨((Tile.Construction.Return.WinnerReturnForced.walk r.retWidth r.height)[i]).row,
    Tile.Construction.Return.RetNativeJ.walk_row _ _ _ (List.getElem_mem hw'), ?_⟩
  simp only [Tile.Construction.Return.WinnerReturnForced.mv, List.getElem_map]
  rfl

/-! ## 4. Blocked cells of a RET role -/

/-- A RET blocker, transported, is a receiver need of every RET role. -/
theorem blocker_mem_Blk (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length)
    (p : Position 3) (hp : p ∈ Tile.Construction.Return.WinnerReturnForced.blockerSet r.retWidth
        r.height) :
    (r.retFrame hcode hseed).ρ p ∈
      (AuthSource.receiver r (.ret i) : AuthSource code hcode hseed).Blk := by
  unfold Tile.Construction.Return.WinnerReturnForced.blockerSet at hp
  obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change _ ∈ (needs hcode hseed (.receiver r .ret)).map Need.position
  unfold needs
  have need : (⟨.cut, (r.retFrame hcode hseed).ρ (Tile.Checker.TreeStock.pos cell.1 cell.2.1
      cell.2.2)⟩ : Need) ∈ receiverNeeds hcode hseed r .ret := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩
  exact List.mem_map.mpr ⟨_, need, rfl⟩

/-- A transported earlier route cell is a source-earlier RET move. -/
theorem prior_mem_Blk (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length)
    (p : Position 3)
    (hp : p ∈ ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height).take i.val).map
        Prod.fst) :
    (r.retFrame hcode hseed).ρ p ∈
      (AuthSource.receiver r (.ret i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change _ ∈ cellsBefore (r.retMoves hcode hseed) i.val
  unfold cellsBefore
  rw [moves_take (hcode := hcode) (hseed := hseed) r i.val (Nat.le_of_lt i.isLt), List.map_map]
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-! ## 5. Receiver contact of every RET role -/

theorem cd_first (r : ReceiverContext code) :
    ∃ h : 0 < (r.cdMoves hcode hseed).length,
      (r.cdMoves hcode hseed).get ⟨0, h⟩ = Tile.Construction.Intake.PreEntryScript.cdFirst
          (hcode := hcode)
        (hseed := hseed) r := by
  obtain ⟨rest, hrest⟩ := Tile.Construction.Intake.PreEntryScript.cd_moves_cons (hcode := hcode)
      (hseed := hseed) r
  have hlen : 0 < (r.cdMoves hcode hseed).length := by rw [hrest]; simp
  have hhead : (r.cdMoves hcode hseed)[0]? =
      some (Tile.Construction.Intake.PreEntryScript.cdFirst (hcode := hcode) (hseed := hseed)
          r) := by
    rw [hrest]
    rfl
  refine ⟨hlen, ?_⟩
  rw [List.get_eq_getElem]
  exact Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans hhead)

/-- **Receiver contact of every RET role.** -/
theorem ret_contact (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length) :
    ReceiverContact (hcode := hcode) (hseed := hseed) r (.ret i) := by
  intro e t ht hpos
  obtain ⟨d, rfl⟩ := Tile.Construction.Return.RetContact.rotD_surjective 2 r.side e
  have hlen := route_length (hcode := hcode) (hseed := hseed) r
  have hi1 : i.val + 1 < (Tile.Construction.Return.RetNativeJ.retRoute r.retWidth
      r.height).length := by
    have := i.isLt
    omega
  have hparent : (ReceiverRole.ret i : ReceiverRole hcode hseed r).move =
      placeMove (hcode := hcode) (hseed := hseed) r
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega)) := by
    change (r.retMoves hcode hseed).get i = _
    rw [List.get_eq_getElem]
    exact moves_get (hcode := hcode) (hseed := hseed) r i.val i.isLt
  rw [hparent] at hpos ⊢
  obtain ⟨row, hrow, hrowEq⟩ := route_row (hcode := hcode) (hseed := hseed) r i.val i.isLt
  dsimp only [placeMove] at hpos
  rw [hrowEq] at hpos
  obtain ⟨k, hk, htk, hrecv⟩ := star_receiver r.side row hrow d t ht hpos
  obtain ⟨occ', out, hstep, hocc⟩ := routeOK_step_occ _ _ i.val hi1
    (Tile.Construction.Return.RetNativeJ.retRoute_ok r.retWidth r.height)
  have hrecv' : inventoryTileAt k ∈ indexedIncoming Tile.Construction.Return.RetNativeJ.refRet
      Tile.Construction.Return.Generated.portIndex
      ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega)).2
          d := by
    rw [← Tile.Construction.Return.Generated.receivers_eq Tile.Construction.Return.RetNativeJ.refRet
        Tile.Construction.Return.RetNativeJ.refRet_glue,
      hrowEq]
    exact hrecv
  have hstepρ : ∀ (p : Position 3) (dir : Direction 3),
      nbr ((r.retFrame hcode hseed).ρ p) (rotD 2 r.side dir) =
        (r.retFrame hcode hseed).ρ (nbr p dir) := fun p dir =>
    ((r.retFrame hcode hseed).step p dir).symm
  by_cases hd : d = out
  · subst hd
    right
    have hsingle := hstep.2.2.1
    rw [hsingle] at hrecv'
    have htile : inventoryTileAt k =
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val + 1]'hi1).2 :=
      Finset.mem_singleton.mp hrecv'
    have hnext : (nbr (placeMove (hcode := hcode) (hseed := hseed) r
          ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega))).1
              (rotD 2 r.side d),
        t) =
        placeMove (hcode := hcode) (hseed := hseed) r
          ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val + 1]'hi1) := by
      unfold placeMove
      rw [hstepρ, htk, htile]
      congr 2
      exact hstep.1
    rw [hnext]
    by_cases hlast : i.val + 1 < (r.retMoves hcode hseed).length
    · refine ⟨.ret ⟨i.val + 1, hlast⟩, ReceiverEdge.ret i ⟨i.val + 1, hlast⟩ rfl, ?_⟩
      change (r.retMoves hcode hseed).get ⟨i.val + 1, hlast⟩ = _
      rw [List.get_eq_getElem]
      exact moves_get (hcode := hcode) (hseed := hseed) r (i.val + 1) hlast
    · have hend : i.val + 1 = (r.retMoves hcode hseed).length := by
        have := i.isLt
        omega
      obtain ⟨h0, hcd⟩ := cd_first (hcode := hcode) (hseed := hseed) r
      refine ⟨.cd ⟨0, h0⟩, ReceiverEdge.retCd i ⟨0, h0⟩ hend rfl, ?_⟩
      change (r.cdMoves hcode hseed).get ⟨0, h0⟩ = _
      rw [hcd, ← Tile.Construction.Intake.PreEntryScript.ret_exit_eq_cd_first]
      exact exit_get (hcode := hcode) (hseed := hseed) r (i.val + 1) hend
  · left
    rcases hstep.2.2.2 d hd with hocc' | hempty
    · change nbr ((r.retFrame hcode hseed).ρ
        ((Tile.Construction.Return.RetNativeJ.retRoute r.retWidth r.height)[i.val]'(by omega)).1)
            (rotD 2 r.side d) ∈ _
      rw [hstepρ]
      rcases hocc _ hocc' with hb | hpr
      · exact blocker_mem_Blk (hcode := hcode) (hseed := hseed) r i _ hb
      · exact prior_mem_Blk (hcode := hcode) (hseed := hseed) r i _ hpr
    · rw [hempty] at hrecv'
      exact absurd hrecv' (Finset.notMem_empty _)

/-! ## 6. The registration -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **RET parent.** A birth whose registered raw parent is a RET role of a receiver context is
admitted (as the next RET move, or the first CD move after the last RET move). -/
theorem raw_ret_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length)
    (hs : (prevOf T c hc p hp).source = .receiver r (.ret i)) :
    Admitted raw c (prevOf T c hc) :=
  receiver_interior T c hc p hp hpar r (.ret i) hs (ret_contact r i)

end

end Tile.Construction.Return.RetRegistration

#print axioms Tile.Construction.Return.RetRegistration.routeOK_step_occ
#print axioms Tile.Construction.Return.RetRegistration.race_rep
#print axioms Tile.Construction.Return.RetRegistration.star_receiver
#print axioms Tile.Construction.Return.RetRegistration.ret_contact
#print axioms Tile.Construction.Return.RetRegistration.raw_ret_admitted
