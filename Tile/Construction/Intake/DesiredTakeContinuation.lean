/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ProspectiveReceiver
import Tile.Construction.Intake.Parents
import Tile.Construction.Intake.PreEntryScript
import Tile.Construction.Return.RetCdFunctional
import Tile.Construction.Intake.OwnIntakeCd
import Tile.Construction.Select.PrefixGeometry
import Tile.Construction.Select.OwnClearance
import Tile.Construction.Intake.DeliveryScript
import Tile.Construction.Select.SeamReification

/-! # Static receiver continuation to a specified TAKE

The list uses the actual intake, RET and CD constructors, then the coherent SELECT
prefix of one specified TAKE. It asserts no current occupancy, ambient compatibility,
or production of an incoming delivery prefix.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.DesiredTakeContinuation
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Construction.Intake.Chain Tile.Construction.Progress.ColoredOneStep
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

abbrev Move := PhysicalMove 3 String

def desiredList (c : ReceiverContext code) (take : SelectStationRole) : List Move :=
  intakeScript hcode hseed c ++
    (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++
      entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take))

theorem chosen_roles_native (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ r ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
        ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.prefixStation] using hrole
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.currentStation] using hrole

/-- Equal sites in this single coherent option path carry the same installed row. -/
theorem chosen_select_functional (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ r ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
      ∀ r' ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
        r.position = r'.position → r.tile = r'.tile := by
  intro r hr r' hr' hpos
  have ha := chosen_roles_native c take hrole r hr
  have hb := chosen_roles_native c take hrole r' hr'
  have hc := (Tile.Construction.Select.PrefixGeometry.anchored_position_eq c r r' ha hb hpos).1
  have hrow : r.trace.row = r'.trace.row := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, hj⟩ := List.mem_flatMap.mp hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj.2
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨j', hj'⟩ := List.mem_flatMap.mp hr'
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hj'.2
        change j.val = j'.val at hc
        have he : j = j' := Fin.ext hc
        subst j'
        rfl
      · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hr'
        change j.val = take.column.val at hc
        exact False.elim (Nat.ne_of_lt j.isLt hc)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨j', hj'⟩ := List.mem_flatMap.mp hr'
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hj'.2
        change take.column.val = j'.val at hc
        exact False.elim (Nat.ne_of_lt j'.isLt hc.symm)
      · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hr'
        rfl
  exact Tile.Construction.Select.PrefixGeometry.sameRow_tile_eq c r r' ha hb hpos hrow

/-- The chosen SELECT block is internally consistent; arbitrary alternate paths are not used. -/
theorem select_consistent (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    SiteConsistent (entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake
        take)) := by
  intro a ha b hb hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
  exact chosen_select_functional c take hrole r hr r' hr' hp

open Tile.Construction.Progress.CaseClaimNoEntry

def receiverRoles (c : ReceiverContext code) : List (ReceiverRole hcode hseed c) :=
  intakeRoles hcode hseed c ++
    (List.finRange (c.retMoves hcode hseed).length).map ReceiverRole.ret ++
    (List.finRange (c.cdMoves hcode hseed).length).map ReceiverRole.cd

theorem receiverRoles_moves (c : ReceiverContext code) :
    (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move =
      intakeScript hcode hseed c ++ c.retMoves hcode hseed ++ c.cdMoves hcode hseed := by
  simp only [receiverRoles, List.map_append, intakeScript]
  rw [Tile.Construction.Intake.Sites.map_get_comp (c.retMoves hcode hseed)
    ReceiverRole.ret ReceiverRole.move (fun _ => rfl),
    Tile.Construction.Intake.Sites.map_get_comp (c.cdMoves hcode hseed)
    ReceiverRole.cd ReceiverRole.move (fun _ => rfl)]

theorem receiverRoles_cases (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hr : r ∈ receiverRoles (hcode := hcode) (hseed := hseed) c) :
    r ∈ intakeRoles hcode hseed c ∨ IsRetCd r := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact Or.inl hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact Or.inr trivial
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact Or.inr trivial

/-- Static own-intake clearance, without an occurrence or current assembly. -/
theorem retCd_ne_intake (c : ReceiverContext code) (r r' : ReceiverRole hcode hseed c)
    (hr : IsRetCd r) (hr' : IsIntake r') : r.move.1 ≠ r'.move.1 := by
  have hn : ¬ IsRetCd r' := by cases r' <;> simp_all [IsRetCd, IsIntake]
  have lane : ∀ q : Position 3, r'.move.1 = c.place q →
      Tile.Construction.Intake.OwnIntakeCd.IntakeLane code.tiles.length q → r.move.1 ≠
          r'.move.1 := by
    intro q hq hl
    cases r with
    | ret i => exact Tile.Construction.Intake.OwnIntakeRet.own_ret_clear c r' hn i
    | cd i => exact hq ▸ (Tile.Construction.Intake.OwnIntakeCd.laneIntake_clear c q hl).1 i
    | _ => exact hr.elim
  cases r' with
  | q6 col i =>
    obtain ⟨q, hq, hl⟩ := Tile.Construction.Intake.OwnIntakeCd.q6_lane c col i
    exact lane q hq hl
  | chain i =>
    obtain ⟨q, hq, hl⟩ := Tile.Construction.Intake.OwnIntakeCd.chain_lane c i
    exact lane q hq hl
  | probe row i =>
    obtain ⟨q, hq, hl⟩ := Tile.Construction.Intake.OwnIntakeCd.probe_lane c row i
    exact lane q hq hl
  | reset row i =>
    obtain ⟨q, hq, hl⟩ := Tile.Construction.Intake.OwnIntakeCd.reset_lane c row i
    exact lane q hq hl
  | apex i => exact (Tile.Construction.Intake.OwnIntakeRet.apexClaim_clear c _ (Or.inl ⟨i,rfl⟩)).1 r
                  hr
  | claim => exact (Tile.Construction.Intake.OwnIntakeRet.apexClaim_clear c _ (Or.inr rfl)).1 r hr
  | ret _ => exact hr'.elim
  | cd _ => exact hr'.elim

theorem retCd_functional (c : ReceiverContext code) (r r' : ReceiverRole hcode hseed c)
    (hr : IsRetCd r) (hr' : IsRetCd r') (hp : r.move.1 = r'.move.1) :
    r.move.2 = r'.move.2 := by
  cases r with
  | ret i =>
    cases r' with
    | ret j => exact congrArg Prod.snd (List.inj_on_of_nodup_map
        (Tile.Construction.Return.RetCdFunctional.ret_pos_nodup c) (List.get_mem _ i)
            (List.get_mem _ j) hp)
    | cd j => exact absurd hp (Tile.Construction.Return.RetCdFunctional.ret_ne_cd c i j)
    | _ => exact hr'.elim
  | cd i =>
    cases r' with
    | ret j => exact absurd hp.symm (Tile.Construction.Return.RetCdFunctional.ret_ne_cd c j i)
    | cd j => exact congrArg Prod.snd (List.inj_on_of_nodup_map
        (Tile.Construction.Return.RetCdFunctional.cd_pos_nodup c) (List.get_mem _ i)
            (List.get_mem _ j) hp)
    | _ => exact hr'.elim
  | _ => exact hr.elim

theorem receiver_consistent (c : ReceiverContext code) :
    SiteConsistent ((receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move) := by
  intro a ha b hb hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
  rcases receiverRoles_cases c r hr with hr | hr
  · rcases receiverRoles_cases c r' hr' with hr' | hr'
    · have he := Tile.Construction.Intake.Sites.role_eq_of_site c hr hr' hp
      exact congrArg (fun r => r.move.2) he
    · exact False.elim (retCd_ne_intake c r' r hr'
        (Tile.Construction.Intake.Bands.isIntake_of_mem c r hr) hp.symm)
  · rcases receiverRoles_cases c r' hr' with hr' | hr'
    · exact False.elim (retCd_ne_intake c r r' hr
        (Tile.Construction.Intake.Bands.isIntake_of_mem c r' hr') hp)
    · exact retCd_functional c r r' hr hr' hp

theorem desiredList_eq (c : ReceiverContext code) (take : SelectStationRole) :
    desiredList (hcode := hcode) (hseed := hseed) c take =
      (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move ++
        entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take) := by
  rw [receiverRoles_moves]
  simp only [desiredList, List.append_assoc]

theorem consistent (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    SiteConsistent (desiredList (hcode := hcode) (hseed := hseed) c take) := by
  rw [desiredList_eq]
  intro a ha b hb hp
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp hb with hb | hb
    · exact receiver_consistent c a ha b hb hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      exact False.elim (Tile.Construction.Select.OwnClearance.station_ne_receiver c s
        (chosen_roles_native c take hrole s hs) r hp.symm)
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      exact False.elim (Tile.Construction.Select.OwnClearance.station_ne_receiver c s
        (chosen_roles_native c take hrole s hs) r hp)
    · exact select_consistent c take hrole a ha b hb hp

theorem stock (c : ReceiverContext code) (take : SelectStationRole) :
    ∀ a ∈ desiredList (hcode := hcode) (hseed := hseed) c take,
      a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  rw [desiredList_eq]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rcases receiverRoles_cases c r hr with hr | hr
    · exact Tile.Construction.Intake.Stock.role_mem_star c r
        (Tile.Construction.Intake.Bands.isIntake_of_mem c r hr)
    · cases r with
      | ret i => exact Tile.Construction.Intake.PreEntryScript.ret_moves_stock c _
                  (List.get_mem _ i)
      | cd i => exact Tile.Construction.Intake.PreEntryScript.cd_moves_stock c _ (List.get_mem _ i)
      | _ => exact hr.elim
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact Tile.Construction.Progress.CaseEntrySf.station_mem_stock r

theorem cube (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ a ∈ desiredList (hcode := hcode) (hseed := hseed) c take,
      Tile.Construction.Progress.FiniteEnvelope.InCube code c.receiver a.1 := by
  rw [desiredList_eq]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact Tile.Construction.Intake.ReceiverCube.receiverCube c r
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have hn := chosen_roles_native c take hrole r hr
    have hc := Tile.Construction.Select.Cube.selectCube r ⟨c, hn⟩
    have hs : r.word.sender = c.receiver := by rw [hn.1]; rfl
    simpa only [Tile.Construction.Progress.FiniteEnvelope.InCube, hs] using hc

theorem claim_mem (c : ReceiverContext code) (take : SelectStationRole) :
    (c.centre hcode hseed, c.claimTile) ∈
      desiredList (hcode := hcode) (hseed := hseed) c take := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨.claim, by simp [intakeRoles], rfl⟩

theorem decode (c : ReceiverContext code) {p : Nat} {side : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.original.bits p side)
    (take : SelectStationRole) (hrole : ScriptRole hcode hseed c take)
    (htake : take.IsTake) (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount
        code.tiles.length)
    (hcol : take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 k)
    (t : TileType 2 (GluePort code.Label))
    (hcand : Tile.Construction.Select.Sites.cand code code.tiles.length (2 + c.side) k = some t)
    (X : RawAssembly 3 (GluePort String))
    (hall : ∀ a ∈ desiredList (hcode := hcode) (hseed := hseed) c take,
      X a.1 = some a.2) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
        c.receiver = some t := by
  apply Tile.Construction.Intake.ProspectiveReceiver.decode_from_script c hEnc take hrole htake k hk
      hcol t hcand X
  · exact hall _ (claim_mem c take)
  · intro a ha
    apply hall a
    exact List.mem_append_right _ (List.mem_append_right _ ha)

theorem intake_ends_claim (c : ReceiverContext code) :
    ∃ front : List Move, intakeScript hcode hseed c = front ++
        [(c.centre hcode hseed,c.claimTile)] := by
  simp only [intakeScript, intakeRoles, List.map_append, List.map_cons, List.map_nil]
  exact ⟨_, rfl⟩

theorem link_sLink {a b : Move} (h : Link hcode hseed a b) :
    Tile.Construction.Intake.DeliveryLinks.SLink a b := by
  obtain ⟨e, hp, hb⟩ := h
  exact ⟨e, hp, by simpa only [Tile.Construction.Platform.Construction.simulator_glue] using hb⟩

/-- The two splices are at the very same claim tile and the chosen prefix's own LU. -/
theorem serial (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) (hcol : 0 < take.column.val) :
    Tile.Construction.Intake.DeliveryLinks.Serial (desiredList (hcode := hcode) (hseed := hseed) c
        take) := by
  obtain ⟨lu, tail, hs, hc, hi⟩ := Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_first
      take hcol
  have hlu0 := chosen_roles_native c take hrole lu (by rw [hs]; exact List.mem_cons_self)
  have hlu : IsEntryRole hcode hseed c lu :=
    ⟨hlu0.1,hlu0.2.1,hlu0.2.2.1,hlu0.2.2.2,hc,hi⟩
  have hselect : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      ((lu.position,lu.tile) :: entryScript tail) := by
    have hh := Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_serial take hrole.2.2.1
    have hh' := List.isChain_iff_getElem.mpr hh
    simpa only [entryScript, hs, List.map_cons] using hh'
  have hpre := (Tile.Construction.Intake.PreEntryScript.script_chain c lu hlu).imp
    (fun _ _ h => link_sLink (hcode := hcode) (hseed := hseed)
      (Tile.Construction.Intake.PreEntryScript.shared_link (hcode := hcode) (hseed := hseed) h))
  rw [Tile.Construction.Intake.PreEntryScript.script_eq] at hpre
  have hpre' : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      (((c.centre hcode hseed,c.claimTile) :: (c.retMoves hcode hseed ++ c.cdMoves hcode hseed)) ++
        [(lu.position,lu.tile)]) := by
    simpa only [List.cons_append, List.append_assoc] using hpre
  have hm := Tile.Construction.Intake.PreEntryScript.chain_splice
    ((c.centre hcode hseed,c.claimTile) :: (c.retMoves hcode hseed ++ c.cdMoves hcode hseed))
    (lu.position,lu.tile) (entryScript tail) hpre' hselect
  obtain ⟨front,hfront⟩ := intake_ends_claim c
  have hint : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      (front ++ [(c.centre hcode hseed,c.claimTile)]) := by
    rw [← hfront]
    exact (Tile.Construction.Intake.Parents.intake_chain c).imp (fun _ _ h => link_sLink h)
  have hall := Tile.Construction.Intake.PreEntryScript.chain_splice front
      (c.centre hcode hseed,c.claimTile)
    (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++
      ((lu.position,lu.tile) :: entryScript tail)) hint
    (by simpa only [List.cons_append, List.append_assoc] using hm)
  have hd : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      (desiredList (hcode := hcode) (hseed := hseed) c take) := by
    simpa only [desiredList, hfront, entryScript, hs, List.map_cons,
      List.append_assoc, List.singleton_append] using hall
  exact List.isChain_iff_getElem.mp hd

theorem headRole_move (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hr : IsHeadRole r) :
    r.move = Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver
        c.side := by
  obtain ⟨col,i,hcol,hi,he⟩ := Tile.Construction.Select.SeamReification.q6FirstMove hcode hseed c
  cases r with
  | q6 col' i' =>
    have hc : col' = col := Fin.ext (hr.1.trans hcol.symm)
    subst col'
    have hit : i' = i := Fin.ext (hr.2.trans hi.symm)
    subst i'
    exact he
  | _ => exact hr.elim

/-- HEAD is the first full tile, irrespective of its present occupancy. -/
theorem head_first (c : ReceiverContext code) (take : SelectStationRole) :
    (desiredList (hcode := hcode) (hseed := hseed) c take).head? =
      some (Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver
          c.side) := by
  have hn : intakeRoles hcode hseed c ≠ [] := by
    intro he
    have hm : (ReceiverRole.claim : ReceiverRole hcode hseed c) ∈ intakeRoles hcode hseed c := by
      simp [intakeRoles]
    rw [he] at hm
    exact List.not_mem_nil hm
  cases he : intakeRoles hcode hseed c with
  | nil => exact False.elim (hn he)
  | cons r rs =>
    have hr := Tile.Construction.Intake.Parents.intake_first_role c ⟨0,by rw [he]; simp⟩ rfl
    have hr' : IsHeadRole r := by
        simpa only [List.get_eq_getElem, he, List.getElem_cons_zero] using hr
    simp only [desiredList, intakeScript, he, List.map_cons, List.cons_append, List.head?_cons]
    exact congrArg some (headRole_move c r hr')

/-- The same concrete TAKE terminates the whole continuation. -/
theorem take_last (c : ReceiverContext code) (take : SelectStationRole) :
    (desiredList (hcode := hcode) (hseed := hseed) c take).getLast? =
      some (take.position,take.tile) := by
  have he : Tile.Construction.Progress.CaseEntrySf.currentStation take
      ⟨take.slot.val + 1 - 1, by omega⟩ = take := by
    cases take
    rfl
  have hl : (Tile.Construction.Progress.CaseEntrySf.currentColumnRoles take).getLast? =
      some take := by
    rw [Tile.Construction.Progress.CaseEntrySf.currentColumnRoles,
      Tile.Construction.Reset.ForwardChain.finMap_last _ (by omega), he]
  simp only [desiredList, entryScript, List.getLast?_append, List.getLast?_map,
    Tile.Construction.Progress.CaseEntrySf.rolesThroughTake, hl, Option.some_or, Option.map_some]

/-- A syntactic HEAD/rest split of the exact list. -/
theorem head_split (c : ReceiverContext code) (take : SelectStationRole) :
    ∃ rest : List Move, desiredList (hcode := hcode) (hseed := hseed) c take =
      Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver c.side ::
          rest := by
  have hh := head_first (hcode := hcode) (hseed := hseed) c take
  cases he : desiredList (hcode := hcode) (hseed := hseed) c take with
  | nil => simp only [he, List.head?_nil, reduceCtorEq] at hh
  | cons a rest =>
    have ha : a = Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver
        c.side := by
      simpa only [he, List.head?_cons, Option.some.injEq] using hh
    exact ⟨rest, congrArg (fun a => a :: rest) ha⟩

/-- All static continuation facts are constructed for the requested binding tile.
The facing bay is supplied; ambient compatibility and a delivery prefix are not asserted. -/
theorem specified_continuation_exists
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
    (y : Position 2) (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    ∃ (take : SelectStationRole) (rest : List Move),
      let c := Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion
      let script := desiredList (hcode := hcode) (hseed := hseed) c take
      ScriptRole hcode hseed c take ∧ take.IsTake ∧
      script = Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y c.side ::
          rest ∧
      script.getLast? = some (take.position,take.tile) ∧
      Tile.Construction.Intake.DeliveryLinks.Serial script ∧
      (∀ a ∈ script, a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
      (∀ a ∈ script, Tile.Construction.Progress.FiniteEnvelope.InCube code y a.1) ∧
      SiteConsistent script ∧
      ∀ X : RawAssembly 3 (GluePort String),
        (∀ a ∈ script, X a.1 = some a.2) →
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
            y = some t := by
  let c := Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
      futureVersion
  obtain ⟨take,j,hr,hta,hk,hcol,hcand,hs,hd⟩ :=
    Tile.Construction.Intake.ProspectiveReceiver.specified_take_exists y e sel bay hface
      futureGate futureHead futureVersion t ht hb
  obtain ⟨rest,hrst⟩ := head_split c take
  have hy : c.receiver = y := hface
  have hpos : 0 < take.column.val := by
      rw [hcol]; unfold Tile.Construction.Select.Sites.siteBit; omega
  refine ⟨take,rest,hr,hta,?_,take_last c take,serial c take hr hpos,stock c take,?_,
    consistent c take hr,?_⟩
  · simpa only [hy] using hrst
  · simpa only [hy] using cube c take hr
  · intro X hall
    have hEnc := Tile.Construction.Intake.ProspectiveReceiver.context_encodes_exit sel bay
      futureGate futureHead futureVersion
    rw [← hy]
    exact decode c hEnc take hr hta _ hk hcol t hcand X hall

#print axioms chosen_roles_native
#print axioms chosen_select_functional
#print axioms consistent
#print axioms stock
#print axioms cube
#print axioms decode
#print axioms serial
#print axioms head_first
#print axioms take_last
#print axioms specified_continuation_exists
end
end Tile.Construction.Intake.DesiredTakeContinuation
