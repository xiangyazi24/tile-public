/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.InteriorLift
import Tile.Construction.Intake.Parents
import Tile.Construction.Intake.Sites
import Tile.Construction.Reset.EntryCover
import Tile.Construction.Probe.Contact
import Tile.Construction.Probe.Terminal
import Tile.Construction.Chain.ProbeRegistration
import Tile.Construction.Probe.Registration

set_option autoImplicit false

namespace Tile.Construction.Reset.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn turn_opp)
open Tile.Construction.Passes.Driver
open Tile.Construction.FrameZero.Probe (keepReset)
open Tile.Construction.Prefix.ProbeReader (Label labelSpell rawTile)
open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces faces spell)
open Tile.Construction.Probe.Receivers (stile rtile)

noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData


/-- A successful typed RESET decoder identifies the full installed U* receiver.
The U5 producer is needed by the existing whole-U* pullback theorem. -/
theorem star_reset_decoded_receiver
    (j : Fin 4) (g : Port)
    (y0 : PhysicalTile 3 String)
    (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hprod : y0 dy = some (Tile.Construction.Frames.Frozen.label j (spell g)))
    (f : Direction 3) (r' : Role)
    (hdec : Tile.Construction.Probe.TailRouteReset.DR f g = some (typedFaces r'))
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : x (turn j f) = some (Tile.Construction.Frames.Frozen.label j (spell g))) :
    x = rtile j r' := by
  obtain ⟨y, rfl, hy, halt⟩ := Tile.Construction.Probe.Receivers.reset_recv j g
    y0 hy0 dy hprod (turn j f) x hx hface
  rw [Equiv.symm_apply_apply] at hy halt
  rcases halt with hs | hr | ⟨_, hlau⟩
  · obtain ⟨a, ha, rfl, l, had, hsp⟩ :=
      Tile.Construction.Probe.Receivers.station_pull_port hs hy
    rcases Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases g l hsp with
      ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
    · have hf : f = yp := Tile.Construction.Probe.StationFaces.rs_face ha had trivial
      subst f
      have hn : Tile.Construction.Probe.TailRouteReset.DR yp (.continueIn q) = none := rfl
      rw [hn] at hdec
      cases hdec
    · have hf : f = yp := Tile.Construction.Probe.StationFaces.rs_face ha had trivial
      subst f
      have hn : Tile.Construction.Probe.TailRouteReset.DR yp (.terminalIn q) = none := rfl
      rw [hn] at hdec
      cases hdec
    · change (none : Option (PhysicalTile 3 Port)) = some (typedFaces r') at hdec
      cases hdec
  · obtain ⟨r, _, rfl, g', hg', hsp⟩ := Tile.Construction.Probe.Receivers.reset_pull hr hy
    have hgg : g' = g := Tile.Construction.Probe.TailSpellReflectReset.spell_injective hsp
    subst g'
    have hr : typedFaces r ∈ Tile.Construction.Probe.TailRouteReset.stockT :=
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    rcases Tile.Construction.Probe.TailRouteReset.DR_ok _ hr f g hg' with hn | hd
    · rw [hdec] at hn
      cases hn
    · have heq : typedFaces r = typedFaces r' :=
        Option.some.inj (hd.symm.trans hdec)
      have hfaces : faces r = faces r' := by
        funext e
        change (typedFaces r e).map spell = (typedFaces r' e).map spell
        rw [heq]
      exact congrArg (Tile.Construction.Probe.TailOwnPlatform.inst j) hfaces
  · obtain ⟨p, hp⟩ : ∃ p : Bool,
        spell g = labelSpell (.north (.lo p .head 3)) := by
      rcases hlau with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    rcases Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases g _ hp with
      ⟨q, _, hl⟩ | ⟨q, _, hl⟩ | ⟨q, rfl, _⟩
    · cases hl
    · cases hl
    · change (none : Option (PhysicalTile 3 Port)) = some (typedFaces r') at hdec
      cases hdec

/-- Both HEAD launch parities, with full installed tile equality. -/
theorem star_head_launch_receiver
    (j : Fin 4) (p : Bool)
    (y0 : PhysicalTile 3 String)
    (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hprod : y0 dy = some (Tile.Construction.Frames.Frozen.label j
      (labelSpell (.north (.lo p .head 3)))))
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : x (turn j zm) = some (Tile.Construction.Frames.Frozen.label j
      (labelSpell (.north (.lo p .head 3))))) :
    x = stile j (rawTile p .head false .lu) := by
  exact Tile.Construction.Probe.Registration.star_decoded_receiver j zm
    (.north (.lo p .head 3)) (rawTile p .head false .lu) rfl
    y0 hy0 dy hprod x hx hface

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- This computes an existing row index, preserving the receiver context. -/
def nextResetRow (c : ReceiverContext code) (row : Fin c.height) :
    Fin (c.height + 1) :=
  ⟨row.val + 1, Nat.succ_lt_succ row.isLt⟩

theorem probe_nonempty (c : ReceiverContext code)
    (row : Fin (c.height + 1)) :
    0 < (c.probeMoves hcode hseed row).length := by
  have hh := Tile.Construction.Intake.Parents.context_probe_head
    (hcode := hcode) (hseed := hseed) c row
  cases hl : c.probeMoves hcode hseed row with
  | nil => rw [hl] at hh; cases hh
  | cons a tail => simp

theorem probe_first_get (c : ReceiverContext code)
    (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).get
        ⟨0, probe_nonempty (hcode := hcode) (hseed := hseed) c row⟩ =
      Tile.Construction.Intake.Parents.probeFirst c row.val := by
  have hh := Tile.Construction.Intake.Parents.context_probe_head
    (hcode := hcode) (hseed := hseed) c row
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
    (probe_nonempty (hcode := hcode) (hseed := hseed) c row)] at hh
  rw [List.get_eq_getElem]
  exact Option.some.inj hh

/-- A selector over the original bounded source indices; no source model is changed. -/
def resetAfter (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ReceiverRole hcode hseed c :=
  if hn : i.val + 1 < (c.resetMoves hcode hseed row).length then
    .reset row ⟨i.val + 1, hn⟩
  else
    .probe (nextResetRow c row)
      ⟨0, probe_nonempty (hcode := hcode) (hseed := hseed) c
        (nextResetRow c row)⟩

theorem resetAfter_edge (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ReceiverEdge (.reset row i) (resetAfter c row i) := by
  unfold resetAfter
  split_ifs with hn
  · exact ReceiverEdge.reset row i ⟨i.val + 1, hn⟩ rfl
  · exact ReceiverEdge.resetProbe row (nextResetRow c row) i _ rfl
      (by have := i.isLt; omega) rfl

theorem resetAfter_move_next (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length) :
    (resetAfter c row i).move =
      (c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩ := by
  simp only [resetAfter, dif_pos hn, ReceiverRole.move]

theorem resetAfter_move_probe (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length) :
    (resetAfter c row i).move =
      (c.probeMoves hcode hseed (nextResetRow c row)).get
        ⟨0, probe_nonempty (hcode := hcode) (hseed := hseed) c
          (nextResetRow c row)⟩ := by
  have hn : ¬ i.val + 1 < (c.resetMoves hcode hseed row).length := by omega
  simp only [resetAfter, dif_neg hn, ReceiverRole.move]

/-- Pull a bond between two specified installed reset tiles back to one
typed port. No receiver-family or source-index witness is discarded. -/
theorem rtile_typed_contact (j : Fin 4) (r r' : Role) (d : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (rtile j r) (rtile j r') (turn j d)) :
    ∃ g : Port, typedFaces r d = some g ∧
      typedFaces r' d.opposite = some g := by
  obtain ⟨s, hp, hc⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hc' : rtile j r' (turn j d.opposite) = some s := by
    simpa only [← turn_opp] using hc
  cases hg : typedFaces r d with
  | none =>
      rw [Tile.Construction.Probe.Receivers.rtile_none j r d hg] at hp
      cases hp
  | some g =>
      have ep : Tile.Construction.Frames.Frozen.label j (spell g) = s :=
        Option.some.inj
          ((Tile.Construction.Probe.Receivers.rtile_face j r d g hg).symm.trans hp)
      cases hg' : typedFaces r' d.opposite with
      | none =>
          rw [Tile.Construction.Probe.Receivers.rtile_none j r' d.opposite hg'] at hc'
          cases hc'
      | some g' =>
          have ec : Tile.Construction.Frames.Frozen.label j (spell g') = s :=
            Option.some.inj
              ((Tile.Construction.Probe.Receivers.rtile_face j r' d.opposite g' hg').symm.trans hc')
          have he : g' = g := Tile.Construction.Probe.TailSpellReflectReset.spell_injective
            (Tile.Construction.Frames.Frozen.label_injective j (ec.trans ep.symm))
          subst g'
          exact ⟨g, rfl, rfl⟩

theorem role_input_DR (r : Role) (g : Port)
    (hg : typedFaces r (Tile.Construction.Probe.ResetFaces.rIn r) = some g) :
    Tile.Construction.Probe.TailRouteReset.DR (Tile.Construction.Probe.ResetFaces.rIn r) g =
      some (typedFaces r) := by
  cases r with
  | serial q ph i =>
      change Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i
        (Tile.Construction.Probe.TailRouteReset.inFace ph i) = some g at hg
      rw [Tile.Construction.Probe.TailRouteReset.serial_in] at hg
      have he : Tile.Construction.Probe.TailRouteReset.inPort q ph i = g := Option.some.inj hg
      change Tile.Construction.Probe.TailRouteReset.DR
          (Tile.Construction.Probe.TailRouteReset.inFace ph i) g =
        some (Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i)
      rw [← he]
      exact Tile.Construction.Probe.TailRouteReset.DR_in q ph i
  | fork q first =>
      cases first
      · change Tile.Construction.Prefix.ProbeResetLN.forkTile q false xp = some g at hg
        have he : Port.arrive q = g := by
          simpa [Tile.Construction.Prefix.ProbeResetLN.forkTile] using hg
        change Tile.Construction.Probe.TailRouteReset.DR xp g =
          some (Tile.Construction.Prefix.ProbeResetLN.forkTile q false)
        rw [← he]
        simp
            [Tile.Construction.Probe.TailRouteReset.DR,
            Tile.Construction.Probe.TailRouteReset.candR,
          Tile.Construction.Prefix.ProbeResetLN.forkTile]
      · change Tile.Construction.Prefix.ProbeResetLN.forkTile q true xp = some g at hg
        have he : Port.tailFork q = g := by
          simpa [Tile.Construction.Prefix.ProbeResetLN.forkTile] using hg
        change Tile.Construction.Probe.TailRouteReset.DR xp g =
          some (Tile.Construction.Prefix.ProbeResetLN.forkTile q true)
        rw [← he]
        simp
            [Tile.Construction.Probe.TailRouteReset.DR,
            Tile.Construction.Probe.TailRouteReset.candR,
          Tile.Construction.Prefix.ProbeResetLN.forkTile]
  | guard => cases hg

private theorem serial_face_eq_out
    {q : Bool} {ph : Tile.Construction.Prefix.ProbeResetLN.Phase}
    {i : Fin (Tile.Construction.Prefix.ProbeResetLN.points ph).length}
    {d : Direction 3} {g : Port}
    (h : typedFaces (.serial q ph i) d = some g)
    (hn : d ≠ Tile.Construction.Probe.TailRouteReset.inFace ph i) :
    d = Tile.Construction.Probe.TailRouteReset.outFace ph i := by
  change Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i d = some g at h
  rw [Tile.Construction.Probe.TailRouteReset.serial_eq] at h
  by_contra ho
  simp only [if_neg ho, if_neg hn] at h
  cases h

private theorem fork_noninput_faces
    {q first : Bool} {d : Direction 3} {g : Port}
    (h : typedFaces (.fork q first) d = some g) (hn : d ≠ xp) :
    d = zm ∨ d = zp := by
  change Tile.Construction.Prefix.ProbeResetLN.forkTile q first d = some g at h
  by_cases hm : d = zm
  · exact Or.inl hm
  by_cases hp : d = zp
  · exact Or.inr hp
  simp only [Tile.Construction.Prefix.ProbeResetLN.forkTile, if_neg hn, if_neg hm, if_neg hp] at h
  cases h

/-- A conditional support lemma, instantiated below with the original Blk
and proved input/fork membership. It adds no source certificate. -/
theorem reset_unblocked_dir_unique
    (j : Fin 4) (v : Position 3) (B : List (Position 3)) (r : Role)
    (hin : nbr v (turn j (Tile.Construction.Probe.ResetFaces.rIn r)) ∈ B)
    (hfork : ∀ q first, r = .fork q first →
      nbr v (turn j zm) ∈ B ∨ nbr v (turn j zp) ∈ B)
    {d d' : Direction 3} {g g' : Port}
    (hd : typedFaces r d = some g) (hd' : typedFaces r d' = some g')
    (hfree : nbr v (turn j d) ∉ B)
    (hfree' : nbr v (turn j d') ∉ B) : d = d' := by
  have hdin : d ≠ Tile.Construction.Probe.ResetFaces.rIn r := by
    intro he
    apply hfree
    simpa only [he] using hin
  have hd'in : d' ≠ Tile.Construction.Probe.ResetFaces.rIn r := by
    intro he
    apply hfree'
    simpa only [he] using hin
  cases r with
  | serial q ph i =>
      exact (serial_face_eq_out hd hdin).trans
        (serial_face_eq_out hd' hd'in).symm
  | fork q first =>
      have hdposs := fork_noninput_faces hd hdin
      have hd'poss := fork_noninput_faces hd' hd'in
      rcases hfork q first rfl with hm | hp
      · have hdm : d ≠ zm := by
          intro he
          apply hfree
          simpa only [he] using hm
        have hd'm : d' ≠ zm := by
          intro he
          apply hfree'
          simpa only [he] using hm
        exact (hdposs.resolve_left hdm).trans (hd'poss.resolve_left hd'm).symm
      · have hdp : d ≠ zp := by
          intro he
          apply hfree
          simpa only [he] using hp
        have hd'p : d' ≠ zp := by
          intro he
          apply hfree'
          simpa only [he] using hp
        exact (hdposs.resolve_right hdp).trans (hd'poss.resolve_right hd'p).symm
  | guard => cases hd

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

theorem resetSites_mem_Blk (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (q : Position 3) (hq : q ∈ resetSites c row) :
    q ∈ (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change q ∈ (needs hcode hseed (.receiver c (.reset row))).map Need.position
  unfold needs
  have hn : (⟨.cut, q⟩ : Need) ∈ receiverNeeds hcode hseed c (.reset row) := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact List.mem_map.mpr ⟨_, hn, rfl⟩

theorem reset_guide_mem (c : ReceiverContext code) (row : Fin c.height)
    (m : Nat) (hm : m ≤ (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length) :
    c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate (pos (-32*(m : Int)) 0 0) (pos 31 8 6))) ∈
        resetSites c row := by
  apply List.mem_map.mpr
  refine ⟨Position.translate (pos (-32*(m : Int)) 0 0) (pos 31 8 6), ?_, rfl⟩
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  refine List.mem_map.mpr ⟨(m : Int), ?_, rfl⟩
  change (m : Int) ∈ (List.range ((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds
      row.val).length + 1)).flatMap
    (fun a : Nat => [(a : Int)])
  exact List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm), by simp⟩

theorem reset_head_stop_mem (c : ReceiverContext code) (row : Fin c.height) :
    c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate
        (pos (-32*((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length : Int)) 0
            0)
        (pos (-1) 8 4))) ∈ resetSites c row := by
  unfold resetSites
  apply List.mem_map.mpr
  refine ⟨_, ?_, rfl⟩
  apply List.mem_append_right
  exact List.mem_singleton_self _

theorem placed_nbr (c : ReceiverContext code) (v q : Position 3) (d : Direction 3) :
    nbr (c.place (Position.translate v q)) (turn c.turn d) =
      c.place (Position.translate v (nbr q d)) := by
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn d).step
    (c.place (Position.translate v q)) = _
  rw [← Tile.Construction.Intake.Chain.place_step]
  exact congrArg c.place (Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate v q d)

theorem first_fork_upper_blocked (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    nbr (c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val) (pos 31 8 5)))
      (turn c.turn zp) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  rw [placed_nbr]
  have hp : nbr (pos 31 8 5) zp =
      Position.translate (pos (-32*(0 : Int)) 0 0) (pos 31 8 6) := by decide
  rw [hp]
  exact resetSites_mem_Blk c row i _ (reset_guide_mem c row 0 (Nat.zero_le _))

theorem middle_fork_upper_blocked (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (m : Nat) (hm : m < (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length) :
    nbr (c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate (pos (-32*(m : Int)) 0 0) (pos (-1) 8 5))))
      (turn c.turn zp) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  rw [placed_nbr]
  have hp : nbr (Position.translate (pos (-32*(m : Int)) 0 0) (pos (-1) 8 5)) zp =
      Position.translate (pos (-32*((m+1 : Nat) : Int)) 0 0) (pos 31 8 6) := by
    rw [Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
        Tile.Construction.Prefix.ProbeTailRoutePt.nbr_zp]
    funext a
    fin_cases a <;> simp [Position.translate, pos] <;> ring
  rw [hp]
  exact resetSites_mem_Blk c row i _ (reset_guide_mem c row (m+1) (by omega))

theorem final_fork_lower_blocked (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    nbr (c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate
        (pos (-32*((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length : Int)) 0
            0)
        (pos (-1) 8 5)))) (turn c.turn zm) ∈
      (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  rw [placed_nbr, Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
      Tile.Construction.Prefix.ProbeTailRoutePt.nbr_zm]
  exact resetSites_mem_Blk c row i _ (reset_head_stop_mem c row)

theorem return_mem {S : System 3 String} {side : Fin 4}
    {p : Tile.Construction.Prefix.Q6serGen.Parity}
    {first : Bool} {w : List Bool} {a : S.Placement}
    (ha : a ∈ (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).passSchedule S first
        w) :
    ∃ k, k < w.length ∧ ∃ f : Bool, ∃ b : PhysicalMove 3 String,
      b ∈ Tile.Construction.Prefix.ProbeTailDrivers.colS side p f ∧
      a = Move.toPlacement S
        (translateMove ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin k)
            b) := by
  induction w generalizing first with
  | nil =>
      change a ∈ [] at ha
      cases ha
  | cons bit w ih =>
      change a ∈ (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).stationSchedule S first bit w.length ++
        (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).passSchedule S false w
            at ha
      rcases List.mem_append.mp ha with ha | ha
      · change a ∈ ((Tile.Construction.Prefix.ProbeTailDrivers.colS side p first).map
          (translateMove ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin
              w.length))).map
            (Move.toPlacement S) at ha
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
        exact ⟨w.length, by simp, first, b, hb, rfl⟩
      · obtain ⟨k, hk, f, b, hb, he⟩ := ih (first := false) ha
        exact ⟨k, by simp only [List.length_cons]; omega, f, b, hb, he⟩

theorem tail_support (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    {a : PhysicalMove 3 String} (ha : a ∈ Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS side
        p) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧ a.2 = rtile (side + 2) r ∧
      (∀ q first, r = .fork q first → a.1 = pos 31 8 5) := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    refine ⟨Tile.Construction.Reset.TailHead.tailRole p j, rfl, ?_, rfl, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.tailRole]
    · intro q first h
      simp [Tile.Construction.Reset.TailHead.tailRole] at h
  · have hb' : b = Tile.Construction.Reset.TailHead.forkSourceMove p true :=
      List.mem_singleton.mp hb
    subst b
    refine ⟨Tile.Construction.Reset.TailHead.forkRole p true, rfl, ?_, rfl, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.forkRole]
    · intro q first h
      rfl

theorem col_support (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool)
    {a : PhysicalMove 3 String} (ha : a ∈ Tile.Construction.Prefix.ProbeTailDrivers.colS side p
        first) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧ a.2 = rtile (side + 2) r ∧
      (∀ q f, r = .fork q f → a.1 = pos (-1) 8 5) := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hlo | hwest
    · cases first with
      | false =>
          change b ∈ (List.finRange 47).map (Tile.Construction.Reset.LowerMiddle.sourceMove p)
              at hlo
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlo
          refine ⟨Tile.Construction.Reset.LowerMiddle.lowerMiddleRole p j, rfl, ?_, rfl, ?_⟩
          · simp [Tile.Construction.Reset.LowerMiddle.lowerMiddleRole]
          · intro q f h
            simp [Tile.Construction.Reset.LowerMiddle.lowerMiddleRole] at h
      | true =>
          change b ∈ (List.finRange 47).map (Tile.Construction.Reset.LowerFirst.sourceMove p) at hlo
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlo
          refine ⟨Tile.Construction.Reset.LowerFirst.lowerFirstRole p j, rfl, ?_, rfl, ?_⟩
          · simp [Tile.Construction.Reset.LowerFirst.lowerFirstRole]
          · intro q f h
            simp [Tile.Construction.Reset.LowerFirst.lowerFirstRole] at h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hwest
      refine ⟨Tile.Construction.Reset.West.westRole p j, rfl, ?_, rfl, ?_⟩
      · simp [Tile.Construction.Reset.West.westRole]
      · intro q f h
        simp [Tile.Construction.Reset.West.westRole] at h
  · have hb' : b = Tile.Construction.Reset.TailHead.forkSourceMove p false :=
      List.mem_singleton.mp hb
    subst b
    refine ⟨Tile.Construction.Reset.TailHead.forkRole p false, rfl, ?_, rfl, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.forkRole]
    · intro q f h
      rfl

theorem head_support (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat)
    {a : PhysicalMove 3 String} (ha : a ∈ Tile.Construction.Prefix.ProbeTailDrivers.headMovesS side
        p n) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧ a.2 = rtile (side + 2) r ∧
      (∀ q first, r ≠ .fork q first) := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  refine ⟨Tile.Construction.Reset.TailHead.headRole p j, rfl, ?_, rfl, ?_⟩
  · simp [Tile.Construction.Reset.TailHead.headRole]
  · intro q first h
    simp [Tile.Construction.Reset.TailHead.headRole] at h

theorem reset_origin_of_suffix (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (n k : Nat) (hk : k ≤ n) :
    Position.translate (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.col (-(n : Int))))
      ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin k) =
        pos (-32 * ((n-k : Nat) : Int)) 0 0 := by
  rw [Tile.Construction.Reset.ForwardChain.return_origin]
  funext a
  fin_cases a <;>
    simp [Position.translate, Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.col, pos,
      Nat.cast_sub hk] <;> ring

theorem translate_assoc' (u v w : Position 3) :
    Position.translate u (Position.translate v w) =
      Position.translate (Position.translate u v) w := by
  funext a
  simp only [Position.translate, Pi.add_apply]
  ring

/-- Actual resetScheduleAtS provenance, retaining the role and the actual
bounded residual-column origin used to prove fork blockers. -/
theorem reset_support (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧
      ((c.resetMoves hcode hseed row).get i).2 = rtile c.turn r ∧
      (∀ q first, r = .fork q first →
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zm) ∈
          (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zp) ∈
          (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk) := by
  let S := simulator code hcode hseed
  let p := Tile.Construction.Probe.RowFrame.rowParity row.val
  let n := (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length
  let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
  let a := (c.resetMoves hcode hseed row).get i
  have ha : a ∈ c.resetMoves hcode hseed row :=
    List.get_mem (c.resetMoves hcode hseed row) i
  rw [Tile.Construction.Intake.Parents.context_reset_eq] at ha
  change a ∈ (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS S c.side p n).map
    (Tile.Construction.Reset.ForwardChain.lanePlacement c v) at ha
  obtain ⟨pl, hpl, he⟩ := List.mem_map.mp ha
  change pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map
      (Move.toPlacement S) ++
    (Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS c.side p n).passSchedule S true
      (Tile.Construction.Probe.Reset.resetWord n) ++
    (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map (Move.toPlacement S)
        at hpl
  rcases List.mem_append.mp hpl with hleft | hhead
  · rcases List.mem_append.mp hleft with htail | hpass
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htail
      obtain ⟨r, hk, hg, htile, hfork⟩ := tail_support c.side p ht
      refine ⟨r, hk, hg, ?_, ?_⟩
      · change a.2 = _
        rw [← he]
        exact htile
      · intro q first hr
        have hp : a.1 = c.place (Position.translate v (pos 31 8 5)) := by
          rw [← he]
          change c.place (Position.translate v t.1) = _
          rw [hfork q first hr]
        right
        change nbr a.1 (turn c.turn zp) ∈ _
        rw [hp]
        exact first_fork_upper_blocked c row i
    · change pl ∈ ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).offset
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
            (-(n : Int))))).passSchedule S true
          (Tile.Construction.Probe.Reset.resetWord n) at hpass
      have hoff := Tile.Construction.Reset.ForwardChain.offset_passSchedule
        (S := S) (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p)
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int))))
            true
        (Tile.Construction.Probe.Reset.resetWord n)
      rw [hoff] at hpass
      obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp hpass
      obtain ⟨k, hk, f, t, ht, rfl⟩ := return_mem hpl0
      have hkn : k ≤ n := by
        simp only [Tile.Construction.Probe.Reset.resetWord, List.length_replicate] at hk
        omega
      let m := n - k
      have hm : m ≤ n := Nat.sub_le n k
      obtain ⟨r, hkeep, hg, htile, hfork⟩ := col_support c.side p f ht
      refine ⟨r, hkeep, hg, ?_, ?_⟩
      · change a.2 = _
        rw [← he]
        exact htile
      · intro q first hr
        have hp : a.1 = c.place (Position.translate v
            (Position.translate (pos (-32 * (m : Int)) 0 0) (pos (-1) 8 5))) := by
          rw [← he]
          change c.place (Position.translate v
            (Position.translate (Tile.Construction.Chain.Chain.cellPos
                (Tile.Construction.Chain.Chain.col (-(n : Int))))
              (Position.translate ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
                  p).origin k) t.1))) = _
          rw [hfork q first hr,
            translate_assoc' (Tile.Construction.Chain.Chain.cellPos
                (Tile.Construction.Chain.Chain.col (-(n : Int))))
              ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k),
            reset_origin_of_suffix c.side p n k hkn]
        by_cases hmn : m < n
        · right
          change nbr a.1 (turn c.turn zp) ∈ _
          rw [hp]
          exact middle_fork_upper_blocked c row i m hmn
        · have hmn' : m = n := by omega
          left
          change nbr a.1 (turn c.turn zm) ∈ _
          rw [hp, hmn']
          exact final_fork_lower_blocked c row i
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hhead
    obtain ⟨r, hk, hg, htile, hfork⟩ := head_support c.side p n ht
    refine ⟨r, hk, hg, ?_, ?_⟩
    · change a.2 = _
      rw [← he]
      exact htile
    · intro q first hr
      exact False.elim (hfork q first hr)

open Tile.Construction.Tower.PredCell Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

theorem reset_site_indices (c : ReceiverContext code)
    (row row' : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (j : Fin (c.resetMoves hcode hseed row').length)
    (h : ((c.resetMoves hcode hseed row).get i).1 =
      ((c.resetMoves hcode hseed row').get j).1) :
    row.val = row'.val ∧ i.val = j.val := by
  have hr := Tile.Construction.Intake.Sites.role_eq_of_site c
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c (.reset row i) trivial)
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c (.reset row' j) trivial) h
  exact ⟨congrArg (fun r : ReceiverRole hcode hseed c =>
    match r with | .reset r _ => r.val | _ => 0) hr,
    congrArg (fun r : ReceiverRole hcode hseed c =>
      match r with | .reset _ k => k.val | _ => 0) hr⟩

theorem reset_ne_probe (c : ReceiverContext code)
    (row : Fin c.height) (i : Fin (c.resetMoves hcode hseed row).length)
    (p : Fin (c.height+1)) (j : Fin (c.probeMoves hcode hseed p).length) :
    ((c.resetMoves hcode hseed row).get i).1 ≠
      ((c.probeMoves hcode hseed p).get j).1 := by
  intro h
  have hr := Tile.Construction.Intake.Sites.role_eq_of_site c
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c (.reset row i) trivial)
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c (.probe p j) trivial) h
  cases hr

theorem reset_ne_q6 (c : ReceiverContext code)
    (row : Fin c.height) (i : Fin (c.resetMoves hcode hseed row).length)
    (col : Fin c.original.bits.length) (j : Fin (c.q6Moves col).length) :
    ((c.resetMoves hcode hseed row).get i).1 ≠ ((c.q6Moves col).get j).1 := by
  intro h
  have hr := Tile.Construction.Intake.Sites.role_eq_of_site c
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c (.reset row i) trivial)
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c (.q6 col j) trivial) h
  cases hr

/-- Static separation of original source positions. No future birth or
ambient vacancy is assumed. -/
theorem reset_next_not_Blk (c : ReceiverContext code)
    (row : Fin c.height) (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length) :
    ((c.resetMoves hcode hseed row).get ⟨i.val+1, hn⟩).1 ∉
      (.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  intro h
  change ((c.resetMoves hcode hseed row).get ⟨i.val+1, hn⟩).1 ∈
    receiverPred c (.reset row i) ::
      ((needs hcode hseed (.receiver c (.reset row))).map Need.position ++
        cellsBefore (c.resetMoves hcode hseed row) i.val) at h
  simp only [needs, receiverNeeds, List.map_map, Function.comp_def, List.map_id,
    List.mem_cons, List.mem_append] at h
  rcases h with hpred | hneed | hprior
  · by_cases hp : 0 < i.val
    · rw [receiverPred, dif_pos hp] at hpred
      have he := (reset_site_indices c row row ⟨i.val+1, hn⟩
        ⟨i.val-1, by have := i.isLt; omega⟩ hpred).2
      change i.val+1 = i.val-1 at he
      omega
    · rw [receiverPred, dif_neg hp] at hpred
      let pr : Fin (c.height+1) := ⟨row.val, by have := row.isLt; omega⟩
      have hl := probe_nonempty (hcode := hcode) (hseed := hseed) c pr
      let j : Fin (c.probeMoves hcode hseed pr).length :=
        ⟨(c.probeMoves hcode hseed pr).length-1, by omega⟩
      have hj : j.val+1 = (c.probeMoves hcode hseed pr).length := by
        dsimp [j]
        omega
      change ((c.resetMoves hcode hseed row).get ⟨i.val+1, hn⟩).1 =
        lastCell c.gatePosition (c.probeMoves hcode hseed pr) at hpred
      rw [lastCell_of_last j hj] at hpred
      exact reset_ne_probe c row ⟨i.val+1, hn⟩ pr j hpred
  · obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hneed
    change q = _ at hqeq
    have hcut : ((c.resetMoves hcode hseed row).get ⟨i.val+1, hn⟩).1 ∈ resetSites c row :=
      hqeq ▸ hq
    rcases Tile.Construction.Reset.EntryCover.reset_point c row _ hcut with
      ⟨j, hj⟩ | ⟨k, hk, j, hj⟩ | ⟨hzero, col, j, hj⟩
    · exact reset_ne_probe c row ⟨i.val+1, hn⟩ _ j hj.symm
    · have he := (reset_site_indices c row
        ⟨k, by have := row.isLt; omega⟩ ⟨i.val+1, hn⟩ j hj.symm).1
      change row.val = k at he
      omega
    · exact reset_ne_q6 c row ⟨i.val+1, hn⟩ col j hj.symm
  · change ((c.resetMoves hcode hseed row).get ⟨i.val+1, hn⟩).1 ∈
      ((c.resetMoves hcode hseed row).take i.val).map Prod.fst at hprior
    obtain ⟨m, hm, hmpos⟩ := List.mem_map.mp hprior
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
    have hjlt : j.val < i.val ∧ j.val < (c.resetMoves hcode hseed row).length := by
      have hb : j.val < min i.val (c.resetMoves hcode hseed row).length := by
        simpa only [List.length_take] using j.isLt
      omega
    have hread : (c.resetMoves hcode hseed row).get ⟨j.val, hjlt.2⟩ = m := by
      simpa only [List.get_eq_getElem, List.getElem_take] using hj
    have he := (reset_site_indices c row row ⟨i.val+1, hn⟩ ⟨j.val, hjlt.2⟩
      ((congrArg Prod.fst hread).trans hmpos).symm).2
    change i.val+1 = j.val at he
    omega

open Tile.Construction.Probe.ResetFaces (rIn)

theorem get_zero_of_head {α : Type} {l : List α} {a : α}
    (h : 0 < l.length) (hh : l.head? = some a) : l.get ⟨0, h⟩ = a := by
  cases l with
  | nil => simp only [List.length_nil, Nat.not_lt_zero] at h
  | cons b l =>
      have hba : b = a := Option.some.inj hh
      simpa only [List.get_eq_getElem, List.getElem_cons_zero] using hba

theorem reset_next_out (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length) :
    ∃ d : Direction 3,
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn d) =
        ((c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩).1 ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        ((c.resetMoves hcode hseed row).get i).2
        ((c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩).2 (turn c.turn d) := by
  have hc := (List.isChain_iff_getElem.mp
    (Tile.Construction.Reset.ForwardChain.context_reset_chain c row)) i.val hn
  have hc' : Tile.Construction.Intake.Chain.Link hcode hseed
      ((c.resetMoves hcode hseed row).get i)
      ((c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩) := by
    simpa only [List.get_eq_getElem] using hc
  obtain ⟨back, hback, hpos⟩ := hc'
  let d := (turn c.turn).symm back.opposite
  have hd : turn c.turn d = back.opposite := by simp [d]
  refine ⟨d, ?_, ?_⟩
  · rw [hd]
    change nbr ((c.resetMoves hcode hseed row).get i).1 back.opposite = _
    rw [← hback]
    exact nbr_nbr_opposite _ back
  · rw [Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []] at hpos
    rw [hd]
    exact Tile.Construction.Select.InteriorLift.bond_flip _ _ back hpos

theorem reset_source_trace (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧
      ((c.resetMoves hcode hseed row).get i).2 = rtile c.turn r ∧
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn (rIn r)) =
        (AuthSource.receiver c (.reset row i)).predCell ∧
      (∀ q first, r = .fork q first →
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zm) ∈
          (AuthSource.receiver c (.reset row i)).Blk ∨
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zp) ∈
          (AuthSource.receiver c (.reset row i)).Blk) := by
  suffices H : ∀ k (hk : k < (c.resetMoves hcode hseed row).length),
      ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧
        ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).2 = rtile c.turn r ∧
        nbr ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).1 (turn c.turn (rIn r)) =
          (AuthSource.receiver c (.reset row ⟨k, hk⟩)).predCell ∧
        (∀ q first, r = .fork q first →
          nbr ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).1 (turn c.turn zm) ∈
            (AuthSource.receiver c (.reset row ⟨k, hk⟩)).Blk ∨
          nbr ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).1 (turn c.turn zp) ∈
            (AuthSource.receiver c (.reset row ⟨k, hk⟩)).Blk) from H i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    let p := Tile.Construction.Probe.RowFrame.rowParity row.val
    let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
    have hfirst := get_zero_of_head hk (Tile.Construction.Intake.Parents.context_reset_head c row)
    refine ⟨Tile.Construction.Reset.TailHead.tailRole p 0, rfl, ?_, ?_, ?_, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.tailRole]
    · rw [hfirst]
      rfl
    · have hin : rIn (Tile.Construction.Reset.TailHead.tailRole p 0) = ym := rfl
      have hp : (Tile.Construction.Intake.Parents.resetFirst c row.val).1 =
          c.place (Position.translate v (pos 31 2 0)) := by
        change c.place (Position.translate v
          (Tile.Construction.Reset.TailHead.tailSourceMove p 0).1) = _
        apply congrArg c.place
        apply congrArg (Position.translate v)
        funext a
        fin_cases a <;> rfl
      have hpred : (AuthSource.receiver c (.reset row ⟨0, hk⟩)).predCell =
          c.place (Position.translate v (pos 31 1 0)) := by
        change Tile.Construction.Tower.PredCell.receiverPred c (.reset row ⟨0, hk⟩) = _
        simp only [Tile.Construction.Tower.PredCell.receiverPred, Nat.lt_irrefl, ↓reduceDIte]
        rw [Tile.Construction.Tower.PredCell.lastCell,
            Tile.Construction.Intake.Parents.context_probe_last]
        rfl
      rw [hfirst, hin, hp, hpred, placed_nbr]
      have hstep : nbr (pos 31 2 0) ym = pos 31 1 0 := by
        funext a
        fin_cases a <;> rfl
      rw [hstep]
    · intro q first h
      cases h
  | succ k ih =>
    intro hk
    have hk0 : k < (c.resetMoves hcode hseed row).length := by omega
    let prev : Fin (c.resetMoves hcode hseed row).length := ⟨k, hk0⟩
    let here : Fin (c.resetMoves hcode hseed row).length := ⟨k + 1, hk⟩
    obtain ⟨r, hrk, hrng, hrt, hrin, _⟩ := ih hk0
    obtain ⟨r', hrk', hrng', hrt', hfork'⟩ := reset_support c row here
    obtain ⟨d, hstep, hpos⟩ := reset_next_out c row prev hk
    have hpos' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (rtile c.turn r) (rtile c.turn r') (turn c.turn d) := by
      rw [← hrt, ← hrt']
      exact hpos
    obtain ⟨g, hgd, hg'⟩ := rtile_typed_contact c.turn r r' d hpos'
    have hfree := reset_next_not_Blk c row prev hk
    have hd : d ≠ rIn r := by
      intro hd
      apply hfree
      rw [← hstep, hd, hrin]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.receiver c (.reset row prev))
    have hd' : d.opposite = rIn r' :=
      (Tile.Construction.Probe.ResetFaces.typed_contact hgd hg').resolve_left hd
    have hpred : (AuthSource.receiver c (.reset row here)).predCell =
        ((c.resetMoves hcode hseed row).get prev).1 := by
      change Tile.Construction.Tower.PredCell.receiverPred c (.reset row here) = _
      rw [Tile.Construction.Tower.PredCell.receiverPred,
          dif_pos (show 0 < here.val from by dsimp [here]; omega)]
      apply congrArg (fun j => ((c.resetMoves hcode hseed row).get j).1)
      apply Fin.ext
      simp [here, prev]
    refine ⟨r', hrk', hrng', hrt', ?_, hfork'⟩
    rw [← hd', turn_opp, hpred, ← hstep]
    exact nbr_nbr_opposite _ (turn c.turn d)

open Tile.Construction.Reset.ForwardChain (placedSourceMove laneMove resetPass)
open Tile.Construction.Intake.Chain (place_step)

def headOrigin (c : ReceiverContext code) (row : Fin c.height) : Position 3 :=
  Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
      (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length : Int))))

def headAt (c : ReceiverContext code) (row : Fin c.height) (k : Fin 51) :
    PhysicalMove 3 String :=
  placedSourceMove c (headOrigin c row)
    (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
        row.val) k)

/-- Exact suffix of the original driver. -/
theorem reset_head_suffix (c : ReceiverContext code) (row : Fin c.height) :
    ∃ pre : List (PhysicalMove 3 String),
      c.resetMoves hcode hseed row = pre ++ (List.finRange 51).map (headAt c row) := by
  let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
  let p := Tile.Construction.Probe.RowFrame.rowParity row.val
  let m := (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length
  rw [Tile.Construction.Intake.Parents.context_reset_eq]
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append,
      List.map_map, List.append_assoc]
  change ∃ pre,
    (Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p m ++
      (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p m).map (laneMove c v) =
        pre ++ (List.finRange 51).map (headAt c row)
  rw [Tile.Construction.Reset.ForwardChain.head_map_eq]
  refine ⟨(Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v) ++
    resetPass (hcode := hcode) (hseed := hseed) c v p m, ?_⟩
  rfl

/-- The actual last parent and its actual predecessor are head50 and head49. -/
theorem reset_last_pair (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length) :
    0 < i.val ∧
      (c.resetMoves hcode hseed row).get i = headAt c row (50 : Fin 51) ∧
      (c.resetMoves hcode hseed row).get
        ⟨i.val - 1, by have := i.isLt; omega⟩ = headAt c row (49 : Fin 51) := by
  obtain ⟨pre, heq⟩ := reset_head_suffix (hcode := hcode) (hseed := hseed) c row
  have hlen : (c.resetMoves hcode hseed row).length = pre.length + 51 := by
    rw [heq, List.length_append, List.length_map, List.length_finRange]
  have hi : i.val = pre.length + 50 := by omega
  have hprev : i.val - 1 = pre.length + 49 := by omega
  have hget (k : Fin 51) :
      (c.resetMoves hcode hseed row)[pre.length + k.val]? = some (headAt c row k) := by
    rw [heq, List.getElem?_append_right (by omega)]
    rw [Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa only [List.length_map, List.length_finRange] using
                                        k.isLt)]
    simp only [List.getElem_map, List.getElem_finRange]
    rfl
  refine ⟨by omega, ?_, ?_⟩
  · have h := hget (50 : Fin 51)
    change (c.resetMoves hcode hseed row)[pre.length + 50]? = _ at h
    rw [← hi, List.getElem?_eq_getElem i.isLt] at h
    exact Option.some.inj h
  · have h := hget (49 : Fin 51)
    change (c.resetMoves hcode hseed row)[pre.length + 49]? = _ at h
    rw [← hprev, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h

theorem head49_position (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Reset.TailHead.headSourceMove p (49 : Fin 51)).1 = pos (-1) 18 (-1) := by
  funext a
  fin_cases a <;> rfl

theorem head50_position (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).1 = pos (-1) 18 0 := by
  funext a
  fin_cases a <;> rfl

/-- Evaluates the original final head role, not a stock catalogue. -/
theorem head50_faces_eq (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    typedFaces (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) =
      fun d => if d = zp then some (.launch (Tile.Construction.Reset.TailHead.parityBit p))
        else if d = zm then some (.edge (Tile.Construction.Reset.TailHead.parityBit p) .head 49)
        else none := by
  funext d
  rfl

theorem head50_face_cases (p : Tile.Construction.Prefix.Q6serGen.Parity) (d : Direction 3)
    (g : Port)
    (h : typedFaces (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) d = some g) :
    d = zm ∨ (d = zp ∧ g = .launch (Tile.Construction.Reset.TailHead.parityBit p)) := by
  rw [head50_faces_eq] at h
  dsimp only at h
  split_ifs at h with hz hm
  · exact Or.inr ⟨hz, (Option.some.inj h).symm⟩
  · exact Or.inl hm

theorem head_launch_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    spell (.launch (Tile.Construction.Reset.TailHead.parityBit p)) =
      labelSpell (.north (.lo (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p.flip) .head
          3)) := by
  cases p <;> rfl

theorem head_at_back_site (c : ReceiverContext code) (row : Fin c.height) :
    nbr (headAt c row (50 : Fin 51)).1 (turn c.turn zm) =
      (headAt c row (49 : Fin 51)).1 := by
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn zm).step
    (c.place (Position.translate (headOrigin c row)
      (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
          row.val) (50 : Fin 51)).1)) =
    c.place (Position.translate (headOrigin c row)
      (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
          row.val) (49 : Fin 51)).1)
  rw [← place_step, head50_position, head49_position]
  apply congrArg c.place
  funext a
  fin_cases a
  · change (0 : Int) + (headOrigin c row 0 + (-1)) = headOrigin c row 0 + (-1)
    omega
  · change (0 : Int) + (headOrigin c row 1 + 18) = headOrigin c row 1 + 18
    omega
  · change (-1 : Int) + (headOrigin c row 2 + 0) = headOrigin c row 2 + (-1)
    omega

theorem head_at_next_site (c : ReceiverContext code) (row : Fin c.height) :
    nbr (headAt c row (50 : Fin 51)).1 (turn c.turn zp) =
      (Tile.Construction.Intake.Parents.probeFirst c (row.val + 1)).1 := by
  rw [Tile.Construction.Intake.Parents.probe_first_succ]
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn zp).step
    (c.place (Position.translate (headOrigin c row)
      (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
          row.val) (50 : Fin 51)).1)) =
    c.place (Position.translate (headOrigin c row) (pos (-1) 18 1))
  rw [← place_step, head50_position]
  apply congrArg c.place
  funext a
  fin_cases a
  · change (0 : Int) + (headOrigin c row 0 + (-1)) = headOrigin c row 0 + (-1)
    omega
  · change (0 : Int) + (headOrigin c row 1 + 18) = headOrigin c row 1 + 18
    omega
  · change (1 : Int) + (headOrigin c row 2 + 0) = headOrigin c row 2 + 1
    omega

theorem reset_terminal_predCell (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length) :
    (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).predCell =
      (headAt c row (49 : Fin 51)).1 := by
  have pair := reset_last_pair c row i last
  change Tile.Construction.Tower.PredCell.receiverPred c (.reset row i) = _
  rw [Tile.Construction.Tower.PredCell.receiverPred, dif_pos pair.1]
  exact congrArg Prod.fst pair.2.2

/-- Terminal placed contact, including its occupied physical input. -/
theorem reset_terminal_source_contact (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length)
    (e : Direction 3) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      ((c.resetMoves hcode hseed row).get i).2 t e) :
    nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
      (resetAfter c row i).move =
        (nbr ((c.resetMoves hcode hseed row).get i).1 e, t) := by
  let p := Tile.Construction.Probe.RowFrame.rowParity row.val
  have pair := reset_last_pair c row i last
  rw [pair.2.1] at hpos ⊢
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    (rtile c.turn (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51))) t e at hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turn c.turn d :=
    ⟨(turn c.turn).symm e, by simp⟩
  obtain ⟨label, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  cases hg : typedFaces (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) d with
  | none =>
      rw [Tile.Construction.Probe.Receivers.rtile_none c.turn _ d hg] at parentFace
      cases parentFace
  | some g =>
      rw [Tile.Construction.Probe.Receivers.rtile_face c.turn _ d g hg] at parentFace
      cases parentFace
      rcases head50_face_cases p d g hg with hin | ⟨hout, hg'⟩
      · left
        rw [hin, head_at_back_site, ← reset_terminal_predCell c row i last]
        exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
      · subst d
        subst g
        have parentLaunch := Tile.Construction.Probe.Receivers.rtile_face c.turn
          (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) zp
          (.launch (Tile.Construction.Reset.TailHead.parityBit p)) hg
        rw [head_launch_spell] at parentLaunch childFace
        have childLaunch := childFace
        rw [← turn_opp] at childLaunch
        have hk : Tile.Construction.FrameZero.Probe.keepReset
            (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) = true := rfl
        have exactTile := star_head_launch_receiver c.turn
            (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p.flip)
          (rtile c.turn (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)))
          (Tile.Construction.Probe.Receivers.rtile_mem_U5 c.turn hk)
          (turn c.turn zp) parentLaunch t ht childLaunch
        change t = Tile.Construction.Prefix.ProbeTailDrivers.luS c.side p.flip .head at exactTile
        right
        rw [resetAfter_move_probe c row i last, probe_first_get]
        change Tile.Construction.Intake.Parents.probeFirst c (row.val + 1) =
          (nbr (headAt c row (50 : Fin 51)).1 (turn c.turn zp), t)
        apply Prod.ext
        · exact (head_at_next_site c row).symm
        · rw [Tile.Construction.Intake.Parents.probe_first_succ]
          exact exactTile.symm

/-- Every positive contact at an original internal reset occurrence is
blocked or is exactly the original next placed full node. -/
theorem reset_interior_source_contact
    (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length)
    (e : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      ((c.resetMoves hcode hseed row).get i).2 x e) :
    nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
      (resetAfter c row i).move =
        (nbr ((c.resetMoves hcode hseed row).get i).1 e, x) := by
  obtain ⟨r, hk, hng, htile, hin, hfork⟩ := reset_source_trace c row i
  obtain ⟨r', hk', hng', htile', _⟩ := reset_support c row ⟨i.val + 1, hn⟩
  obtain ⟨dN, hstep, hbond⟩ := reset_next_out c row i hn
  have hbond' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (rtile c.turn r) (rtile c.turn r') (turn c.turn dN) := by
    rw [← htile, ← htile']
    exact hbond
  obtain ⟨gN, hcurN, hchildN⟩ :=
    rtile_typed_contact c.turn r r' dN hbond'
  have hfreeN := reset_next_not_Blk c row i hn
  have hinMem :
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn (rIn r)) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
    rw [hin]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
  have hfreeDirN :
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn dN) ∉
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
    rw [hstep]
    exact hfreeN
  have hnotInN : dN ≠ rIn r := by
    intro he
    apply hfreeDirN
    simpa only [he] using hinMem
  have hNin : dN.opposite = rIn r' :=
    (Tile.Construction.Probe.ResetFaces.typed_contact hcurN hchildN).resolve_left hnotInN
  have hdecode : Tile.Construction.Probe.TailRouteReset.DR dN.opposite gN =
      some (typedFaces r') := by
    rw [hNin]
    exact role_input_DR r' gN (by simpa only [hNin] using hchildN)
  obtain ⟨d, rfl⟩ : ∃ d, e = turn c.turn d :=
    ⟨(turn c.turn).symm e, by simp⟩
  by_cases hblocked :
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn d) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk
  · exact Or.inl hblocked
  · rw [htile] at hpos
    obtain ⟨s, hparent, hchild⟩ :=
      Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
    cases hd : typedFaces r d with
    | none =>
        rw [Tile.Construction.Probe.Receivers.rtile_none c.turn r d hd] at hparent
        cases hparent
    | some g =>
        have hdd : d = dN := reset_unblocked_dir_unique c.turn
          ((c.resetMoves hcode hseed row).get i).1
          (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk
          r hinMem hfork hd hcurN hblocked hfreeDirN
        subst d
        have hprod := Tile.Construction.Probe.Receivers.rtile_face c.turn r dN gN hcurN
        have hs : s = Tile.Construction.Frames.Frozen.label c.turn (spell gN) :=
          Option.some.inj (hparent.symm.trans hprod)
        subst s
        have hface : x (turn c.turn dN.opposite) =
            some (Tile.Construction.Frames.Frozen.label c.turn (spell gN)) := by
          simpa only [← turn_opp] using hchild
        have exactTile := star_reset_decoded_receiver c.turn gN
          (rtile c.turn r) (Tile.Construction.Probe.Receivers.rtile_mem_U5 c.turn hk)
          (turn c.turn dN) hprod dN.opposite r' hdecode x hx hface
        right
        rw [resetAfter_move_next c row i hn]
        exact Prod.ext hstep.symm (htile'.trans exactTile.symm)

/-- Closed source contact for this parent-role slice. Both branches use
the original bounded selector; no trace or contact premise remains. -/
theorem reset_source_contact
    (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (e : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      ((c.resetMoves hcode hseed row).get i).2 x e) :
    nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
      (resetAfter c row i).move =
        (nbr ((c.resetMoves hcode hseed row).get i).1 e, x) := by
  by_cases hn : i.val + 1 < (c.resetMoves hcode hseed row).length
  · exact reset_interior_source_contact c row i hn e x hx hpos
  · have last : i.val + 1 = (c.resetMoves hcode hseed row).length := by
      have := i.isLt
      omega
    exact reset_terminal_source_contact c row i last e x hx hpos

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Explicitly conditional helper; not the claimed original consumer. -/
theorem raw_reset_next_node_of_contact
    (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver c (.reset row i))
    (contact : ∀ (e : Direction 3) (x : PhysicalTile 3 String),
      x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        ((c.resetMoves hcode hseed row).get i).2 x e →
      nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
          (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
        (resetAfter c row i).move =
          (nbr ((c.resetMoves hcode hseed row).get i).1 e, x)) :
    (resetAfter c row i).move =
      ((history.placement child).position, (history.placement child).tile) := by
  obtain ⟨hq, hstock, hbond, hfree⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T child atRank parent earlier parentRef
  rw [source] at hq hbond hfree
  change (history.placement child).position =
    nbr ((c.resetMoves hcode hseed row).get i).1
      (raw.parent child).direction.opposite at hq
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    ((c.resetMoves hcode hseed row).get i).2
    (history.placement child).tile (raw.parent child).direction.opposite at hbond
  rcases contact _ _ hstock hbond with hblocked | node
  · rw [← hq] at hblocked
    exact False.elim (hfree hblocked)
  · rw [← hq] at node
    exact node

/-- Intended original consumer: the public signature has no contact/trace,
material, orientation, box, forward-face, or registration premise. -/
theorem raw_reset_next_node
    (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver c (.reset row i)) :
    (resetAfter c row i).move =
      ((history.placement child).position, (history.placement child).tile) :=
  raw_reset_next_node_of_contact raw T child atRank parent earlier parentRef c row i
    source (reset_source_contact c row i)

/-- The original current-birth SourceRegistration conclusion. -/
theorem raw_reset_admitted
    (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver c (.reset row i)) :
    Tile.Construction.Select.SeamLifts.Admitted raw child (prevOf T child atRank) :=
  Tile.Construction.Select.InteriorLift.receiver_lift T child atRank parent earlier parentRef
    c (.reset row i) (resetAfter c row i) source (resetAfter_edge c row i)
    (raw_reset_next_node raw T child atRank parent earlier parentRef c row i source)

end
end Tile.Construction.Reset.Registration

#check Tile.Construction.Reset.Registration.reset_source_contact
#check Tile.Construction.Reset.Registration.raw_reset_next_node
#check Tile.Construction.Reset.Registration.raw_reset_admitted
#print axioms Tile.Construction.Reset.Registration.star_reset_decoded_receiver
#print axioms Tile.Construction.Reset.Registration.star_head_launch_receiver
#print axioms Tile.Construction.Reset.Registration.reset_support
#print axioms Tile.Construction.Reset.Registration.reset_next_not_Blk
#print axioms Tile.Construction.Reset.Registration.reset_source_trace
#print axioms Tile.Construction.Reset.Registration.reset_terminal_source_contact
#print axioms Tile.Construction.Reset.Registration.reset_source_contact
#print axioms Tile.Construction.Reset.Registration.raw_reset_next_node
#print axioms Tile.Construction.Reset.Registration.raw_reset_admitted
