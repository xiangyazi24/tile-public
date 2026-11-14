/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarProbeTerminal
import Tile.Section4.Round3.R5StarIntakeParents
import Tile.Section4.Round3.R5StarProbeEntryCover
import Tile.Section4.Round3.R5StarReceiverEntryParents
import Tile.Section4.Round3.R5StarInteriorLift
import Tile.Section4.Round3.R5StarChainRegistration
import Tile.Section4.Round3.P5TProbeUnion
import Tile.Section4.Round3.P5TProbeUnionGrammar
import Tile.Section4.Round3.P5TSpellReflectReset

/-! Original PROBE-parent registration, preserving the complete emitted
source ordinal, actual occupied guards, whole-tile inverses and the
three original receiver successor edges. Candidate derived in the source analysis
from published e007d9b96; adapted in place to the current source. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep R5StarSeamLifts
open R5StarInteriorLift R5StarPredCell
open Q6StructuralProbeState (State step)
open Q6StructuralProbeReader (Label Parity rawTile readerPos readerPiece labelSpell)
open Q6StructuralProbeStation (stationPiece forkTile)
open R5StarProbeStationChain (TMove FLink)
open R5StarProbeStationFaces (inF)
open R5StarProbeReceivers (stile)
open P5TOwnFibre (turn)
open P5TRouteProbeDecoder (D)
open R5StarIntakeParents (probeLast resetFirst context_row_done context_probe_eq
  context_probe_head context_probe_last context_reset_head apex_zero_eq)

noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

def pitch (k : Nat) : Position 3 := pos (-32 * (k : Int)) 0 0

def typedPass (p : Bool) : State → List Bool → List TMove
  | _, [] => []
  | s, b :: w =>
      (stationPiece p s b).map (translateMove (pitch w.length)) ++
        typedPass p (step s b).2 w

theorem pitch_eq_origin (side : Fin 4) (p : Q6serGen.Parity) (k : Nat) :
    pitch k = (P5TDrivers.probeDriverS side p).origin k := by
  funext a
  rw [PassDriver.Driver.origin_apply]
  fin_cases a <;> dsimp [pitch, P5TDrivers.probeDriverS, pos] <;> ring

theorem flink_translate (v : Position 3) {a b : TMove} (h : FLink a b) :
    FLink (translateMove v a) (translateMove v b) := by
  obtain ⟨e, he, l, ha, hb, hnt⟩ := h
  refine ⟨e, ?_, l, ha, hb, hnt⟩
  change nbr (Position.translate v a.1) e = Position.translate v b.1
  rw [P5TRoutePt.nbr_translate, he]

theorem chain_translate (v : Position 3) (xs : List TMove)
    (h : List.IsChain FLink xs) :
    List.IsChain FLink (xs.map (translateMove v)) :=
  (List.isChain_map _).mpr (h.imp fun _ _ h => flink_translate v h)

theorem typedPass_head (p : Bool) (s : State) (b : Bool) (w : List Bool) :
    (typedPass p s (b :: w)).head? = some
      (translateMove (pitch w.length) (readerPos b .lu, rawTile p s b .lu)) := by
  rw [typedPass, List.head?_append, List.head?_map,
    R5StarProbeForwardChain.station_head]
  rfl

theorem typedPass_chain (p : Bool) (s : State) (w : List Bool) :
    List.IsChain FLink (typedPass p s w) := by
  induction w generalizing s with
  | nil => exact List.isChain_nil
  | cons b w ih =>
    cases w with
    | nil =>
      change List.IsChain FLink
        ((stationPiece p s b).map (translateMove (pitch 0)) ++ [])
      rw [List.append_nil]
      exact chain_translate _ _ (R5StarProbeForwardChain.station_chain p s b)
    | cons b' w =>
      change List.IsChain FLink
        ((stationPiece p s b).map (translateMove (pitch (w.length + 1))) ++
          typedPass p (step s b).2 (b' :: w))
      have hlast : ((stationPiece p s b).map
          (translateMove (pitch (w.length + 1)))).getLast? =
          some (translateMove (pitch (w.length + 1))
            (pos 31 1 0, forkTile p s b)) := by
        rw [List.getLast?_map, R5StarProbeForwardChain.station_last]
        rfl
      have hseam := flink_translate (pitch (w.length + 1))
        (R5StarProbeForwardChain.station_next_reader p s b b')
      have he : translateMove (pitch w.length)
          (readerPos b' .lu, rawTile p (step s b).2 b' .lu) =
          translateMove (pitch (w.length + 1))
            (pos 31 1 1, rawTile p (step s b).2 b' .lu) := by
        apply Prod.ext
        · change Position.translate (pitch w.length) (pos (-1) 1 1) =
            Position.translate (pitch (w.length + 1)) (pos 31 1 1)
          funext a
          fin_cases a <;> simp [pitch, pos, Position.translate_apply] <;> omega
        · rfl
      rw [← he] at hseam
      exact R5StarProbeStationChain.chain_join _ _
        (chain_translate _ _ (R5StarProbeForwardChain.station_chain p s b))
        (ih (step s b).2) hlast (typedPass_head p (step s b).2 b' w) hseam

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem typedPass_map (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (s : State) (w : List Bool) :
    ((P5TDrivers.probeDriverS c.side p).passSchedule
      (simulator code hcode hseed) s w).map
        (R5StarProbeForwardChain.placedPlacement c v) =
    (typedPass (P5TDrivers.bitOf p) s w).map
      (R5StarProbeForwardChain.placedMove c v) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [R5StarProbeForwardChain.probe_pass_cons, List.map_append,
      R5StarProbeForwardChain.probe_station_eq, ih,
      typedPass, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    apply Prod.ext
    · change c.place (Position.translate
          (Position.translate v
            ((P5TDrivers.probeDriverS c.side p).origin w.length)) a.1) =
        c.place (Position.translate v (Position.translate (pitch w.length) a.1))
      rw [← pitch_eq_origin c.side p w.length]
      congr 1
      funext d
      simp only [Position.translate_apply]
      omega
    · rfl

def typedRow (c : ReceiverContext code) (row : Fin (c.height + 1)) : List TMove :=
  (typedPass (P5TDrivers.bitOf (ProbeRowFrame.rowParity row.val))
    .head (c.probeWord row.val)).map
      (translateMove (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val))

def install (c : ReceiverContext code) (a : TMove) : R5StarOutgoingSource.StringMove :=
  (c.place a.1, stile c.turn a.2)

theorem probeMoves_eq (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    c.probeMoves hcode hseed row = (typedRow c row).map (install c) := by
  rw [context_probe_eq, typedPass_map]
  unfold typedRow
  rw [List.map_map]
  rfl

theorem typedRow_chain (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    List.IsChain FLink (typedRow c row) :=
  chain_translate _ _ (typedPass_chain _ _ _)

theorem typedPass_mem_station (side : Fin 4) (p : Q6serGen.Parity)
    (s : State) (w : List Bool) (a : TMove)
    (ha : a ∈ typedPass (P5TDrivers.bitOf p) s w) :
    ∃ t ∈ (P5TDrivers.probeDriverS side p).stations s w,
      ∃ m ∈ stationPiece (P5TDrivers.bitOf p) t.1 t.2.1,
        a = translateMove (pitch t.2.2.length) m := by
  induction w generalizing s with
  | nil => simp [typedPass] at ha
  | cons b w ih =>
    rw [typedPass, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨m, hm, he⟩ := List.mem_map.mp ha
      exact ⟨(s,b,w), List.mem_cons_self, m, hm, he.symm⟩
    · obtain ⟨t, ht, m, hm, he⟩ := ih (step s b).2 ha
      exact ⟨t, List.mem_cons_of_mem _ ht, m, hm, he⟩

/-- Exact source ordinal: prefix length plus a bounded station-local index. -/
theorem typedPass_split (side : Fin 4) (p : Q6serGen.Parity)
    (s : State) (w : List Bool) (i : Nat)
    (hi : i < (typedPass (P5TDrivers.bitOf p) s w).length) :
    ∃ t ∈ (P5TDrivers.probeDriverS side p).stations s w,
      ∃ (pre post : List TMove)
        (k : Fin (stationPiece (P5TDrivers.bitOf p) t.1 t.2.1).length),
        typedPass (P5TDrivers.bitOf p) s w =
          pre ++ (stationPiece (P5TDrivers.bitOf p) t.1 t.2.1).map
            (translateMove (pitch t.2.2.length)) ++ post ∧
        i = pre.length + k.val := by
  induction w generalizing s i with
  | nil => simp [typedPass] at hi
  | cons b w ih =>
    let block := (stationPiece (P5TDrivers.bitOf p) s b).map
      (translateMove (pitch w.length))
    have hlen : block.length = (stationPiece (P5TDrivers.bitOf p) s b).length :=
      List.length_map _
    have hi' : i < block.length +
        (typedPass (P5TDrivers.bitOf p) (step s b).2 w).length := by
      simpa only [typedPass, List.length_append] using hi
    by_cases hfront : i < block.length
    · refine ⟨(s,b,w), List.mem_cons_self, [],
        typedPass (P5TDrivers.bitOf p) (step s b).2 w,
        ⟨i, by change i < (stationPiece (P5TDrivers.bitOf p) s b).length; rw [←hlen]; exact hfront⟩, ?_, ?_⟩
      · rfl
      · simp
    · have htail : i - block.length <
          (typedPass (P5TDrivers.bitOf p) (step s b).2 w).length := by omega
      obtain ⟨t, ht, pre, post, k, hsplit, hk⟩ :=
        ih (step s b).2 (i - block.length) htail
      refine ⟨t, List.mem_cons_of_mem _ ht, block ++ pre, post, k, ?_, ?_⟩
      · change block ++ typedPass (P5TDrivers.bitOf p) (step s b).2 w = _
        rw [hsplit]
        simp only [List.append_assoc]
      · simp only [List.length_append]
        omega

theorem probe_length (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).length = (typedRow c row).length := by
  rw [probeMoves_eq, List.length_map]

def localAt (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) : TMove :=
  (typedRow c row).get ⟨i.val, by rw [← probe_length (hcode := hcode) (hseed := hseed) c row]; exact i.isLt⟩

theorem get_localAt (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    (c.probeMoves hcode hseed row).get i = install c (localAt c row i) := by
  have h := congrArg (fun l : List R5StarOutgoingSource.StringMove => l[i.val]?)
    (probeMoves_eq (hcode := hcode) (hseed := hseed) c row)
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_map,
    List.getElem?_eq_getElem (show i.val < (typedRow c row).length by
      rw [←probe_length (hcode := hcode) (hseed := hseed) c row]; exact i.isLt)] at h
  exact Option.some.inj h

theorem localAt_station (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ∃ t ∈ (P5TDrivers.probeDriverS c.side
        (ProbeRowFrame.rowParity row.val)).stations .head (c.probeWord row.val),
      ∃ m ∈ stationPiece (P5TDrivers.bitOf (ProbeRowFrame.rowParity row.val))
          t.1 t.2.1,
        localAt c row i =
          translateMove (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
            (translateMove (pitch t.2.2.length) m) := by
  have hm : localAt c row i ∈ typedRow c row := List.get_mem _ _
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  obtain ⟨t, ht, m, hm, hm'⟩ :=
    typedPass_mem_station c.side (ProbeRowFrame.rowParity row.val)
      .head (c.probeWord row.val) a ha
  exact ⟨t, ht, m, hm, he.symm.trans (congrArg
    (translateMove (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)) hm')⟩

theorem localAt_mem_TS (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    (localAt c row i).2 ∈ R5StarProbeStationFaces.TS := by
  obtain ⟨t, ht, m, hm, he⟩ := localAt_station c row i
  rw [he]
  exact P5TRouteProbeChain.mem_TS _ _ _ m hm

theorem localAt_injective (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    Function.Injective (fun i : Fin (c.probeMoves hcode hseed row).length =>
      (localAt c row i).1) := by
  intro i j hij
  have he : (ReceiverRole.probe row i : ReceiverRole hcode hseed c).move.1 =
      (ReceiverRole.probe row j : ReceiverRole hcode hseed c).move.1 := by
    change ((c.probeMoves hcode hseed row).get i).1 =
      ((c.probeMoves hcode hseed row).get j).1
    rw [get_localAt, get_localAt]
    exact congrArg c.place hij
  have hr := R5StarIntakeSites.role_eq_of_site c
    (R5StarCaseHeadNoClaim.mem_intakeRoles c (.probe row i) trivial)
    (R5StarCaseHeadNoClaim.mem_intakeRoles c (.probe row j) trivial) he
  exact Fin.ext (congrArg
    (fun r : ReceiverRole hcode hseed c => (SourceTransport.receiverIndex r).2.2) hr)

theorem localAt_link (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i j : Fin (c.probeMoves hcode hseed row).length)
    (hj : j.val = i.val + 1) :
    FLink (localAt c row i) (localAt c row j) := by
  have hi : i.val + 1 < (typedRow c row).length := by
    rw [← probe_length c row, ← hj]
    exact j.isLt
  have hh := List.isChain_iff_getElem.mp (typedRow_chain c row) i.val hi
  simpa only [localAt, List.get_eq_getElem, hj] using hh

theorem lu_inF (p : Bool) (s : State) (b : Bool) :
    inF (rawTile p s b .lu) = zm := by
  have hm : (readerPos b .lu, rawTile p s b .lu) ∈ stationPiece p s b := by
    rw [P5TRouteProbeChain.station_eq]
    exact List.mem_append_left _ (by simp [readerPiece])
  have hs := P5TRouteProbeChain.mem_TS p s b _ hm
  exact (R5StarProbeStationFaces.decoded_eq hs
    (show rawTile p s b .lu zm = some (.north (.lo p s 3)) from rfl)
    (show D zm (.north (.lo p s 3)) = some (rawTile p s b .lu) from rfl)).symm

theorem localAt_first_input (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) (hi : i.val = 0) :
    nbr (localAt c row i).1 (inF (localAt c row i).2) =
      R5StarReceiverEntryParentGeometry.probeParentLocal c row.val := by
  have hh : (typedRow c row).head? =
      some (translateMove (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
        (translateMove (pitch (ProbeRowFrame.probeTail c.fields.ds row.val).length)
          (pos (-1) 1 1,
            rawTile (P5TDrivers.bitOf (ProbeRowFrame.rowParity row.val))
              .head true .lu))) := by
    simp only [typedRow, ReceiverContext.probeWord, List.head?_map, typedPass_head, Option.map_some]
    rfl
  have hl : 0 < (typedRow c row).length := by
    rw [← probe_length (hcode := hcode) (hseed := hseed) c row]
    have := i.isLt
    omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl] at hh
  have hz : localAt c row i =
      translateMove (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
        (translateMove (pitch (ProbeRowFrame.probeTail c.fields.ds row.val).length)
          (pos (-1) 1 1, rawTile (P5TDrivers.bitOf (ProbeRowFrame.rowParity row.val))
            .head true .lu)) := by
    simpa only [localAt, List.get_eq_getElem, hi] using Option.some.inj hh
  rw [hz]
  change nbr (Position.translate _ (Position.translate _ (pos (-1) 1 1)))
    (inF (rawTile _ .head true .lu)) = _
  rw [lu_inF, P5TRoutePt.nbr_translate, P5TRoutePt.nbr_translate]
  rw [show nbr (pos (-1) 1 1) zm = pos (-1) 1 0 by
    funext d; fin_cases d <;> rfl]
  rw [PassDriver.translate_comm]
  have hp := R5StarReceiverEntryParentGeometry.probe_parent_origin c row.val
  change Position.translate
    (((P5TDrivers.probeDriverS c.side (ProbeRowFrame.rowParity row.val)).offset
      (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)).origin
        (ProbeRowFrame.probeTail c.fields.ds row.val).length)
    (Position.translate (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (pos (-1) 1 0)) = _ at hp
  rw [PassDriver.Driver.offset_origin,
    ← pitch_eq_origin c.side (ProbeRowFrame.rowParity row.val)
      (ProbeRowFrame.probeTail c.fields.ds row.val).length] at hp
  exact hp


/- The original occupied cut, with its existing source producers. -/

theorem probe_cut_mem_Blk (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) (q : Position 3)
    (hq : q ∈ (P5TDrivers.rowDriverS c.side c.C c.M c.fields.ds row.val).cutOccupied
      .head true (ProbeRowFrame.probeTail c.fields.ds row.val)) :
    c.place q ∈ (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change c.place q ∈ (R5StarAdm0.SourceMaterial.needs hcode hseed
    (.receiver c (.probe row))).map R5StarAdm0.SourceMaterial.Need.position
  unfold R5StarAdm0.SourceMaterial.needs R5StarAdm0.SourceMaterial.receiverNeeds
  exact List.mem_map.mpr ⟨⟨.cut,c.place q⟩,
    List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, rfl⟩

theorem probe_row_cut_disjoint (c : ReceiverContext code)
    (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (q : Position 3)
    (hq : q ∈ (P5TDrivers.rowDriverS c.side c.C c.M
      c.fields.ds row.val).cutOccupied .head true
        (ProbeRowFrame.probeTail c.fields.ds row.val)) :
    ((c.probeMoves hcode hseed row).get i).1 ≠ c.place q := by
  intro collision
  have current_mem :
      (ReceiverRole.probe row i : ReceiverRole hcode hseed c) ∈
        R5StarCaseHeadNoClaim.intakeRoles hcode hseed c :=
    R5StarCaseHeadNoClaim.mem_intakeRoles c (.probe row i) trivial
  have impossible (before : ReceiverRole hcode hseed c)
      (hintake : R5StarCaseHeadNoClaim.IsIntake before)
      (hphase : R5StarEntryAncestry.rPhase before <
        R5StarEntryAncestry.rPhase
          (ReceiverRole.probe row i : ReceiverRole hcode hseed c))
      (hsite : before.move.1 = c.place q) : False := by
    have eqrole : before = (.probe row i : ReceiverRole hcode hseed c) :=
      R5StarIntakeSites.role_eq_of_site c
        (R5StarCaseHeadNoClaim.mem_intakeRoles c before hintake) current_mem
        (hsite.trans collision.symm)
    have eqphase := congrArg
      (fun r : ReceiverRole hcode hseed c => R5StarEntryAncestry.rPhase r) eqrole
    exact (Nat.ne_of_lt hphase) eqphase
  rcases Nat.eq_zero_or_pos row.val with hzero | hpos
  · rcases R5StarProbeEntryCover.probe_zero_point
        (hcode := hcode) (hseed := hseed) c row hzero q hq with
      ⟨column, j, hj⟩ | ⟨j, hj⟩
    · exact impossible (.q6 column j) trivial
        (by simp only [R5StarEntryAncestry.rPhase]; omega) hj
    · exact impossible (.chain j) trivial
        (by simp only [R5StarEntryAncestry.rPhase]; omega) hj
  · obtain ⟨k, hk⟩ : ∃ k, row.val = k + 1 := ⟨row.val - 1, by omega⟩
    rcases R5StarProbeEntryCover.probe_succ_point
        (hcode := hcode) (hseed := hseed) c row k hk q hq with
      ⟨j, hj⟩ | ⟨j, hj⟩
    · exact impossible (.probe ⟨k, by have := row.isLt; omega⟩ j) trivial
        (by simp only [R5StarEntryAncestry.rPhase]; omega) hj
    · exact impossible (.reset ⟨k, by have := row.isLt; omega⟩ j) trivial
        (by simp only [R5StarEntryAncestry.rPhase]; omega) hj

theorem probe_parent_mem_cut (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    R5StarReceiverEntryParentGeometry.probeParentLocal c row.val ∈
      (P5TDrivers.rowDriverS c.side c.C c.M c.fields.ds row.val).cutOccupied
        .head true (ProbeRowFrame.probeTail c.fields.ds row.val) := by
  rw [← R5StarReceiverEntryParentGeometry.probe_parent_origin c row.val]
  unfold PassDriver.Driver.cutOccupied
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨Position.translate
    (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val) (pos (-1) 1 0), ?_, rfl⟩
  change Position.translate _ (pos (-1) 1 0) ∈
    ({pos (-1) 1 0} : Finset (Position 3)).image (Position.translate _)
  exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)

theorem localAt_avoids_start (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    (localAt c row i).1 ≠
      R5StarReceiverEntryParentGeometry.probeParentLocal c row.val := by
  intro he
  apply probe_row_cut_disjoint c row i _
    (probe_parent_mem_cut c row)
  rw [get_localAt]
  exact congrArg c.place he

theorem offset_stations_string (D : PassDriver.Driver 3 String) (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    simpa only [PassDriver.Driver.stations_cons, PassDriver.Driver.offset] using
      congrArg (fun tail => (s,b,w) :: tail) (ih (D.step s b))

theorem carried_mem_cutOccupied (D : PassDriver.Driver 3 String)
    (s : D.State) (b : Bool) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s (b :: w)) (q : Position 3)
    (hq : q ∈ D.carried t.1 t.2.1 t.2.2.isEmpty) :
    Position.translate (D.origin t.2.2.length) q ∈ D.cutOccupied s b w :=
  Finset.mem_union_left _ (PassDriverDeclared.mem_listUnion.mpr
    ⟨t, ht, Finset.mem_image_of_mem _ hq⟩)

theorem row_guard_mem (c : ReceiverContext code) (row : Fin (c.height + 1))
    (t : State × Bool × List Bool)
    (ht : t ∈ (P5TDrivers.probeDriverS c.side
      (ProbeRowFrame.rowParity row.val)).stations .head (c.probeWord row.val))
    (q : Position 3)
    (hq : q ∈ ({G2TypedDriver.readGuard t.2.1,
      G2TypedDriver.exitGuard t.2.2.isEmpty} : Finset (Position 3))) :
    Position.translate (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate (pitch t.2.2.length) q) ∈
        (P5TDrivers.rowDriverS c.side c.C c.M c.fields.ds row.val).cutOccupied
          .head true (ProbeRowFrame.probeTail c.fields.ds row.val) := by
  let D := P5TDrivers.probeDriverS c.side (ProbeRowFrame.rowParity row.val)
  let v := ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val
  have ht' : t ∈ (D.offset v).stations .head
      (true :: ProbeRowFrame.probeTail c.fields.ds row.val) := by
    have hs := offset_stations_string
      (P5TDrivers.probeDriverS c.side (ProbeRowFrame.rowParity row.val)) v State.head
      (true :: ProbeRowFrame.probeTail c.fields.ds row.val)
    exact hs.symm ▸ ht
  have hcar : Position.translate v q ∈
      (D.offset v).carried t.1 t.2.1 t.2.2.isEmpty := by
    change Position.translate v q ∈
      (D.carried t.1 t.2.1 t.2.2.isEmpty).image (Position.translate v)
    exact Finset.mem_image_of_mem _ hq
  have hg := carried_mem_cutOccupied (D.offset v) .head true
    (ProbeRowFrame.probeTail c.fields.ds row.val) t ht' (Position.translate v q) hcar
  rw [PassDriver.Driver.offset_origin] at hg
  change Position.translate (D.origin t.2.2.length) (Position.translate v q) ∈ _ at hg
  rw [← pitch_eq_origin c.side (ProbeRowFrame.rowParity row.val) t.2.2.length,
    PassDriver.translate_comm] at hg
  exact hg


/- Finite-chain orientation: the only hypotheses here are discharged below. -/

theorem chain_input
    {n : Nat} (m : Fin n → TMove) (start : Position 3)
    (hmem : ∀ i, (m i).2 ∈ R5StarProbeStationFaces.TS)
    (hinj : Function.Injective (fun i : Fin n => (m i).1))
    (hlink : ∀ i j : Fin n, j.val = i.val + 1 → FLink (m i) (m j))
    (hfirst : ∀ i : Fin n, i.val = 0 →
      nbr (m i).1 (inF (m i).2) = start)
    (havoid : ∀ i : Fin n, (m i).1 ≠ start)
    (i j : Fin n) (hnext : j.val = i.val + 1) :
    nbr (m j).1 (inF (m j).2) = (m i).1 := by
  have aux : ∀ k : Nat, ∀ i j : Fin n,
      i.val = k → j.val = i.val + 1 →
      nbr (m j).1 (inF (m j).2) = (m i).1 := by
    intro k
    induction k with
    | zero =>
        intro i j hi hj
        rcases hlink i j hj with ⟨e, hpos, l, hleft, hright, hnt⟩
        have he : e ≠ inF (m i).2 := by
          intro he
          apply havoid j
          calc
            (m j).1 = nbr (m i).1 e := hpos.symm
            _ = nbr (m i).1 (inF (m i).2) := by rw [he]
            _ = start := hfirst i hi
        have hc : e.opposite = inF (m j).2 :=
          (R5StarProbeStationFaces.typed_contact
            (hmem i) (hmem j) hleft hright).resolve_left he
        calc
          nbr (m j).1 (inF (m j).2) =
              nbr (nbr (m i).1 e) e.opposite := by rw [hpos, hc]
          _ = (m i).1 := nbr_nbr_opposite _ _
    | succ k ih =>
        intro i j hi hj
        let p : Fin n := ⟨k, by have hit := i.isLt; omega⟩
        have hp : nbr (m i).1 (inF (m i).2) = (m p).1 :=
          ih p i rfl (by dsimp [p]; omega)
        rcases hlink i j hj with ⟨e, hpos, l, hleft, hright, hnt⟩
        have he : e ≠ inF (m i).2 := by
          intro he
          have hcollision : (m j).1 = (m p).1 := by
            calc
              (m j).1 = nbr (m i).1 e := hpos.symm
              _ = nbr (m i).1 (inF (m i).2) := by rw [he]
              _ = (m p).1 := hp
          have hv : j.val = k := congrArg Fin.val (hinj hcollision)
          omega
        have hc : e.opposite = inF (m j).2 :=
          (R5StarProbeStationFaces.typed_contact
            (hmem i) (hmem j) hleft hright).resolve_left he
        calc
          nbr (m j).1 (inF (m j).2) =
              nbr (nbr (m i).1 e) e.opposite := by rw [hpos, hc]
          _ = (m i).1 := nbr_nbr_opposite _ _
  exact aux i.val i j rfl hnext

theorem chain_forward
    {n : Nat} (m : Fin n → TMove) (start : Position 3)
    (hmem : ∀ i, (m i).2 ∈ R5StarProbeStationFaces.TS)
    (hinj : Function.Injective (fun i : Fin n => (m i).1))
    (hlink : ∀ i j : Fin n, j.val = i.val + 1 → FLink (m i) (m j))
    (hfirst : ∀ i : Fin n, i.val = 0 →
      nbr (m i).1 (inF (m i).2) = start)
    (havoid : ∀ i : Fin n, (m i).1 ≠ start)
    (i j : Fin n) (hnext : j.val = i.val + 1)
    (e : Direction 3) (l : Label)
    (hpos : nbr (m i).1 e = (m j).1)
    (hleft : (m i).2 e = some l)
    (hright : (m j).2 e.opposite = some l) :
    e ≠ inF (m i).2 ∧ e.opposite = inF (m j).2 ∧
      D e.opposite l = some (m j).2 := by
  have he : e ≠ inF (m i).2 := by
    intro he
    by_cases hz : i.val = 0
    · apply havoid j
      calc
        (m j).1 = nbr (m i).1 e := hpos.symm
        _ = nbr (m i).1 (inF (m i).2) := by rw [he]
        _ = start := hfirst i hz
    · have hi : 0 < i.val := by omega
      let p : Fin n := ⟨i.val - 1, by have hit := i.isLt; omega⟩
      have hp : nbr (m i).1 (inF (m i).2) = (m p).1 :=
        chain_input m start hmem hinj hlink hfirst havoid p i
          (by dsimp [p]; omega)
      have hcollision : (m j).1 = (m p).1 := by
        calc
          (m j).1 = nbr (m i).1 e := hpos.symm
          _ = nbr (m i).1 (inF (m i).2) := by rw [he]
          _ = (m p).1 := hp
      have hv : j.val = i.val - 1 := congrArg Fin.val (hinj hcollision)
      omega
  have hc : e.opposite = inF (m j).2 :=
    (R5StarProbeStationFaces.typed_contact
      (hmem i) (hmem j) hleft hright).resolve_left he
  have hd : D e.opposite l = some (m j).2 := by
    rcases R5StarProbeStationFaces.face_cases (hmem j) hright with ⟨_, hd⟩ | ⟨hne, _⟩
    · exact hd
    · exact (hne hc).elim
  exact ⟨he, hc, hd⟩

theorem probe_input_mem_Blk (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    nbr ((c.probeMoves hcode hseed row).get i).1
      (turn c.turn (inF (localAt c row i).2)) ∈
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk := by
  have hsite : nbr ((c.probeMoves hcode hseed row).get i).1
      (turn c.turn (inF (localAt c row i).2)) =
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).predCell := by
    rw [get_localAt]
    change nbr (c.place (localAt c row i).1)
      (OwnedFrame.turnJ c.turn (inF (localAt c row i).2)) = _
    rw [R5StarChainRegistration.place_nbr]
    by_cases hi : 0 < i.val
    · let k : Fin (c.probeMoves hcode hseed row).length :=
        ⟨i.val - 1, by have := i.isLt; omega⟩
      have hb := chain_input (localAt c row)
        (R5StarReceiverEntryParentGeometry.probeParentLocal c row.val)
        (localAt_mem_TS c row) (localAt_injective c row) (localAt_link c row)
        (localAt_first_input c row) (localAt_avoids_start c row)
        k i (by dsimp [k]; omega)
      rw [hb]
      change _ = receiverPred c (.probe row i)
      rw [receiverPred, dif_pos hi, get_localAt]
      rfl
    · have hz : i.val = 0 := by omega
      rw [localAt_first_input c row i hz]
      exact (R5StarReceiverEntryParentGeometry.probe_receiverPred_zero c row i hz).symm
  rw [hsite]
  exact predCell_mem_Blk _

theorem probe_forward (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i j : Fin (c.probeMoves hcode hseed row).length) (hj : j.val = i.val + 1) :
    ∃ e : Direction 3, ∃ l : Label,
      nbr (localAt c row i).1 e = (localAt c row j).1 ∧
      (localAt c row i).2 e = some l ∧
      D e.opposite l = some (localAt c row j).2 ∧
      e ≠ inF (localAt c row i).2 := by
  obtain ⟨e, hp, l, ha, hb, hnt⟩ := localAt_link c row i j hj
  obtain ⟨hne, hin, hd⟩ := chain_forward (localAt c row)
    (R5StarReceiverEntryParentGeometry.probeParentLocal c row.val)
    (localAt_mem_TS c row) (localAt_injective c row) (localAt_link c row)
    (localAt_first_input c row) (localAt_avoids_start c row)
    i j hj e l hp ha hb
  exact ⟨e, l, hp, ha, hd, hne⟩


/- Symbolic support of one source station; long index ranges stay symbolic. -/

open Q6StructuralProbeStore (tile2)
open P5TRouteProbeChain (startL runL termL retA retB loL)
open Q6StructuralProbeGuide (guidePiece)

def TwoFaces (t : PhysicalTile 3 Label) : Prop :=
  ∃ a b : Direction 3, ∀ d, t d ≠ none → d = a ∨ d = b

theorem tile2_support (a : Direction 3) (x : Label) (b : Direction 3) (y : Label) :
    TwoFaces (tile2 a x b y) := by
  refine ⟨a, b, ?_⟩
  intro d hd
  by_cases ha : d = a
  · exact Or.inl ha
  · by_cases hb : d = b
    · exact Or.inr hb
    · exact False.elim (hd (by simp only [tile2, ha, hb, ↓reduceIte]))

theorem reader_two (p : Bool) (s : State) (b : Bool)
    (r : Q6StructuralProbeReader.ReaderRole) (hr : r ≠ .en) :
    TwoFaces (rawTile p s b r) := by
  cases r with
  | en => exact (hr rfl).elim
  | _ => exact tile2_support _ _ _ _

theorem reader_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ readerPiece p s b) :
    TwoFaces m.2 ∨ m = (readerPos b .en, rawTile p s b .en) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  by_cases he : r = .en
  · subst r
    exact Or.inr rfl
  · exact Or.inl (reader_two p s b r he)

theorem start_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ startL p s b) : TwoFaces m.2 := by
  cases p
  · simp only [startL, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact tile2_support _ _ _ _
  · simp only [startL, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact tile2_support _ _ _ _

theorem run_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ runL p s b) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact tile2_support _ _ _ _

theorem term_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ termL p s b) : TwoFaces m.2 := by
  cases p
  · simp only [termL, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      exact tile2_support _ _ _ _
  · simp only [termL, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact tile2_support _ _ _ _

theorem retA_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ retA p s b) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact tile2_support _ _ _ _

theorem retB_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ retB p s b) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact tile2_support _ _ _ _

theorem lo_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ loL p s b) : TwoFaces m.2 := by
  cases p
  · simp only [loL, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact tile2_support _ _ _ _
  · simp only [loL, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    subst m
    exact tile2_support _ _ _ _

theorem guide_support (p : Bool) (s : State)
    (m : TMove) (hm : m ∈ guidePiece p s) : TwoFaces m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  rw [P5TRouteProbeDecoder.guide_eq]
  exact tile2_support _ _ _ _

theorem station_support (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ stationPiece p s b) :
    TwoFaces m.2 ∨
      m = (readerPos b .en, rawTile p s b .en) ∨
      m = (pos 31 1 0, forkTile p s b) := by
  simp only [P5TRouteProbeChain.station_eq, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with hr | hs | hu | rfl | ht | ha | rfl | hb | hl | hg | rfl
  · rcases reader_support p s b m hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inl (start_support p s b m hs)
  · exact Or.inl (run_support p s b m hu)
  · exact Or.inl (tile2_support _ _ _ _)
  · exact Or.inl (term_support p s b m ht)
  · exact Or.inl (retA_support p s b m ha)
  · exact Or.inl (tile2_support _ _ _ _)
  · exact Or.inl (retB_support p s b m hb)
  · exact Or.inl (lo_support p s b m hl)
  · exact Or.inl (guide_support p (step s b).2 m hg)
  · exact Or.inr (Or.inr rfl)

theorem two_noninput_unique {t : PhysicalTile 3 Label} (ht : TwoFaces t)
    {input e f : Direction 3}
    (hi : t input ≠ none) (he : t e ≠ none) (hf : t f ≠ none)
    (hei : e ≠ input) (hfi : f ≠ input) : e = f := by
  obtain ⟨u, v, cover⟩ := ht
  have h1 := cover input hi
  have h2 := cover e he
  have h3 := cover f hf
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> aesop

theorem en_inF (p : Bool) (s : State) (b : Bool) :
    inF (rawTile p s b .en) = xm := by
  have hm : (readerPos b .en, rawTile p s b .en) ∈ stationPiece p s b := by
    rw [P5TRouteProbeChain.station_eq]
    exact List.mem_append_left _ (by simp [readerPiece])
  have hs := P5TRouteProbeChain.mem_TS p s b _ hm
  exact (R5StarProbeStationFaces.decoded_eq hs
    (show rawTile p s b .en xm = some (.north (.cp p s)) from rfl)
    (show D xm (.north (.cp p s)) = some (rawTile p s b .en) from rfl)).symm

theorem fork_inF (p : Bool) (s : State) (b : Bool) :
    inF (forkTile p s b) = xm := by
  have hm : (pos 31 1 0, forkTile p s b) ∈ stationPiece p s b := by
    unfold stationPiece
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hs := P5TRouteProbeChain.mem_TS p s b _ hm
  exact (R5StarProbeStationFaces.decoded_eq hs
    (show forkTile p s b xm = some (.guide p (step s b).2 .fork) from rfl)
    (show D xm (.guide p (step s b).2 .fork) = some (forkTile p s b) from rfl)).symm

theorem wrong_read_neighbour (b : Bool) :
    nbr (pos 2 1 0) (if b then ym else yp) = G2TypedDriver.readGuard b := by
  cases b <;> funext a <;> fin_cases a <;> rfl

theorem wrong_fork_neighbour (final : Bool) :
    nbr (pos 31 1 0) (if final then zp else yp) = G2TypedDriver.exitGuard final := by
  cases final <;> funext a <;> fin_cases a <;> rfl

theorem guarded_en_output (p : Bool) (s : State) (b : Bool)
    (e : Direction 3) (he : rawTile p s b .en e ≠ none) (hne : e ≠ xm)
    (hg : nbr (readerPos b .en) e ≠ G2TypedDriver.readGuard b) :
    e = (if b then yp else ym) := by
  have hm : e = ym ∨ e = yp := by
    by_cases h1 : e = ym
    · exact Or.inl h1
    · right
      by_contra h2
      exact he (by simp [rawTile, hne, h1, h2])
  rcases hm with h | h
  · subst e
    cases b
    · rfl
    · exact (hg (wrong_read_neighbour true)).elim
  · subst e
    cases b
    · exact (hg (wrong_read_neighbour false)).elim
    · rfl

theorem guarded_fork_output (p : Bool) (s : State) (b final : Bool)
    (e : Direction 3) (he : forkTile p s b e ≠ none) (hne : e ≠ xm)
    (hg : nbr (pos 31 1 0) e ≠ G2TypedDriver.exitGuard final) :
    e = (if final then yp else zp) := by
  have hm : e = zp ∨ e = yp := by
    by_cases h1 : e = zp
    · exact Or.inl h1
    · right
      by_contra h2
      exact he (by simp [forkTile, hne, h1, h2])
  rcases hm with h | h
  · subst e
    cases final
    · rfl
    · exact (hg (wrong_fork_neighbour true)).elim
  · subst e
    cases final
    · exact (hg (wrong_fork_neighbour false)).elim
    · rfl

theorem station_outputs_unique (p : Bool) (s : State) (b : Bool)
    (m : TMove) (hm : m ∈ stationPiece p s b) (final : Bool)
    (e f : Direction 3)
    (he : m.2 e ≠ none) (hf : m.2 f ≠ none)
    (hei : e ≠ inF m.2) (hfi : f ≠ inF m.2)
    (her : nbr m.1 e ≠ G2TypedDriver.readGuard b)
    (hfr : nbr m.1 f ≠ G2TypedDriver.readGuard b)
    (hex : nbr m.1 e ≠ G2TypedDriver.exitGuard final)
    (hfx : nbr m.1 f ≠ G2TypedDriver.exitGuard final) : e = f := by
  rcases station_support p s b m hm with ht | rfl | rfl
  · have hs := P5TRouteProbeChain.mem_TS p s b m hm
    obtain ⟨l, hl, _⟩ := R5StarProbeStationFaces.in_face hs
    exact two_noninput_unique ht (by simp [hl]) he hf hei hfi
  · have hei' : e ≠ xm := by simpa only [en_inF] using hei
    have hfi' : f ≠ xm := by simpa only [en_inF] using hfi
    exact (guarded_en_output p s b e he hei' her).trans
      (guarded_en_output p s b f hf hfi' hfr).symm
  · have hei' : e ≠ xm := by simpa only [fork_inF] using hei
    have hfi' : f ≠ xm := by simpa only [fork_inF] using hfi
    exact (guarded_fork_output p s b final e he hei' hex).trans
      (guarded_fork_output p s b final f hf hfi' hfx).symm


/- Whole-U* inverses, retaining the exceptional families. -/

theorem star_decoded_receiver (j : Fin 4) (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hdec : D d l = some v)
    (producer : PhysicalTile 3 String)
    (hp : producer ∈ P5SeamRepair.r5InventorySeam.stock)
    (f : Direction 3)
    (hf : producer f = some (FrozenFrames.label j (labelSpell l)))
    (x : PhysicalTile 3 String) (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hd : x (turn j d) = some (FrozenFrames.label j (labelSpell l))) :
    x = stile j v := by
  obtain ⟨y, rfl, hy, halt⟩ := R5StarProbeReceivers.station_recv j l producer hp f hf
    (turn j d) x hx hd
  simp only [Equiv.symm_apply_apply] at hy halt
  rcases halt with hs | hr | ⟨hd, hl⟩
  · obtain ⟨a, ha, rfl, had⟩ := R5StarProbeReceivers.station_pull hs hy
    rcases P5TRouteProbeDecoder.D_ok a ha d l had with hn | haD
    · rw [hdec] at hn
      cases hn
    · have hav : a = v := Option.some.inj (haD.symm.trans hdec)
      rw [hav]
      rfl
  · exact (P5TProbeUnion.reset_no_decoded_face d l v hdec y
      (Z10BStructuralProbe.reset_stock_subset hr) hy).elim
  · subst d
    rcases hl with hl | hl
    · have hl' : l = .north (.lo false .head 3) :=
        P5TSpellReflect.labelSpell_injective hl
      subst l
      exact (P5TProbeUnion.decoded_lo3_zp_false false .head v hdec).elim
    · have hl' : l = .north (.lo true .head 3) :=
        P5TSpellReflect.labelSpell_injective hl
      subst l
      exact (P5TProbeUnion.decoded_lo3_zp_false true .head v hdec).elim

theorem star_decoded_output (j : Fin 4) (a : PhysicalTile 3 Label)
    (ha : a ∈ R5StarProbeStationFaces.TS) (e : Direction 3) (l : Label)
    (hae : a e = some l) (v : PhysicalTile 3 Label)
    (hdec : D e.opposite l = some v)
    (x : PhysicalTile 3 String) (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (stile j a) x (turn j e)) :
    x = stile j v := by
  obtain ⟨g, hag, hxg⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have ht := R5StarProbeReceivers.stile_face j a e l hae
    (R5StarOrientationProbe.nonterm_of_decoded hdec)
  have hgl : g = FrozenFrames.label j (labelSpell l) :=
    Option.some.inj (hag.symm.trans ht)
  subst g
  apply star_decoded_receiver j e.opposite l v hdec (stile j a)
    (R5StarProbeReceivers.stile_mem_U5 j ha) (turn j e) ht x hx
  simpa only [P5TOwnFibre.turn_opp] using hxg

theorem star_continue_receiver (j : Fin 4) (q : Bool)
    (producer : PhysicalTile 3 String)
    (hp : producer ∈ P5SeamRepair.r5InventorySeam.stock) (f : Direction 3)
    (hf : producer f =
      some (FrozenFrames.label j (labelSpell (.resetStart q .continueKey))))
    (x : PhysicalTile 3 String) (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hd : x (turn j ym) =
      some (FrozenFrames.label j (labelSpell (.resetStart q .continueKey)))) :
    x = R5StarProbeReceivers.rtile j
      (.serial q .tail ⟨0, P5TRouteReset.phase_length_pos .tail⟩) := by
  obtain ⟨y, rfl, hy, halt⟩ := R5StarProbeReceivers.station_recv j
    (.resetStart q .continueKey) producer hp f hf (turn j ym) x hx hd
  simp only [Equiv.symm_apply_apply] at hy halt
  rcases halt with hs | hr | ⟨hd, hl⟩
  · obtain ⟨a, ha, rfl, had⟩ := R5StarProbeReceivers.station_pull hs hy
    have hbad := R5StarProbeStationFaces.rs_face ha had
      (show R5StarProbeStationFaces.IsRS (.resetStart q .continueKey) from trivial)
    exact (R5StarProbeContact.yp_ne_ym hbad.symm).elim
  · obtain ⟨r, hk, rfl, g, hg, hspell⟩ := R5StarProbeReceivers.reset_pull hr hy
    have hge : g = .continueIn q := P5TSpellReflectReset.spell_injective
      (hspell.trans (P5TProbeUnionGrammar.continue_alias q).symm)
    subst g
    have hmem : Q6StructuralProbeResetLN.typedFaces r ∈ P5TRouteReset.stockT :=
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    have hdec : P5TRouteReset.DR ym (.continueIn q) =
        some (P5TRouteReset.firstTile q .tail) :=
      P5TRouteReset.DR_in q .tail
        ⟨0, P5TRouteReset.phase_length_pos .tail⟩
    rcases P5TRouteReset.DR_ok _ hmem ym (.continueIn q) hg with hn | hrD
    · rw [hdec] at hn
      cases hn
    · have ht : Q6StructuralProbeResetLN.typedFaces r =
          P5TRouteReset.firstTile q .tail :=
        Option.some.inj (hrD.symm.trans hdec)
      change P5TOwnPlatform.inst j
        (fun e => (Q6StructuralProbeResetLN.typedFaces r e).map
          Q6StructuralProbeResetLN.spell) =
        P5TOwnPlatform.inst j
        (fun e => (P5TRouteReset.firstTile q .tail e).map
          Q6StructuralProbeResetLN.spell)
      rw [ht]
  · exact ((by decide : (ym : Direction 3) ≠ zp) hd).elim

theorem star_continue_output (j : Fin 4) (a : PhysicalTile 3 Label)
    (ha : a ∈ R5StarProbeStationFaces.TS) (q : Bool)
    (hae : a yp = some (.resetStart q .continueKey))
    (x : PhysicalTile 3 String) (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (stile j a) x (turn j yp)) :
    x = R5StarProbeReceivers.rtile j
      (.serial q .tail ⟨0, P5TRouteReset.phase_length_pos .tail⟩) := by
  obtain ⟨g, hag, hxg⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have ht := R5StarProbeReceivers.stile_face j a yp
    (.resetStart q .continueKey) hae (by intro p he; cases he)
  have hgl : g = FrozenFrames.label j (labelSpell (.resetStart q .continueKey)) :=
    Option.some.inj (hag.symm.trans ht)
  subst g
  apply star_continue_receiver j q (stile j a)
    (R5StarProbeReceivers.stile_mem_U5 j ha) (turn j yp) ht x hx
  simpa only [← P5TOwnFibre.turn_opp, show yp.opposite = ym by rfl] using hxg

theorem star_terminal_output (j : Fin 4) (a : PhysicalTile 3 Label)
    (ha : a ∈ R5StarProbeStationFaces.TS) (q : Bool)
    (hae : a yp = some (.resetStart q .terminalKey))
    (x : PhysicalTile 3 String) (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (stile j a) x (turn j yp)) :
    x = P5SeamRepair.apexHead (j + 2) q := by
  obtain ⟨g, hag, hxg⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have hout : stile j a (P5ForkReplacementDesign.outputDir j) =
      some (P5ForkReplacementDesign.seamLabel (j + 2) q) := by
    rw [R5StarProbeTerminal.terminal_stile j ha hae]
    exact R5StarProbeTerminal.seamFork_output j q
  have hgl : g = P5ForkReplacementDesign.seamLabel (j + 2) q :=
    Option.some.inj (hag.symm.trans hout)
  subst g
  exact R5StarProbeTerminal.star_seam_receiver j ha hae hx hxg

theorem terminal_apex_tile (c : ReceiverContext code) (q : Bool) :
    P5SeamRepair.apexHead (c.turn + 2) q =
      R5IntakeTailConcrete.apexTile c.side q 0 := by
  change P5SeamRepair.apexHead (c.side + 2 + 2) q = _
  rw [R5StarProbeTerminal.side_add]
  rfl

theorem continue_tile_actual (side : Fin 4) (p : Q6serGen.Parity) :
    R5StarProbeReceivers.rtile (side + 2)
      (.serial (P5TDrivers.bitOf p) .tail
        ⟨0, P5TRouteReset.phase_length_pos .tail⟩) =
      P5TDrivers.renderS side (ResetTailHead.tailSourceMove p 0).2 := by
  cases p <;> rfl


/- Actual placed source geometry at every nonterminal PROBE move. -/

theorem localAt_nbr (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) (d : Direction 3) :
    nbr ((c.probeMoves hcode hseed row).get i).1 (turn c.turn d) =
      c.place (nbr (localAt c row i).1 d) := by
  rw [get_localAt]
  exact R5StarChainRegistration.place_nbr c _ d

theorem probe_nonterminal_contact (c : ReceiverContext code)
    (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 < (c.probeMoves hcode hseed row).length) :
    ReceiverContact c (.probe row i) := by
  intro E x hx hpos
  obtain ⟨d, rfl⟩ : ∃ d : Direction 3, E = turn c.turn d :=
    ⟨(turn c.turn).symm E, by simp⟩
  by_cases hblocked : nbr ((c.probeMoves hcode hseed row).get i).1 (turn c.turn d) ∈
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk
  · exact Or.inl hblocked
  right
  change 0 < bondStrength R5Platform.glue.interactionLaw
    ((c.probeMoves hcode hseed row).get i).2 x (turn c.turn d) at hpos
  rw [get_localAt] at hpos
  change 0 < bondStrength R5Platform.glue.interactionLaw
    (stile c.turn (localAt c row i).2) x (turn c.turn d) at hpos
  have hn : (localAt c row i).2 d ≠ none := by
    intro blank
    obtain ⟨g, hg, _⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
    rw [R5StarProbeReceivers.stile_none c.turn _ d blank] at hg
    cases hg
  have hdi : d ≠ inF (localAt c row i).2 := by
    intro he
    apply hblocked
    rw [he]
    exact probe_input_mem_Blk c row i
  let j : Fin (c.probeMoves hcode hseed row).length := ⟨i.val + 1, hi⟩
  obtain ⟨o, l, hgeo, hface, hdec, hoi⟩ := probe_forward c row i j rfl
  have hon : (localAt c row i).2 o ≠ none := by simp [hface]
  obtain ⟨t, ht, m, hm, hrep⟩ := localAt_station c row i
  have htile : (localAt c row i).2 = m.2 := by simpa only [translateMove] using congrArg (fun x : TMove => x.2) hrep
  have here (q : Position 3)
      (hq : q ∈ ({G2TypedDriver.readGuard t.2.1,
        G2TypedDriver.exitGuard t.2.2.isEmpty} : Finset (Position 3))) :
      nbr m.1 d ≠ q := by
    intro hq'
    apply hblocked
    rw [localAt_nbr, hrep]
    change c.place (nbr (Position.translate _ (Position.translate _ m.1)) d) ∈ _
    rw [P5TRoutePt.nbr_translate, P5TRoutePt.nbr_translate, hq']
    exact probe_cut_mem_Blk c row i _ (row_guard_mem c row t ht q hq)
  have there (q : Position 3)
      (hq : q ∈ ({G2TypedDriver.readGuard t.2.1,
        G2TypedDriver.exitGuard t.2.2.isEmpty} : Finset (Position 3))) :
      nbr m.1 o ≠ q := by
    intro hq'
    apply probe_row_cut_disjoint c row j _ (row_guard_mem c row t ht q hq)
    rw [get_localAt]
    change c.place (localAt c row j).1 = _
    rw [← hgeo, hrep]
    change c.place (nbr (Position.translate _ (Position.translate _ m.1)) o) = _
    rw [P5TRoutePt.nbr_translate, P5TRoutePt.nbr_translate, hq']
  have hd : d = o := station_outputs_unique
    (P5TDrivers.bitOf (ProbeRowFrame.rowParity row.val)) t.1 t.2.1
    m hm t.2.2.isEmpty d o
    (by simpa only [htile] using hn) (by simpa only [htile] using hon)
    (by simpa only [htile] using hdi) (by simpa only [htile] using hoi)
    (here _ (by simp)) (there _ (by simp))
    (here _ (by simp)) (there _ (by simp))
  subst d
  have hxt := star_decoded_output c.turn (localAt c row i).2
    (localAt_mem_TS c row i) o l hface (localAt c row j).2 hdec x hx hpos
  refine ⟨.probe row j, ReceiverEdge.probe row i j rfl, ?_⟩
  change (c.probeMoves hcode hseed row).get j =
    (nbr ((c.probeMoves hcode hseed row).get i).1 (turn c.turn o), x)
  rw [get_localAt c row j, localAt_nbr]
  exact Prod.ext (congrArg c.place hgeo.symm) hxt.symm


/- The final move of the whole row: guide input, capped LU, reset/apex. -/

theorem get_zero_of_head {α : Type*} (l : List α) (a : α) (h : l.head? = some a) :
    ∃ hp : 0 < l.length, l.get ⟨0,hp⟩ = a := by
  cases l with
  | nil => cases h
  | cons x xs => exact ⟨Nat.succ_pos _, Option.some.inj h⟩

theorem probe_get_last (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 = (c.probeMoves hcode hseed row).length) :
    (ReceiverRole.probe row i : ReceiverRole hcode hseed c).move =
      probeLast c row.val := by
  have h := context_probe_last (hcode := hcode) (hseed := hseed) c row
  rw [List.getLast?_eq_getElem?,
    show (c.probeMoves hcode hseed row).length - 1 = i.val by omega,
    List.getElem?_eq_getElem i.isLt] at h
  change (c.probeMoves hcode hseed row).get i = _
  rw [List.get_eq_getElem]
  exact Option.some.inj h

theorem probeLast_neighbor (c : ReceiverContext code) (k : Nat) (d : Direction 3) :
    nbr (probeLast c k).1 (turn c.turn d) =
      c.place (Position.translate (ProbeRowFrame.rowOffset c.C c.M c.fields.ds k)
        (nbr (pos 31 1 0) d)) := by
  change nbr (c.place (Position.translate (ProbeRowFrame.rowOffset c.C c.M c.fields.ds k)
    (pos 31 1 0))) (OwnedFrame.turnJ c.turn d) = _
  rw [R5StarChainRegistration.place_nbr]
  congr 1
  exact PassDriver.translate_comm d.step _ _

theorem placed_station_before_fork (c : ReceiverContext code) (v : Position 3)
    (p : Bool) (s : State) (b : Bool) :
    ∃ pre : List (PhysicalMove 3 String),
      (stationPiece p s b).map (R5StarProbeForwardChain.placedMove c v) =
        pre ++ [R5StarProbeForwardChain.placedMove c v
          (pos 31 1 0, forkTile p s b)] ∧
      c.place (Position.translate v (pos 30 1 0)) ∈ pre.map Prod.fst := by
  let pre := (Q6StructuralProbeStation.nativePiece p s b ++ guidePiece p (step s b).2).map
    (R5StarProbeForwardChain.placedMove c v)
  refine ⟨pre, ?_, ?_⟩
  · simp only [pre, stationPiece, List.map_append, List.map_cons, List.map_nil]
  · dsimp only [pre]
    rw [List.map_map]
    apply List.mem_map.mpr
    refine ⟨(pos 30 1 0, Q6StructuralProbeGuide.guideTile p (step s b).2 (62 : Fin 63)),
      ?_, rfl⟩
    apply List.mem_append_right
    unfold guidePiece
    apply List.mem_map.mpr
    refine ⟨(62 : Fin 63), by simp, ?_⟩
    rw [P5TRouteProbeGeom.guide_last]

theorem probe_pass_before_fork (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (s : State) (b : Bool) (w : List Bool) :
    ∃ pre : List (PhysicalMove 3 String),
      (((P5TDrivers.probeDriverS c.side p).passSchedule
        (simulator code hcode hseed) s (b :: w)).map
          (R5StarProbeForwardChain.placedPlacement c v)) =
        pre ++ [R5StarProbeForwardChain.placedMove c v (pos 31 1 0,
          forkTile (P5TDrivers.bitOf p)
            (R5StarProbeForwardChain.lastPair s b w).1
            (R5StarProbeForwardChain.lastPair s b w).2)] ∧
      c.place (Position.translate v (pos 30 1 0)) ∈ pre.map Prod.fst := by
  induction w generalizing s b with
  | nil =>
      rw [R5StarProbeForwardChain.probe_pass_cons, List.map_append,
        R5StarProbeForwardChain.probe_pass_nil, List.map_nil, List.append_nil,
        R5StarProbeForwardChain.probe_station_eq]
      simp only [List.length_nil, PassDriver.Driver.origin_zero]
      have hz : Position.translate v 0 = v := by
        funext k
        simp [Position.translate]
      rw [hz]
      exact placed_station_before_fork c v (P5TDrivers.bitOf p) s b
  | cons b' w ih =>
      rw [R5StarProbeForwardChain.probe_pass_cons, List.map_append]
      obtain ⟨pre, he, hmem⟩ := ih (step s b).2 b'
      refine ⟨(((P5TDrivers.probeDriverS c.side p).stationSchedule
        (simulator code hcode hseed) s b (b' :: w).length).map
          (R5StarProbeForwardChain.placedPlacement c v)) ++ pre, ?_, ?_⟩
      · rw [he, List.append_assoc]
        rfl
      · rw [List.map_append]
        exact List.mem_append_right _ hmem

theorem probe_last_input_mem_Blk (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 = (c.probeMoves hcode hseed row).length) :
    c.place (Position.translate (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (pos 30 1 0)) ∈
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk := by
  obtain ⟨pre, he, hmem⟩ := probe_pass_before_fork c
    (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (ProbeRowFrame.rowParity row.val) .head true (c.probeWord row.val).tail
  have hword : c.probeWord row.val = true :: (c.probeWord row.val).tail := rfl
  have hL : c.probeMoves hcode hseed row = pre ++ [probeLast c row.val] := by
    rw [context_probe_eq, hword]
    exact he
  have hlen : pre.length = i.val := by
    have hh := congrArg List.length hL
    simp only [List.length_append, List.length_singleton] at hh
    omega
  have htake : (c.probeMoves hcode hseed row).take i.val = pre := by
    calc
      _ = (pre ++ [probeLast c row.val]).take i.val := congrArg (fun l => l.take i.val) hL
      _ = pre := by rw [←hlen, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change _ ∈ cellsBefore (c.probeMoves hcode hseed row) i.val
  unfold cellsBefore
  rw [htake]
  exact hmem

theorem probe_last_cap_mem_Blk (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    c.place (Position.translate (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (pos 31 1 1)) ∈
      (AuthSource.receiver c (.probe row i) : AuthSource code hcode hseed).Blk := by
  let D := P5TDrivers.rowDriverS c.side c.C c.M c.fields.ds row.val
  let w := ProbeRowFrame.probeTail c.fields.ds row.val
  let v := ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val
  let z := D.lastStation State.head true w
  have hm : (z.1, z.2, ([] : List Bool)) ∈ D.stations .head (true :: w) :=
    D.lastStation_mem_stations _ true w
  have hcar : Position.translate v (pos 31 1 1) ∈ D.carried z.1 z.2 true := by
    change Position.translate v (pos 31 1 1) ∈
      ({G2TypedDriver.readGuard z.2, G2TypedDriver.exitGuard true} : Finset (Position 3)).image
        (Position.translate v)
    apply Finset.mem_image.mpr
    refine ⟨pos 31 1 1, ?_, rfl⟩
    simp [G2TypedDriver.exitGuard]
  apply probe_cut_mem_Blk c row i
  change Position.translate v (pos 31 1 1) ∈ D.cutOccupied .head true w
  unfold PassDriver.Driver.cutOccupied
  apply Finset.mem_union_left
  apply PassDriverDeclared.mem_listUnion.mpr
  refine ⟨(z.1, z.2, ([] : List Bool)), hm, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨Position.translate v (pos 31 1 1), hcar, ?_⟩
  simp only [List.length_nil, PassDriver.Driver.origin_zero, PassDriver.translate_zero]

theorem probe_last_contact (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (hi : i.val + 1 = (c.probeMoves hcode hseed row).length) :
    ReceiverContact c (.probe row i) := by
  intro e x hx hpos
  let p := ProbeRowFrame.rowParity row.val
  let sb := R5StarProbeForwardChain.lastPair State.head true (c.probeWord row.val).tail
  let a := forkTile (P5TDrivers.bitOf p) sb.1 sb.2
  have ha : a ∈ R5StarProbeStationFaces.TS := by
    apply (Q6StructuralProbeFamily.mem_stationFamily_stock_iff a).mpr
    refine ⟨P5TDrivers.bitOf p, sb.1, sb.2, pos 31 1 0, ?_⟩
    change (pos 31 1 0, a) ∈ (_ ++ _) ++ [(pos 31 1 0, a)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hm := probe_get_last c row i hi
  obtain ⟨d, rfl⟩ : ∃ d : Direction 3, e = turn c.turn d :=
    ⟨(turn c.turn).symm e, by simp⟩
  rw [hm] at hpos ⊢
  change 0 < bondStrength R5Platform.glue.interactionLaw
    (stile c.turn a) x (turn c.turn d) at hpos
  have hn : a d ≠ none := by
    intro hd
    obtain ⟨g, hg, _⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
    rw [R5StarProbeReceivers.stile_none c.turn a d hd] at hg
    cases hg
  have hd : d = xm ∨ d = zp ∨ d = yp := by
    by_cases hx' : d = xm
    · exact Or.inl hx'
    by_cases hz' : d = zp
    · exact Or.inr (Or.inl hz')
    by_cases hy' : d = yp
    · exact Or.inr (Or.inr hy')
    exact (hn (by simp [a, forkTile, hx', hz', hy'])).elim
  rcases hd with rfl | rfl | rfl
  · left
    rw [probeLast_neighbor]
    exact probe_last_input_mem_Blk c row i hi
  · left
    rw [probeLast_neighbor]
    exact probe_last_cap_mem_Blk c row i
  · right
    have hdone := context_row_done c row.val (by have := row.isLt; omega)
    change (step sb.1 sb.2).2 =
      if row.val < c.height then .done false else .done true at hdone
    by_cases hr : row.val < c.height
    · rw [if_pos hr] at hdone
      have hae : a yp = some (.resetStart (P5TDrivers.bitOf p) .continueKey) := by
        simp [a, forkTile, hdone, Q6StructuralProbeStation.resetKey, xm, zp, yp]
      have hxt : x = (resetFirst c row.val).2 :=
        (star_continue_output c.turn a ha (P5TDrivers.bitOf p) hae x hx hpos).trans
          (continue_tile_actual c.side p)
      let row' : Fin c.height := ⟨row.val, hr⟩
      obtain ⟨hj, hget⟩ := get_zero_of_head (c.resetMoves hcode hseed row')
        (resetFirst c row.val) (context_reset_head c row')
      let j : Fin (c.resetMoves hcode hseed row').length := ⟨0, hj⟩
      refine ⟨.reset row' j, ReceiverEdge.probeReset row row' i j rfl hi rfl, ?_⟩
      change (c.resetMoves hcode hseed row').get j = _
      rw [show (c.resetMoves hcode hseed row').get j = resetFirst c row.val from hget,
        probeLast_neighbor]
      exact Prod.ext rfl hxt.symm
    · rw [if_neg hr] at hdone
      have hrow : row.val = c.height := by have := row.isLt; omega
      have hae : a yp = some (.resetStart (P5TDrivers.bitOf p) .terminalKey) := by
        simp [a, forkTile, hdone, Q6StructuralProbeStation.resetKey, xm, zp, yp]
      have hxt : x = R5IntakeTailConcrete.apexTile c.side (P5TDrivers.bitOf p) 0 :=
        (star_terminal_output c.turn a ha (P5TDrivers.bitOf p) hae x hx hpos).trans
          (terminal_apex_tile c (P5TDrivers.bitOf p))
      refine ⟨.apex 0, ReceiverEdge.probeApex row i 0 hrow hi rfl, ?_⟩
      rw [apex_zero_eq, probeLast_neighbor]
      dsimp only [p] at hxt
      rw [hrow] at hxt ⊢
      exact Prod.ext rfl hxt.symm


/- The three original probe-parent edges and their original admission. -/

theorem probe_contact (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ReceiverContact c (.probe row i) := by
  by_cases hn : i.val + 1 < (c.probeMoves hcode hseed row).length
  · exact probe_nonterminal_contact c row i hn
  · exact probe_last_contact c row i (by have := i.isLt; omega)

theorem reset_positive (c : ReceiverContext code) (row : Fin c.height) :
    0 < (c.resetMoves hcode hseed row).length := by
  obtain ⟨h, _⟩ := get_zero_of_head (c.resetMoves hcode hseed row)
    (resetFirst c row.val) (context_reset_head c row)
  exact h

def probeNext (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ReceiverRole hcode hseed c :=
  if hn : i.val + 1 < (c.probeMoves hcode hseed row).length then
    .probe row ⟨i.val + 1, hn⟩
  else if hr : row.val < c.height then
    .reset ⟨row.val, hr⟩ ⟨0, reset_positive c ⟨row.val, hr⟩⟩
  else
    .apex 0

theorem probeNext_edge (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ReceiverEdge (.probe row i) (probeNext c row i) := by
  unfold probeNext
  split_ifs with hn hr
  · exact ReceiverEdge.probe row i _ rfl
  · exact ReceiverEdge.probeReset row _ i _ rfl (by have := i.isLt; omega) rfl
  · exact ReceiverEdge.probeApex row i 0 (by have := row.isLt; omega)
      (by have := i.isLt; omega) rfl

theorem probeNext_of_edge (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (after : ReceiverRole hcode hseed c)
    (edge : ReceiverEdge (.probe row i) after) :
    after = probeNext c row i := by
  cases edge with
  | probe r i' j next =>
    have hn : i.val + 1 < (c.probeMoves hcode hseed row).length := by
      rw [← next]
      exact j.isLt
    simp only [probeNext, dif_pos hn]
    have hj : j = ⟨i.val + 1, hn⟩ := Fin.ext next
    rw [hj]
  | probeReset r r' i' j same last first =>
    have hn : ¬ i.val + 1 < (c.probeMoves hcode hseed row).length := by omega
    have hr : row.val < c.height := by rw [← same]; exact r'.isLt
    simp only [probeNext, dif_neg hn, dif_pos hr]
    have hj : j = ⟨0, reset_positive c r'⟩ := Fin.ext first
    have hrow : r' = ⟨row.val, hr⟩ := Fin.ext same
    rw [hj]
    exact congrArg
      (fun s : Fin c.height =>
        (ReceiverRole.reset s ⟨0, reset_positive c s⟩ : ReceiverRole hcode hseed c))
      hrow
  | probeApex r i' a terminal last first =>
    have hn : ¬ i.val + 1 < (c.probeMoves hcode hseed row).length := by omega
    have hr : ¬ row.val < c.height := by omega
    simp only [probeNext, dif_neg hn, dif_neg hr]
    have ha : a = 0 := Fin.ext first
    rw [ha]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The exact next placed full Node, determined by the original source index and row. -/
theorem raw_probe_next_node (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source =
      .receiver context (.probe row index)) :
    (probeNext context row index).move =
      ((history.placement child).position, (history.placement child).tile) := by
  obtain ⟨hq, hstock, hbond, hfree⟩ :=
    R5StarInteriorLift.birth_contact T child atRank parent earlier parentRef
  rw [source] at hq hbond hfree
  change (history.placement child).position =
    nbr (ReceiverRole.probe row index : ReceiverRole hcode hseed context).move.1 _ at hq
  change 0 < bondStrength R5Platform.glue.interactionLaw
    (ReceiverRole.probe row index : ReceiverRole hcode hseed context).move.2 _ _ at hbond
  rcases probe_contact context row index _ _ hstock hbond with hblocked | ⟨after, edge, node⟩
  · rw [← hq] at hblocked
    exact absurd hblocked hfree
  · have hnxt : after = probeNext context row index :=
      probeNext_of_edge context row index after edge
    simpa only [hnxt, ← hq] using node

/-- Exactly the original current-occurrence SourceRegistration conclusion. -/
theorem raw_probe_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source =
      .receiver context (.probe row index)) :
    ∃ reg : AuthRegistration history child,
      EdgeData (raw := raw) (prevOf T child atRank) reg ∧
      ∀ d : R5StarOutgoingSource.Dispatch.Occurrence, reg.source = .dispatch d →
        SelectedRootBindingPrior (prevOf T child atRank) d.source.root := by
  exact R5StarInteriorLift.receiver_interior T child atRank parent earlier parentRef
    context (.probe row index) source (probe_contact context row index)

#check probe_contact
#check raw_probe_next_node
#check raw_probe_admitted
#print axioms typedPass_map
#print axioms probe_row_cut_disjoint
#print axioms probe_input_mem_Blk
#print axioms station_outputs_unique
#print axioms star_decoded_receiver
#print axioms star_continue_receiver
#print axioms probe_nonterminal_contact
#print axioms probe_last_contact
#print axioms probe_contact
#print axioms raw_probe_next_node
#print axioms raw_probe_admitted

end
end Tile.Section4.Round3.R5StarProbeRegistration
