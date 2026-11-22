/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.OddContinuation

@[expose] public section


/-! Indexed geometry for the original 63-role Q6SER guide. The guide is
assembled from twelve source waypoint segments, not a row table. -/

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideInterior

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Guide
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.PolylineAdjacency Tile.Construction.Prefix.PathGeometry
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PostLoRoute
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.OddCoverage
open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath
open Tile.Construction.Prefix.ResetReceivers
open Tile.Construction.Prefix.OddContinuation
open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule
open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule
open Tile.Construction.Prefix.ReturnOrder

private theorem guide_goodSegments :
    GoodSegments (guideCorners.zip guideCorners.tail) := by decide

theorem guidePoints_drop_one_chain :
    Chain (guidePoints.drop 1) := by
  have hc := flatMap_axisSegment_chain _ guide_goodSegments
  have he : guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
    exact polyline_drop_one_eq_pairSegments guideCorners
  rw [he]
  exact hc

theorem guide_indexed_geometry (j : Nat) (hj : j + 1 < 63) :
    let q := thisPoint ⟨j, by omega⟩
    let r := thisPoint ⟨j + 1, hj⟩
    nbr (pos q.1 q.2.1 q.2.2) (toward q r) =
      pos r.1 r.2.1 r.2.2 ∧
    toward r q = (toward q r).opposite := by
  dsimp
  have hl := chain_indexed (guidePoints.drop 1)
    guidePoints_drop_one_chain j (by simp [guide_length]; omega)
  have hq : (guidePoints.drop 1)[j]'(by simp [guide_length]; omega) =
      thisPoint ⟨j, by omega⟩ := by
    simp [thisPoint, sourcePoint, guide_length]
  have hr : (guidePoints.drop 1)[j+1]'(by simp [guide_length]; omega) =
      thisPoint ⟨j+1, hj⟩ := by
    simp [thisPoint, sourcePoint, guide_length]
  rw [hq, hr] at hl
  exact ⟨hl.geometry, hl.2.2.2⟩

private theorem guide_noUturn (i : Fin 63) :
    toward (thisPoint i) (prevPoint i) ≠
      toward (thisPoint i) (nextPoint i) := by
  have h : ∀ j : Fin 63,
      toward (thisPoint j) (prevPoint j) ≠
        toward (thisPoint j) (nextPoint j) := by decide
  exact h i

private theorem guide_nonzero_position (i : Fin 63) (hi : i ≠ 0) :
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 ≠ pos 8 1 0 := by
  have h : ∀ j : Fin 63,
      pos (thisPoint j).1 (thisPoint j).2.1 (thisPoint j).2.2 = pos 8 1 0 →
        j = 0 := by decide
  exact fun he => hi (h i he)

theorem guide_interior_output (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (guideCell s b i).2 (toward (thisPoint i) (nextPoint i)) =
      some (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩)) := by
  have hdir := guide_noUturn i
  by_cases hz : i = 0
  · subst i
    have h0 : toward (thisPoint 0) (nextPoint 0) = xp := by decide
    have hface : toward (thisPoint 0) (prevPoint 0) = xm := by decide
    have hpos0 : pos (thisPoint 0).1 (thisPoint 0).2.1 (thisPoint 0).2.2 =
        pos 8 1 0 := by decide
    rw [h0]
    simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
      firstGuideTile, guideTile, Tile.Construction.Prefix.Guide.outgoing, hface, hpos0,
      h0, xp, xm, zm]
  · have hpos := guide_nonzero_position i hz
    simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
      firstGuideTile, guideTile, hpos, hdir.symm, Tile.Construction.Prefix.Guide.outgoing, hi]

theorem guide_interior_input (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (guideCell s b ⟨i.val + 1, hi⟩).2
      (toward (thisPoint i) (nextPoint i)).opposite =
      some (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩)) := by
  let j : Fin 63 := ⟨i.val + 1,hi⟩
  have hpos : (guideCell s b j).2 = guideTile true (step s b).2 j := by
    simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
      firstGuideTile, guide_nonzero_position j (by simp [j])]
  change (guideCell s b j).2 _ = _
  rw [hpos]
  have hpt : prevPoint j = thisPoint i := by
    simp [prevPoint, thisPoint, sourcePoint, j]
  have hdir := (guide_indexed_geometry i.val hi).2
  have hrev : (toward (thisPoint i) (nextPoint i)).opposite =
      toward (thisPoint j) (prevPoint j) := by
    have hn : nextPoint i = thisPoint j := by
      simp [nextPoint, thisPoint, sourcePoint, j]
    rw [hn, hpt]
    simpa only [j] using hdir.symm
  rw [hrev]
  simp [guideTile, Tile.Construction.Prefix.Guide.incoming, j]

/-- The indexed guide edge namespace is absent from all native and detour
source components. The fork uses the separate terminal `.fork` port. -/
def guideEdgeKey : Label → Option Unit
  | .guide true _ (.edge _) => some ()
  | _ => none

def NoGuideEdge (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind guideEdgeKey = none

private theorem wrap_noGuideEdge (s : State) (t : PhysicalTile 3 Label)
    (h : NoGuideEdge t) : NoGuideEdge (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht, guideEdgeKey]
  · exact h d

private theorem rawReader_noGuideEdge (s : State) (b : Bool) (r : Role) :
    NoGuideEdge (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem reader_noGuideEdge (s : State) (b : Bool) (r : Role) :
    NoGuideEdge (readerTile true s b r) := by
  intro d
  have hr := rawReader_noGuideEdge s b r d
  unfold readerTile
  split_ifs <;> first | exact hr | rfl | simpa [guideEdgeKey] using hr

private theorem rawStore_noGuideEdge (s : State) (b : Bool)
    (a : StoreAtom (s,b)) : NoGuideEdge (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp only [rawStoreRoleCell, storeInitialCell,
      startTile, startSecondTile, bridgeStartTile, northCornerTile,
      Bool.true_eq, ↓reduceIte, tile2] <;> split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;> simp only [tile2] <;> split_ifs <;> rfl

private theorem shiftedStore_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideEdge t) :
    NoGuideEdge (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideEdge t) :
    NoGuideEdge (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noGuideEdge s t h d

private theorem store_source_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoGuideEdge (nativeStoreTile true s b q t) := by
  apply nativeStore_noGuideEdge
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoGuideEdge t0 := by simpa only [ha] using rawStore_noGuideEdge s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noGuideEdge s b q0 t0 ht
  · cases hm
    exact shiftedStore_noGuideEdge s b q0 t0 ht

private theorem double_noGuideEdge (s : State) (b : Bool) (i : Fin 30) :
    NoGuideEdge (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem return_path_noGuideEdge (s : State) (b : Bool)
    (i : PathIndex s b) : NoGuideEdge (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturn_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideEdge t) :
    NoGuideEdge (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noGuideEdge s t h d

private theorem return_source_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoGuideEdge (nativeReturnTile true s b q t) := by
  apply nativeReturn_noGuideEdge
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noGuideEdge s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noGuideEdge s b i

private theorem lo_noGuideEdge (s : State) (b : Bool) :
    NoGuideEdge (loCell s b).2 := by
  intro d
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,northShift,
      sourceStoreY,wrapNative,tile2,hw,ht,hb,guideEdgeKey,
      xp,xm,yp,ym,zm,zp,pos]

private theorem native_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) : NoGuideEdge t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noGuideEdge s b r
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noGuideEdge s b q0 t0 hm
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noGuideEdge s b i
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noGuideEdge s b q0 t0 hm
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noGuideEdge s b

private theorem marker_noGuideEdge (next : State) (i : Fin 90) :
    NoGuideEdge (markerTile true next i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noGuideEdge (i : Fin 534) :
    NoGuideEdge (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

private theorem fork_noGuideEdge (s : State) (b : Bool) :
    NoGuideEdge (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- A guide edge in the complete original odd station stock comes from one
of its source-positioned guide roles. -/
theorem station_guide_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Fin 62)
    (h : t d = some (.guide true next (.edge j))) :
    ∃ s b i, t = (guideCell s b i).2 := by
  have hn : (t d).bind guideEdgeKey ≠ none := by
    simpa [h, guideEdgeKey]
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noGuideEdge s b q t ht d))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (marker_noGuideEdge (step s b).2 i d))
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (backwrite_noGuideEdge i d))
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨s,b,i,rfl⟩
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (fork_noGuideEdge s b d))

private theorem patched_edge_raw (s : State) (b : Bool) (j : Fin 63)
    (d : Direction 3) (next : State) (i : Fin 62)
    (h : (guideCell s b j).2 d = some (.guide true next (.edge i))) :
    guideTile true (step s b).2 j d = some (.guide true next (.edge i)) := by
  change firstGuideTile true s b
    (pos (thisPoint j).1 (thisPoint j).2.1 (thisPoint j).2.2)
    (guideTile true (step s b).2 j) d = _ at h
  unfold firstGuideTile at h
  split_ifs at h <;> first | exact h | cases h

private theorem raw_guide_receiver_index (next next' : State)
    (i : Fin 63) (hi : i.val + 1 < 63) (j : Fin 63)
    (h : guideTile true next' j
        (toward (thisPoint i) (nextPoint i)).opposite =
          some (.guide true next (.edge ⟨i.val, by omega⟩))) :
    next' = next ∧ j.val = i.val + 1 := by
  let d := toward (thisPoint i) (nextPoint i)
  change guideTile true next' j d.opposite = _ at h
  by_cases hin : d.opposite = toward (thisPoint j) (prevPoint j)
  · simp only [guideTile, hin, ↓reduceIte] at h
    have he := Label.guide.inj (Option.some.inj h)
    have hnext : next' = next := he.2.1
    have hp : incoming j = .edge ⟨i.val, by omega⟩ := he.2.2
    by_cases hz : j.val = 0
    · simp [Tile.Construction.Prefix.Guide.incoming, hz] at hp
    · simp [Tile.Construction.Prefix.Guide.incoming, hz] at hp
      exact ⟨hnext, by omega⟩
  · by_cases hout : d.opposite = toward (thisPoint j) (nextPoint j)
    · unfold guideTile at h
      rw [if_neg hin, if_pos hout] at h
      have he := Label.guide.inj (Option.some.inj h)
      have hp : outgoing j = .edge ⟨i.val, by omega⟩ := he.2.2
      by_cases hj : j.val + 1 < 63
      · simp [Tile.Construction.Prefix.Guide.outgoing, hj] at hp
        have hji : j = i := Fin.ext (by omega)
        subst j
        exact False.elim (Direction.opposite_ne_self d hout)
      · simp [Tile.Construction.Prefix.Guide.outgoing, hj] at hp
    · simp [guideTile, hin, hout] at h

private theorem guide_nonzero_tile (s : State) (b : Bool)
    (j : Fin 63) (hj : j ≠ 0) :
    (guideCell s b j).2 = guideTile true (step s b).2 j := by
  simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
    firstGuideTile, guide_nonzero_position j hj]

/-- The full original odd station family has exactly the next guide tile in
the incoming fibre of an indexed guide edge. -/
theorem guide_edge_fibre (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (thisPoint i) (nextPoint i)).opposite
      (some (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) =
      {(guideCell s b ⟨i.val + 1, hi⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨s',b',j,rfl⟩ := station_guide_edge_source t ht
      _ (step s b).2 ⟨i.val,by omega⟩ hface
    have hr := raw_guide_receiver_index (step s b).2 (step s' b').2 i hi j
      (patched_edge_raw s' b' j _ (step s b).2 ⟨i.val,by omega⟩ hface)
    have hj : j = ⟨i.val + 1,hi⟩ := Fin.ext hr.2
    subst j
    have hpos : (⟨i.val + 1,hi⟩ : Fin 63) ≠ 0 := by simp
    rw [guide_nonzero_tile s' b' _ hpos,
      guide_nonzero_tile s b _ hpos, hr.1]
    exact Finset.mem_singleton.mpr rfl
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨guide_mem s b ⟨i.val + 1,hi⟩,
      guide_interior_input s b i hi⟩

theorem guide_prefix_fresh (s : State) (b : Bool)
    (base : Finset (Position 3))
    (hbase : ∀ i : Fin 63, (guideCell s b i).1 ∉ base)
    (i : Fin 63) :
    (guideCell s b i).1 ∉
      prefixOccupied base (guideCell s b) i.val := by
  intro hm
  rcases Finset.mem_union.mp hm with hb | hp
  · exact hbase i hb
  · exact guide_strict_prefix_fresh s b i hp

/-- A guide role's raw predecessor is the LO position at role zero and the
previous source guide position thereafter. -/
theorem guide_predecessor_occupied (s : State) (b : Bool)
    (base : Finset (Position 3)) (hlo : pos 7 1 0 ∈ base)
    (i : Fin 63) :
    nbr (guideCell s b i).1 (toward (thisPoint i) (prevPoint i)) ∈
      prefixOccupied base (guideCell s b) i.val := by
  by_cases hz : i.val = 0
  · have he : i = 0 := Fin.ext hz
    subst i
    have hp : nbr (guideCell s b 0).1
        (toward (thisPoint 0) (prevPoint 0)) = pos 7 1 0 := by
      change nbr (pos 8 1 0) xm = pos 7 1 0
      decide
    rw [hp]
    exact Finset.mem_union_left _ hlo
  · have hj : i.val - 1 + 1 < 63 := by omega
    have hg := guide_indexed_geometry (i.val-1) hj
    have he : i.val-1+1=i.val := by omega
    have hprev : prevPoint i = thisPoint ⟨i.val-1,by omega⟩ := by
      simp [prevPoint,thisPoint,sourcePoint,he]
    have hrev : nbr (guideCell s b i).1
        (toward (thisPoint i) (prevPoint i)) =
        (guideCell s b ⟨i.val-1,by omega⟩).1 := by
      rw [hprev]
      have hpos := hg.1
      have hdir := hg.2
      simp only [he] at hpos hdir
      change nbr (pos (thisPoint i).1 (thisPoint i).2.1
        (thisPoint i).2.2)
        (toward (thisPoint i) (thisPoint ⟨i.val-1,by omega⟩)) = _
      rw [hdir,←hpos]
      exact nbr_nbr_opposite _ _
    rw [hrev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

/-- Other guide faces either point to an already occupied parent or carry no
output glue. The first role uses the actual source LO/detour entrance patch. -/
theorem guide_edge_other (S : System 3 Label) (s : State) (b : Bool)
    (base : Finset (Position 3))
    (hlo : pos 7 1 0 ∈ base)
    (hdet : hasTail s || isTrigger s b = true → pos 8 1 (-1) ∈ base)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (d : Direction 3) (hd : d ≠ toward (thisPoint i) (nextPoint i)) :
    nbr (guideCell s b i).1 d ∈
      prefixOccupied base (guideCell s b) i.val ∨
    indexedIncoming S (canonicalIndex S.tileSet) (guideCell s b i).2 d = ∅ := by
  by_cases hz : i = 0
  · subst i
    have hout : toward (thisPoint 0) (nextPoint 0) = xp := by decide
    have hin : toward (thisPoint 0) (prevPoint 0) = xm := by decide
    by_cases hx : d = xm
    · left
      have hp : nbr (guideCell s b 0).1 xm = pos 7 1 0 := by
        change nbr (pos 8 1 0) xm = pos 7 1 0
        decide
      rw [hx,hp]
      exact Finset.mem_union_left _ hlo
    · by_cases hz : d = zm
      · by_cases ha : hasTail s || isTrigger s b = true
        · left
          have hp : nbr (guideCell s b 0).1 zm = pos 8 1 (-1) := by
            change nbr (pos 8 1 0) zm = pos 8 1 (-1)
            decide
          rw [hz,hp]
          exact Finset.mem_union_left _ (hdet ha)
        · right
          have hb : (guideCell s b 0).2 d = none := by
            rw [hz, (guide_inputs s b).2]
            have ht : hasTail s = false := by
              cases h : hasTail s <;> simp [h] at ha ⊢
            have hr : isTrigger s b = false := by
              cases h : isTrigger s b <;> simp [ht,h] at ha ⊢
            simp [ht,hr]
          simp [indexedIncoming,hb]
      · right
        have hb : (guideCell s b 0).2 d = none := by
          have hxp : d ≠ xp := by simpa only [hout] using hd
          have hpos0 : pos (thisPoint 0).1 (thisPoint 0).2.1
              (thisPoint 0).2.2 = pos 8 1 0 := by decide
          rcases d with ⟨a,sgn⟩
          fin_cases a <;> cases sgn <;>
            simp_all [guideCell,Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
              firstGuideTile,guideTile,hpos0,hin,hout,xp,xm,yp,ym,zm,zp]
        simp [indexedIncoming,hb]
  · by_cases hin : d = toward (thisPoint i) (prevPoint i)
    · left
      simpa only [hin] using guide_predecessor_occupied s b base hlo i
    · right
      have hb : (guideCell s b i).2 d = none := by
        rw [guide_nonzero_tile s b i hz]
        simp [guideTile,hin,hd]
      simp [indexedIncoming,hb]

/-- Every indexed interior guide move is a real local step in the complete
odd station stock, given the source cut's LO/detour occupancy and freshness. -/
theorem guide_edge_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hbase : ∀ i : Fin 63, (guideCell s b i).1 ∉ base)
    (hlo : pos 7 1 0 ∈ base)
    (hdet : hasTail s || isTrigger s b = true → pos 8 1 (-1) ∈ base)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (hstrength : 0 < S.glue.strength
      (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied base (guideCell s b) i.val)
      ⟨guideCell s b i, toward (thisPoint i) (nextPoint i),
        guideCell s b ⟨i.val + 1,hi⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (guide_indexed_geometry i.val hi).1
  · have hf := guide_prefix_fresh s b base hbase ⟨i.val+1,hi⟩
    rw [prefixOccupied_succ _ _ i.val i.isLt] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (guideCell s b i).2 _ = _
    have ho := guide_interior_output s b i hi
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        ((toward (thisPoint i) (nextPoint i)).opposite,
          some (.guide true (step s b).2 (.edge ⟨i.val,by omega⟩))) =
      Tile.Construction.Prefix.OddFamily.stationFamily.fibre
        (toward (thisPoint i) (nextPoint i)).opposite
        (some (.guide true (step s b).2 (.edge ⟨i.val,by omega⟩))) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hlookup]
    exact guide_edge_fibre s b i hi
  · intro d hd
    exact guide_edge_other S s b base hlo hdet i hi d hd

/-- The complete 63-role indexed guide interior follows from its source
fibre and occupied-prefix proofs, independently of the exit fork. -/
theorem guide_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hbase : ∀ i : Fin 63, (guideCell s b i).1 ∉ base)
    (hlo : pos 7 1 0 ∈ base)
    (hdet : hasTail s || isTrigger s b = true → pos 8 1 (-1) ∈ base)
    (hstrength : ∀ i : Fin 63, (hi : i.val + 1 < 63) →
      0 < S.glue.strength
        (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) :
    RouteOK S (canonicalIndex S.tileSet) base
      (List.ofFn (guideCell s b)) := by
  let occupied := prefixOccupied base (guideCell s b)
  have hstep : ∀ j (hj : j+1<63), ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied j)
        ⟨guideCell s b ⟨j,by omega⟩,out,
          guideCell s b ⟨j+1,hj⟩⟩ := by
    intro j hj
    exact ⟨toward (thisPoint ⟨j,by omega⟩)
      (nextPoint ⟨j,by omega⟩),
      guide_edge_localStep S hstock s b base hbase hlo hdet
        ⟨j,by omega⟩ hj (hstrength ⟨j,by omega⟩ hj)⟩
  have hoccupied : ∀ j (hj : j<63), occupied (j+1) =
      insert (guideCell s b ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    exact prefixOccupied_succ _ _ j hj
  have hr := Tile.Construction.Prefix.StoreSchedule.route_ofFn S (canonicalIndex S.tileSet) 63
    (guideCell s b) occupied hstep hoccupied
  simpa only [occupied,prefixOccupied_zero] using hr

private def BeforeGuide (q : Position 3) : Prop :=
  q 0 ≤ 4 ∨ q = pos 31 1 1 ∨ q = pos 31 2 0

private theorem beforeGuide_fold {α : Type} (xs : List α)
    (f : α → Position 3) (base : Finset (Position 3))
    (hb : ∀ q ∈ base, BeforeGuide q)
    (hf : ∀ a, BeforeGuide (f a)) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) base,
      BeforeGuide q := by
  induction xs generalizing base with
  | nil => exact hb
  | cons a xs ih =>
    exact ih _ (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hf a
      · exact hb q hq)

private theorem reader_initial_before (b final : Bool) :
    ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,
      BeforeGuide q := by
  cases b <;> cases final <;> intro q h <;>
    simp only [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,
      Finset.mem_insert, Finset.mem_singleton] at h <;>
    rcases h with h | h | h <;> subst q <;>
    simp [BeforeGuide,pos]

private theorem reader_pos_before (b : Bool) (r : Role) :
    BeforeGuide (readerPos b r) := by
  unfold BeforeGuide
  cases b <;> cases r <;> decide

private theorem store_initial_pos_before (b : Bool)
    (r : StoreInitialRole) : BeforeGuide (initialPos b r) := by
  unfold BeforeGuide
  cases b <;> cases r <;> decide

private theorem north_pos_before (b : Bool) (j : Nat) :
    BeforeGuide (northPos b j) := by
  left
  simp [northPos,storeX,pos]

private theorem terminal_pos_before (w : Bool) (r : StoreTerminalRole) :
    BeforeGuide (terminalPos w r) := by
  unfold BeforeGuide
  cases w <;> cases r <;> decide

private theorem double_pos_before (w : Bool) (i : Fin 30) :
    BeforeGuide (doublePos w i) := by
  left
  have h : ∀ j : Fin 30, doublePos w j 0 ≤ 4 := by
    cases w <;> decide
  exact h i

private theorem beforeGuide_insert (base : Finset (Position 3))
    (p : Position 3) (hb : ∀ q ∈ base, BeforeGuide q)
    (hp : BeforeGuide p) : ∀ q ∈ insert p base, BeforeGuide q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact hb q hq

private theorem beforeGuide_union (a b : Finset (Position 3))
    (ha : ∀ q ∈ a, BeforeGuide q)
    (hb : ∀ q ∈ b, BeforeGuide q) :
    ∀ q ∈ a ∪ b, BeforeGuide q := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact ha q hq
  · exact hb q hq

private theorem reader_occupied_before (b final : Bool)
    (k : Tile.Construction.Prefix.ReaderSchedule.Edge) :
    ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final k,
      BeforeGuide q := by
  unfold Tile.Construction.Prefix.ReaderSchedule.occupied
  rw [List.foldl_map]
  exact beforeGuide_fold _ _ _ (reader_initial_before b final)
    (reader_pos_before b)

private theorem entry_before (b final : Bool) :
    ∀ q ∈ entryOccupied b final, BeforeGuide q := by
  unfold entryOccupied
  exact beforeGuide_insert _ _ (reader_occupied_before b final .back)
    (reader_pos_before b .branchBack)

private theorem north_base_before (b final : Bool) :
    ∀ q ∈ northBaseOccupied b final, BeforeGuide q := by
  unfold northBaseOccupied
  apply beforeGuide_fold
  · exact beforeGuide_insert _ _
      (entry_before b final) (reader_pos_before b .branchLow)
  · exact store_initial_pos_before b

private theorem north_occupied_before (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n, BeforeGuide q := by
  unfold northOccupied
  apply beforeGuide_union _ _ (north_base_before b final)
  intro q hq
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  exact north_pos_before b j

private theorem terminal_base_before (b final w : Bool) :
    ∀ q ∈ terminalBaseOccupied b final w, BeforeGuide q := by
  unfold terminalBaseOccupied
  apply beforeGuide_insert _ _ (north_occupied_before b final _)
  left
  simp [storeX,pos]

private theorem terminal_occupied_before (b final w : Bool)
    (k : TerminalBodyRole) :
    ∀ q ∈ terminalOccupied b final w k, BeforeGuide q := by
  unfold terminalOccupied
  exact beforeGuide_fold _ _ _ (terminal_base_before b final w)
    (terminal_pos_before w)

private theorem exit_before (b final w : Bool) :
    ∀ q ∈ exitOccupied b final w, BeforeGuide q := by
  unfold exitOccupied
  exact beforeGuide_insert _ _ (terminal_occupied_before b final w .returnPort)
    (terminal_pos_before w .eastDrop)

private theorem double_base_before (b final w : Bool) :
    ∀ q ∈ doubleBase b final w, BeforeGuide q := by
  unfold doubleBase
  exact beforeGuide_insert _ _ (exit_before b final w)
    (terminal_pos_before w .returnPort)

private theorem double_occupied_before (b final w : Bool) (n : Nat) :
    ∀ q ∈ doubleOccupied b final w n, BeforeGuide q := by
  unfold doubleOccupied
  apply beforeGuide_union _ _ (double_base_before b final w)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  exact double_pos_before w i

private theorem guide_point_mem (i : Fin 63) :
    thisPoint i ∈ guidePoints.drop 1 := by
  have hi : i.val < (guidePoints.drop 1).length := by
    simp only [List.length_drop,guide_length]
    omega
  have he : (guidePoints.drop 1)[i.val]'hi = thisPoint i := by
    simp [thisPoint,sourcePoint]
  rw [←he]
  exact List.getElem_mem hi

private theorem point_of_pos_eq {q r : Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

private theorem guide_not_before (i : Fin 63) :
    ¬ BeforeGuide (pos (thisPoint i).1 (thisPoint i).2.1
        (thisPoint i).2.2) := by
  have hm := guide_point_mem i
  have hx := (guide_bounds _ hm).1
  have ha := guide_avoids_blockers _ hm
  intro hb
  rcases hb with hb | hb | hb
  · change (thisPoint i).1 ≤ 4 at hb
    omega
  · exact ha.1 (point_of_pos_eq hb)
  · exact ha.2 (point_of_pos_eq hb)

/-- The actual post-LO source cut is disjoint from every guide role: the
store/double prefix lies west apart from its two named blockers, and the
native return has x at most seven. -/
theorem guide_postLo_fresh (b final w tail : Bool) (i : Fin 63) :
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 ∉
      postLoOccupied b final w tail := by
  intro hm
  simp only [postLoOccupied,Tile.Construction.Prefix.ReturnOrder.occupied,
    Finset.mem_union] at hm
  rcases hm with hm | hm
  · have hb : BeforeGuide
        (pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2) := by
      split_ifs at hm
      · exact double_occupied_before b final w 30 _ hm
      · exact double_base_before b final w _ hm
    exact guide_not_before i hb
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    have hx := (Tile.Construction.Prefix.ReturnOrder.point_bounds w j).2.1
    have hg := (guide_bounds _ (guide_point_mem i)).1
    have he0 := congrFun he 0
    change Tile.Construction.Prefix.ReturnOrder.point w j 0 = (thisPoint i).1 at he0
    omega

/-- The actual post-LO occupied prefix stays west of the guide/fork, apart
from its two explicit exit blockers. -/
theorem postLo_occupied_bound (b final w tail : Bool)
    (q : Position 3) (hq : q ∈ postLoOccupied b final w tail) :
    q 0 ≤ 7 ∨ q = pos 31 1 1 ∨ q = pos 31 2 0 := by
  simp only [postLoOccupied,Tile.Construction.Prefix.ReturnOrder.occupied,
    Finset.mem_union] at hq
  rcases hq with hq | hq
  · have hb : BeforeGuide q := by
      split_ifs at hq
      · exact double_occupied_before b final w 30 q hq
      · exact double_base_before b final w q hq
    rcases hb with hb | hb | hb
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact Or.inl (Tile.Construction.Prefix.ReturnOrder.point_bounds w j).2.1

private theorem guide_marker_fresh (s : State) (b : Bool)
    (i : Fin 63) (n : Nat) :
    (guideCell s b i).1 ∉
      (Finset.univ.filter (fun j : Fin 90 => j.val < n)).image
        (fun j => (markerCell s b j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := Tile.Construction.Prefix.PathGeometry.marker_z_neg (markerPoint j)
    (List.getElem_mem _)
  have hg := (guide_bounds _ (guide_point_mem i)).2
  have he2 := congrFun he 2
  change (markerPoint j).2.2 = (thisPoint i).2.2 at he2
  omega

private theorem guide_backwrite_fresh (s : State) (b : Bool)
    (i : Fin 63) (n : Nat) :
    (guideCell s b i).1 ∉
      (Finset.univ.filter (fun j : Fin 534 => j.val < n)).image
        (fun j => (backwriteCell j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := Tile.Construction.Prefix.PathGeometry.backwrite_z_neg
    (Tile.Construction.Prefix.Backwrite.backwritePoint j) (List.getElem_mem _)
  have hg := (guide_bounds _ (guide_point_mem i)).2
  have he2 := congrFun he 2
  change (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.2 =
    (thisPoint i).2.2 at he2
  omega

/-- Exactly the post-LO occupied source prefix plus the detour roles that
precede guide role zero in the actual odd station order. -/
def guideBase (s : State) (b final : Bool) : Finset (Position 3) :=
  let loBase := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 (hasTail s))
  let markerBase := if hasTail s then
    prefixOccupied loBase (markerCell s b) 90 else loBase
  if isTrigger s b then
    prefixOccupied markerBase backwriteCell 534 else markerBase

private theorem guide_loBase_fresh (s : State) (b final : Bool)
    (i : Fin 63) :
    (guideCell s b i).1 ∉ insert (pos 7 1 0)
      (postLoOccupied b final (step s b).1 (hasTail s)) := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have hx := (guide_bounds _ (guide_point_mem i)).1
    have he0 := congrFun he 0
    change (thisPoint i).1 = (7 : Int) at he0
    omega
  · exact guide_postLo_fresh b final (step s b).1 (hasTail s) i hm

private theorem guide_marker_extend_fresh (s : State) (b : Bool)
    (i : Fin 63) (base : Finset (Position 3))
    (hb : (guideCell s b i).1 ∉ base) :
    (guideCell s b i).1 ∉
      prefixOccupied base (markerCell s b) 90 := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact hb hm
  · exact guide_marker_fresh s b i 90 hm

private theorem guide_backwrite_extend_fresh (s : State) (b : Bool)
    (i : Fin 63) (base : Finset (Position 3))
    (hb : (guideCell s b i).1 ∉ base) :
    (guideCell s b i).1 ∉
      prefixOccupied base backwriteCell 534 := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact hb hm
  · exact guide_backwrite_fresh s b i 534 hm

theorem guideBase_fresh (s : State) (b final : Bool) (i : Fin 63) :
    (guideCell s b i).1 ∉ guideBase s b final := by
  by_cases ht : hasTail s = true
  · have h0 : (guideCell s b i).1 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true) := by
      simpa only [ht] using guide_loBase_fresh s b final i
    have h1 := guide_marker_extend_fresh s b i _ h0
    by_cases hr : isTrigger s b = true
    · have h2 := guide_backwrite_extend_fresh s b i _ h1
      simpa [guideBase,ht,hr] using h2
    · simpa [guideBase,ht,hr] using h1
  · have h0 : (guideCell s b i).1 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false) := by
      simpa only [ht] using guide_loBase_fresh s b final i
    by_cases hr : isTrigger s b = true
    · have h1 := guide_backwrite_extend_fresh s b i _ h0
      simpa [guideBase,ht,hr] using h1
    · simpa [guideBase,ht,hr] using h0

theorem guideBase_lo_mem (s : State) (b final : Bool) :
    pos 7 1 0 ∈ guideBase s b final := by
  by_cases ht : hasTail s = true <;>
    by_cases hr : isTrigger s b = true <;>
    simp [guideBase,prefixOccupied,ht,hr]

private theorem marker_last_position (s : State) (b : Bool) :
    (markerCell s b 89).1 = pos 8 1 (-1) := by
  change pos (markerPoint 89).1 (markerPoint 89).2.1
    (markerPoint 89).2.2 = pos 8 1 (-1)
  decide

set_option backward.isDefEq.respectTransparency false in
private theorem backwrite_last_position :
    (backwriteCell 533).1 = pos 8 1 (-1) := by
  have hp : Tile.Construction.Prefix.Backwrite.backwritePoint 533 = (8,1,-1) := by
    unfold Tile.Construction.Prefix.Backwrite.backwritePoint
        Tile.Construction.Prefix.Backwrite.backwritePoints
    simp only [List.getElem_append,List.length_append,
      Tile.Construction.Prefix.Backwrite.part0_length,
          Tile.Construction.Prefix.Backwrite.part1_length,
      Tile.Construction.Prefix.Backwrite.part2_length,
          Tile.Construction.Prefix.Backwrite.part3_length,
      Tile.Construction.Prefix.Backwrite.part4_length,
          Tile.Construction.Prefix.Backwrite.part5_length,
      Tile.Construction.Prefix.Backwrite.part6_length,
          Tile.Construction.Prefix.Backwrite.part7_length]
    decide
  simp [backwriteCell,hp]

private theorem marker_last_mem (s : State) (b : Bool)
    (base : Finset (Position 3)) :
    pos 8 1 (-1) ∈ prefixOccupied base (markerCell s b) 90 := by
  rw [←marker_last_position s b]
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(89 : Fin 90),?_,rfl⟩
  simp [Finset.mem_filter]

private theorem backwrite_last_mem (base : Finset (Position 3)) :
    pos 8 1 (-1) ∈ prefixOccupied base backwriteCell 534 := by
  rw [←backwrite_last_position]
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(533 : Fin 534),?_,rfl⟩
  simp [Finset.mem_filter]

theorem guideBase_detour_mem (s : State) (b final : Bool)
    (ha : hasTail s || isTrigger s b = true) :
    pos 8 1 (-1) ∈ guideBase s b final := by
  by_cases ht : hasTail s = true
  · by_cases hr : isTrigger s b = true
    · simp only [guideBase,ht,hr,ite_true]
      apply Finset.mem_union_left
      exact marker_last_mem s b _
    · simpa [guideBase,ht,hr] using
        marker_last_mem s b
          (insert (pos 7 1 0)
            (postLoOccupied b final (step s b).1 true))
  · have hr : isTrigger s b = true := by
      cases h : isTrigger s b <;> simp [ht,h] at ha ⊢
    simpa [guideBase,ht,hr] using
      backwrite_last_mem
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))

/-- The real odd source prefix, including any marker or BACKWRITE detour,
discharges every guide-route occupancy premise. -/
theorem source_guide_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ i : Fin 63, (hi : i.val + 1 < 63) →
      0 < S.glue.strength
        (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) :
    RouteOK S (canonicalIndex S.tileSet) (guideBase s b final)
      (List.ofFn (guideCell s b)) :=
  guide_routeOK S hstock s b (guideBase s b final)
    (guideBase_fresh s b final) (guideBase_lo_mem s b final)
    (guideBase_detour_mem s b final) hstrength

#print axioms source_guide_routeOK

#print axioms guide_edge_fibre
#print axioms guide_edge_other
#print axioms guide_edge_localStep
#print axioms guide_routeOK

#print axioms guidePoints_drop_one_chain
#print axioms guide_indexed_geometry
#print axioms guide_interior_output
#print axioms guide_interior_input

end Tile.Construction.Prefix.GuideInterior
