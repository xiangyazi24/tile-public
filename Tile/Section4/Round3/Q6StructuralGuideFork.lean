/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralGuideInterior

@[expose] public section


/-! The terminal guide-to-fork edge in the original odd station source. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralGuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Q6StructuralGuide Q6StructuralGuideInterior
open Q6StructuralNativeReturn (Pt toward)
open Q6StructuralPathGeometry
open Q6StructuralState Q6StructuralTransition Q6StructuralPostLoRoute
open Q6StructuralReader Q6StructuralStation
open Q6StructuralStore Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralTail Q6StructuralOddCoverage
open Q6StructuralStoreRoute Q6StructuralReturnPath
open Q6StructuralResetReceivers
open Q6StructuralOddContinuation
open Q6StructuralReaderSchedule Q6StructuralStoreSchedule
open Q6StructuralDoubleComposition
open Q6StructuralStoreExit Q6StructuralDoubleSchedule Q6StructuralReturnOrder

def guideForkKey : Label → Option Unit
  | .guide true _ .fork => some ()
  | _ => none

def NoGuideFork (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind guideForkKey = none

private theorem wrap_noGuideFork (s : State) (t : PhysicalTile 3 Label)
    (h : NoGuideFork t) : NoGuideFork (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht, guideForkKey]
  · exact h d

private theorem rawReader_noGuideFork (s : State) (b : Bool) (r : Role) :
    NoGuideFork (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem reader_noGuideFork (s : State) (b : Bool) (r : Role) :
    NoGuideFork (readerTile true s b r) := by
  intro d
  have hr := rawReader_noGuideFork s b r d
  unfold readerTile
  split_ifs <;> first | exact hr | rfl | simpa [guideForkKey] using hr

private theorem rawStore_noGuideFork (s : State) (b : Bool)
    (a : StoreAtom (s,b)) : NoGuideFork (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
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

private theorem shiftedStore_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideFork t) :
    NoGuideFork (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

private theorem nativeStore_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideFork t) :
    NoGuideFork (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noGuideFork s t h d

private theorem store_source_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoGuideFork (nativeStoreTile true s b q t) := by
  apply nativeStore_noGuideFork
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoGuideFork t0 := by simpa only [ha] using rawStore_noGuideFork s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noGuideFork s b q0 t0 ht
  · cases hm
    exact shiftedStore_noGuideFork s b q0 t0 ht

private theorem double_noGuideFork (s : State) (b : Bool) (i : Fin 30) :
    NoGuideFork (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

private theorem return_path_noGuideFork (s : State) (b : Bool)
    (i : PathIndex s b) : NoGuideFork (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturn_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideFork t) :
    NoGuideFork (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noGuideFork s t h d

private theorem return_source_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoGuideFork (nativeReturnTile true s b q t) := by
  apply nativeReturn_noGuideFork
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noGuideFork s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noGuideFork s b i

private theorem lo_noGuideFork (s : State) (b : Bool) :
    NoGuideFork (loCell s b).2 := by
  intro d
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,northShift,
      sourceStoreY,wrapNative,tile2,hw,ht,hb,guideForkKey,
      xp,xm,yp,ym,zm,zp,pos]

private theorem native_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) : NoGuideFork t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noGuideFork s b r
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noGuideFork s b q0 t0 hm
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noGuideFork s b i
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noGuideFork s b q0 t0 hm
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noGuideFork s b

private theorem marker_noGuideFork (next : State) (i : Fin 90) :
    NoGuideFork (markerTile true next i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

private theorem backwrite_noGuideFork (i : Fin 534) :
    NoGuideFork (Q6StructuralBackwrite.backwriteTile i) := by
  intro d
  unfold Q6StructuralBackwrite.backwriteTile Q6StructuralBackwrite.incoming
    Q6StructuralBackwrite.outgoing
  split_ifs <;> rfl

private theorem guide_not_fork_xm (s : State) (b : Bool) (i : Fin 63)
    (next : State) :
    (guideCell s b i).2 xm ≠
      some (.guide true next .fork) := by
  by_cases hz : i = 0
  · subst i
    rw [(guide_inputs s b).1]
    split_ifs <;> simp
  · have hp : pos (thisPoint i).1 (thisPoint i).2.1
        (thisPoint i).2.2 ≠ pos 8 1 0 := by
      intro h
      have hall : ∀ j : Fin 63,
          pos (thisPoint j).1 (thisPoint j).2.1 (thisPoint j).2.2 =
            pos 8 1 0 → j = 0 := by decide
      exact hz (hall i h)
    have hraw : (guideCell s b i).2 =
        guideTile true (step s b).2 i := by
      simp [guideCell,patchedGuideRoleTile,firstGuideTile,hp]
    rw [hraw]
    unfold guideTile
    split_ifs with hin hout
    · have hi : i.val ≠ 0 := fun h => hz (Fin.ext h)
      simp [Q6StructuralGuide.incoming,hi]
    · by_cases hi : i.val + 1 < 63
      · simp [Q6StructuralGuide.outgoing,hi]
      · have hlast : i = 62 := Fin.ext (by omega)
        subst i
        have hface : toward (thisPoint (62 : Fin 63))
            (nextPoint (62 : Fin 63)) = xp := by decide
        simp [hface,xm,xp] at hout
    · simp

/-- A fork input on xm in the complete odd station stock comes from the
source fork constructor. -/
theorem station_fork_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Q6StructuralOddFamily.stationFamily.stock)
    (next : State)
    (h : t xm = some (.guide true next .fork)) :
    ∃ s b, t = forkTile true s b := by
  have hn : (t xm).bind guideForkKey ≠ none := by
    simpa [h,guideForkKey]
  obtain ⟨s,b,q,ht⟩ :=
    (Q6StructuralOddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noGuideFork s b q t ht xm))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (marker_noGuideFork (step s b).2 i xm))
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (backwrite_noGuideFork i xm))
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact False.elim (guide_not_fork_xm s b i next h)
  · have he := List.mem_singleton.mp ht
    cases he
    exact ⟨s,b,rfl⟩

def forkCell (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  (pos 31 1 0, forkTile true s b)

private theorem fork_mem (s : State) (b : Bool) :
    (forkCell s b).2 ∈ Q6StructuralOddFamily.stationFamily.stock := by
  apply (Q6StructuralOddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,pos 31 1 0,?_⟩
  unfold stationPiece
  apply List.mem_append_right
  exact List.mem_cons_self

theorem fork_fibre (s : State) (b : Bool) :
    Q6StructuralOddFamily.stationFamily.fibre xm
      (some (.guide true (step s b).2 .fork)) =
      {(forkCell s b).2} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨s',b',rfl⟩ := station_fork_source t ht (step s b).2 hface
    rw [fork_guide_bond] at hface
    have hn : (step s' b').2 = (step s b).2 :=
      (Label.guide.inj (Option.some.inj hface)).2.1
    have he : forkTile true s' b' = forkTile true s b := by
      simp [forkTile,hn]
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨fork_mem s b,fork_guide_bond true s b⟩

theorem terminal_guide_geometry :
    thisPoint (62 : Fin 63) = (30,1,0) ∧
    nextPoint (62 : Fin 63) = (31,1,0) ∧
    toward (thisPoint (62 : Fin 63))
      (nextPoint (62 : Fin 63)) = xp := by decide

theorem terminal_guide_output (s : State) (b : Bool) :
    (guideCell s b 62).2 xp =
      some (.guide true (step s b).2 .fork) := by
  have hraw : (guideCell s b 62).2 =
      guideTile true (step s b).2 62 := by
    have hp : pos (thisPoint (62 : Fin 63)).1
        (thisPoint (62 : Fin 63)).2.1
        (thisPoint (62 : Fin 63)).2.2 ≠ pos 8 1 0 := by
      simp [terminal_guide_geometry.1,pos]
    simp [guideCell,patchedGuideRoleTile,firstGuideTile,hp]
  rw [hraw]
  have hi : toward (thisPoint (62 : Fin 63))
      (prevPoint (62 : Fin 63)) ≠ xp := by decide
  simp [guideTile,terminal_guide_geometry.2.2,hi.symm,
    Q6StructuralGuide.outgoing]

private theorem fork_postLo_fresh (b final w tail : Bool) :
    pos 31 1 0 ∉ postLoOccupied b final w tail := by
  intro hm
  rcases postLo_occupied_bound b final w tail _ hm with hm | hm | hm
  · norm_num [pos] at hm
  · exact (by decide : pos 31 1 0 ≠ pos 31 1 1) hm
  · exact (by decide : pos 31 1 0 ≠ pos 31 2 0) hm

private theorem fork_marker_fresh (s : State) (b : Bool) :
    pos 31 1 0 ∉
      (Finset.univ.filter (fun j : Fin 90 => j.val < 90)).image
        (fun j => (markerCell s b j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := marker_z_neg (markerPoint j) (List.getElem_mem _)
  have he2 := congrFun he 2
  change (markerPoint j).2.2 = (0 : Int) at he2
  omega

private theorem fork_backwrite_fresh :
    pos 31 1 0 ∉
      (Finset.univ.filter (fun j : Fin 534 => j.val < 534)).image
        (fun j => (backwriteCell j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := backwrite_z_neg
    (Q6StructuralBackwrite.backwritePoint j) (List.getElem_mem _)
  have he2 := congrFun he 2
  change (Q6StructuralBackwrite.backwritePoint j).2.2 = (0 : Int) at he2
  omega

theorem forkBase_fresh (s : State) (b final : Bool) :
    (forkCell s b).1 ∉ guideBase s b final := by
  change pos 31 1 0 ∉ guideBase s b final
  have hbase : pos 31 1 0 ∉ insert (pos 7 1 0)
      (postLoOccupied b final (step s b).1 (hasTail s)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact (by decide : pos 31 1 0 ≠ pos 7 1 0) hm
    · exact fork_postLo_fresh b final (step s b).1 (hasTail s) hm
  by_cases ht : hasTail s = true
  · have h0 : pos 31 1 0 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true) := by
      simpa only [ht] using hbase
    have hm : pos 31 1 0 ∉
        prefixOccupied
          (insert (pos 7 1 0)
            (postLoOccupied b final (step s b).1 true))
          (markerCell s b) 90 := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact h0 h
      · exact fork_marker_fresh s b h
    by_cases hr : isTrigger s b = true
    · simp only [guideBase,ht,hr,ite_true]
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hm h
      · exact fork_backwrite_fresh h
    · simpa [guideBase,ht,hr] using hm
  · have h0 : pos 31 1 0 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false) := by
      simpa only [ht] using hbase
    by_cases hr : isTrigger s b = true
    · simp only [guideBase,ht,hr,ite_false,ite_true]
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact h0 h
      · exact fork_backwrite_fresh h
    · simpa [guideBase,ht,hr] using h0

private theorem fork_not_guide_position (s : State) (b : Bool)
    (i : Fin 63) :
    (forkCell s b).1 ≠ (guideCell s b i).1 := by
  intro he
  have hp : thisPoint i = (31,1,0) := by
    apply Prod.ext
    · simpa [forkCell,guideCell,pos] using (congrFun he 0).symm
    · apply Prod.ext
      · simpa [forkCell,guideCell,pos] using (congrFun he 1).symm
      · simpa [forkCell,guideCell,pos] using (congrFun he 2).symm
  have hnodup := guidePoints_drop_one_nodup
  have hi : i.val < (guidePoints.drop 1).length := by
    simp [guide_length]
    omega
  have hf : 63 < (guidePoints.drop 1).length := by
    simp [guide_length]
  have hleft : (guidePoints.drop 1)[i.val]'hi = thisPoint i := by
    simp [thisPoint,sourcePoint]
  have hright : (guidePoints.drop 1)[63]'hf = (31,1,0) := by
    change guidePoints[64]'(by decide) = (31,1,0)
    decide
  have hsame : (guidePoints.drop 1)[i.val]'hi =
      (guidePoints.drop 1)[63]'hf := hleft.trans (hp.trans hright.symm)
  have hidx := hnodup.getElem_inj_iff.mp hsame
  omega

theorem fork_guide_prefix_fresh (s : State) (b final : Bool) :
    (forkCell s b).1 ∉
      prefixOccupied (guideBase s b final) (guideCell s b) 63 := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact forkBase_fresh s b final hm
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    exact fork_not_guide_position s b i he.symm

private theorem terminal_guide_other (S : System 3 Label)
    (s : State) (b final : Bool)
    (d : Direction 3) (hd : d ≠ xp) :
    nbr (guideCell s b 62).1 d ∈
      prefixOccupied (guideBase s b final) (guideCell s b) 62 ∨
    indexedIncoming S (canonicalIndex S.tileSet)
      (guideCell s b 62).2 d = ∅ := by
  by_cases hm : d = xm
  · left
    have hpos : nbr (guideCell s b 62).1 xm =
        (guideCell s b 61).1 := by
      change nbr (pos 30 1 0) xm =
        pos (thisPoint (61 : Fin 63)).1
          (thisPoint (61 : Fin 63)).2.1
          (thisPoint (61 : Fin 63)).2.2
      have h61 : thisPoint (61 : Fin 63) = (29,1,0) := by decide
      rw [h61]
      decide
    rw [hm,hpos]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨(61 : Fin 63),?_,rfl⟩
    simp [Finset.mem_filter]
  · right
    have hraw : (guideCell s b 62).2 =
        guideTile true (step s b).2 62 := by
      have hp : pos (thisPoint (62 : Fin 63)).1
          (thisPoint (62 : Fin 63)).2.1
          (thisPoint (62 : Fin 63)).2.2 ≠ pos 8 1 0 := by
        simp [terminal_guide_geometry.1,pos]
      simp [guideCell,patchedGuideRoleTile,firstGuideTile,hp]
    have hin : toward (thisPoint (62 : Fin 63))
        (prevPoint (62 : Fin 63)) = xm := by decide
    have hout := terminal_guide_geometry.2.2
    have hnone : (guideCell s b 62).2 d = none := by
      rw [hraw]
      simp [guideTile,hin,hout,hm,hd]
    simp [indexedIncoming,hnone]

/-- The terminal guide has exactly the source fork as its receiver, and the
fork position is fresh after the actual post-LO/detour/guide prefix. -/
theorem terminal_guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : 0 < S.glue.strength
      (.guide true (step s b).2 .fork)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (guideBase s b final) (guideCell s b) 62)
      ⟨guideCell s b 62,xp,forkCell s b⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 30 1 0) xp = pos 31 1 0
    decide
  · have hf := fork_guide_prefix_fresh s b final
    rw [prefixOccupied_succ _ _ 62 (by decide : 62 < 63)] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (guideCell s b 62).2 xp = _
    have ho := terminal_guide_output s b
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        (xm,some (.guide true (step s b).2 .fork)) =
      Q6StructuralOddFamily.stationFamily.fibre xm
        (some (.guide true (step s b).2 .fork)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Family.mem_fibre,hstock]
    simpa [xp,xm,Direction.opposite,AxisSign.opposite] using
      hlookup.trans (fork_fibre s b)
  · intro d hd
    exact terminal_guide_other S s b final d hd

/-- All 63 guide cells and their actual fork form one checked source route
after the post-LO and optional detour prefix. -/
theorem source_guide_fork_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet) (guideBase s b final)
      (List.ofFn (guideCell s b) ++ [forkCell s b]) := by
  have hr : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied (guideBase s b final) (guideCell s b) 0)
      (List.ofFn (guideCell s b) ++ [forkCell s b]) := by
    apply Q6StructuralStoreComposition.route_extend_ofFn S
      (canonicalIndex S.tileSet) 63 (by decide) (guideCell s b)
      (prefixOccupied (guideBase s b final) (guideCell s b))
      (forkCell s b) []
    · intro j hj
      exact prefixOccupied_succ _ _ j hj
    · simpa only [prefixOccupied_zero] using
        source_guide_routeOK S hstock s b final
          (fun i hi => hstrength _)
    · intro i hi
      have he : i = 62 := Fin.ext (by omega)
      subst i
      exact ⟨xp,terminal_guide_localStep S hstock s b final
        (hstrength _)⟩
    · trivial
  simpa only [prefixOccupied_zero] using hr

def backwritePrefix (n : Nat) (hn : n ≤ 534) :
    List (Position 3 × PhysicalTile 3 Label) :=
  List.ofFn (fun i : Fin n => backwriteCell ⟨i.val,by omega⟩)

/-- Every initial portion of BACKWRITE follows the source-indexed edge and
occupied-prefix recurrence. The length stays abstract during induction. -/
theorem backwrite_prefix_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (n : Nat) (hn : n ≤ 534) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false))
      (backwritePrefix n hn) := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)
  let occupied := prefixOccupied base backwriteCell
  let move : Fin n → Position 3 × PhysicalTile 3 Label :=
    fun i => backwriteCell ⟨i.val,by omega⟩
  have hstep : ∀ j (hj : j + 1 < n), ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied j)
        ⟨move ⟨j,by omega⟩,out,move ⟨j+1,hj⟩⟩ := by
    intro j hj
    have hj' : j < 533 := by omega
    exact ⟨toward (Q6StructuralBackwrite.backwritePoint ⟨j,by omega⟩)
      (Q6StructuralBackwrite.successor ⟨j,by omega⟩),
      Q6StructuralOddContinuation.backwrite_edge_localStep S hstock s b final
        hs ⟨j,hj'⟩ (hstrength _)⟩
  have hoccupied : ∀ j (hj : j < n), occupied (j+1) =
      insert (move ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    exact prefixOccupied_succ _ _ j (by omega)
  have hr : RouteOK S (canonicalIndex S.tileSet) (occupied 0)
      (List.ofFn move) := by
    exact Q6StructuralStoreSchedule.route_ofFn S (canonicalIndex S.tileSet)
      n move occupied hstep hoccupied
  simpa only [occupied,prefixOccupied_zero,base,backwritePrefix,move] using hr

/-- A bounded source segment is indexed by its global BACKWRITE ordinal;
only its endpoint arithmetic is specialized when composing eight segments. -/
def backwriteSegment (lo len : Nat) (hbound : lo + len ≤ 534) :
    List (Position 3 × PhysicalTile 3 Label) :=
  List.ofFn (fun i : Fin len => backwriteCell ⟨lo + i.val,by omega⟩)

theorem backwrite_segment_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (lo len : Nat) (hbound : lo + len ≤ 534) :
    RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell lo)
      (backwriteSegment lo len hbound) := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)
  let occupied := fun j => prefixOccupied base backwriteCell (lo + j)
  let move : Fin len → Position 3 × PhysicalTile 3 Label :=
    fun i => backwriteCell ⟨lo + i.val,by omega⟩
  have hstep : ∀ j (hj : j + 1 < len), ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied j)
        ⟨move ⟨j,by omega⟩,out,move ⟨j+1,hj⟩⟩ := by
    intro j hj
    have hk : lo + j < 533 := by omega
    exact ⟨toward
      (Q6StructuralBackwrite.backwritePoint ⟨lo+j,by omega⟩)
      (Q6StructuralBackwrite.successor ⟨lo+j,by omega⟩),
      Q6StructuralOddContinuation.backwrite_edge_localStep S hstock s b final
        hs ⟨lo+j,hk⟩ (hstrength _)⟩
  have hoccupied : ∀ j (hj : j < len), occupied (j+1) =
      insert (move ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    simpa only [occupied,Nat.add_assoc] using
      prefixOccupied_succ base backwriteCell (lo+j)
        (by omega : lo+j < 534)
  have hr : RouteOK S (canonicalIndex S.tileSet) (occupied 0)
      (List.ofFn move) := by
    exact Q6StructuralStoreSchedule.route_ofFn S (canonicalIndex S.tileSet)
      len move occupied hstep hoccupied
  simpa only [occupied,base,move,backwriteSegment,Nat.add_zero] using hr

theorem backwriteSegment_append (lo m n : Nat)
    (hbound : lo + (m+n) ≤ 534) :
    backwriteSegment lo (m+n) hbound =
      backwriteSegment lo m (by omega) ++
      backwriteSegment (lo+m) n (by omega) := by
  unfold backwriteSegment
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg backwriteCell
  apply Fin.ext
  simp [Fin.natAdd,Nat.add_assoc]

theorem backwriteSegment_cons (lo n : Nat)
    (hbound : lo + (n+1) ≤ 534) :
    backwriteSegment lo (n+1) hbound =
      backwriteCell ⟨lo,by omega⟩ ::
        backwriteSegment (lo+1) n (by omega) := by
  unfold backwriteSegment
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg backwriteCell
  apply Fin.ext
  simp only [Fin.val_mk,Fin.val_succ]
  omega

/-- Prepend one bounded source segment to any certified continuation. The
single edge at the join uses its global BACKWRITE index. -/
theorem backwrite_segment_prepend (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (lo len : Nat) (hlen : 0 < len) (hbound : lo + len < 534)
    (tail : List (Position 3 × PhysicalTile 3 Label))
    (hrest : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell (lo+len))
      (backwriteCell ⟨lo+len,by omega⟩ :: tail)) :
    RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell lo)
      (backwriteSegment lo len (by omega) ++
        backwriteCell ⟨lo+len,by omega⟩ :: tail) := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)
  let occupied := fun j => prefixOccupied base backwriteCell (lo+j)
  let move : Fin len → Position 3 × PhysicalTile 3 Label :=
    fun i => backwriteCell ⟨lo+i.val,by omega⟩
  have hrec : ∀ j (hj : j < len), occupied (j+1) =
      insert (move ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    simpa only [occupied,Nat.add_assoc] using
      prefixOccupied_succ base backwriteCell (lo+j)
        (by omega : lo+j < 534)
  have hfirst : RouteOK S (canonicalIndex S.tileSet) (occupied 0)
      (List.ofFn move) := by
    simpa only [occupied,Nat.add_zero,move,backwriteSegment] using
      backwrite_segment_routeOK S hstock s b final hs hstrength
        lo len (by omega)
  have hlast : ∀ i : Fin len, i.val+1=len → ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied i.val)
        ⟨move i,out,backwriteCell ⟨lo+len,by omega⟩⟩ := by
    intro i hi
    have hk : lo+i.val < 533 := by omega
    refine ⟨toward
      (Q6StructuralBackwrite.backwritePoint ⟨lo+i.val,by omega⟩)
      (Q6StructuralBackwrite.successor ⟨lo+i.val,by omega⟩),?_⟩
    simpa only [move,occupied,hi,Nat.add_assoc] using
      Q6StructuralOddContinuation.backwrite_edge_localStep S hstock s b final
        hs ⟨lo+i.val,hk⟩ (hstrength _)
  have hr := Q6StructuralStoreComposition.route_extend_ofFn S
    (canonicalIndex S.tileSet) len hlen move occupied
    (backwriteCell ⟨lo+len,by omega⟩) tail hrec hfirst hlast hrest
  simpa only [occupied,Nat.add_zero,move,backwriteSegment] using hr

theorem backwrite_segment_join (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (lo len nextLen : Nat) (hlen : 0 < len) (hnext : 0 < nextLen)
    (hbound : lo + len + nextLen ≤ 534)
    (tail : List (Position 3 × PhysicalTile 3 Label))
    (hrest : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell (lo+len))
      (backwriteSegment (lo+len) nextLen (by omega) ++ tail)) :
    RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell lo)
      (backwriteSegment lo len (by omega) ++
        backwriteSegment (lo+len) nextLen (by omega) ++ tail) := by
  have hcons : backwriteSegment (lo+len) nextLen (by omega) =
      backwriteCell ⟨lo+len,by omega⟩ ::
        backwriteSegment (lo+len+1) (nextLen-1) (by omega) := by
    cases nextLen with
    | zero => omega
    | succ n =>
      simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel_right] using
        backwriteSegment_cons (lo+len) n (by omega)
  rw [hcons] at hrest ⊢
  simpa only [List.cons_append,List.append_assoc] using
    backwrite_segment_prepend S hstock s b final hs hstrength
      lo len hlen (by omega)
      (backwriteSegment (lo+len+1) (nextLen-1) (by omega) ++ tail) hrest

abbrev BWBase (s : State) (b final : Bool) :
    Finset (Position 3) :=
  insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)

private abbrev BWOcc (s : State) (b final : Bool) (k : Nat) :
    Finset (Position 3) := prefixOccupied (BWBase s b final) backwriteCell k

def bwStart : Nat → Nat
  | 0 => 0 | 1 => 15 | 2 => 120 | 3 => 191
  | 4 => 267 | 5 => 339 | 6 => 391 | 7 => 457
  | _ => 534

def bwLength : Nat → Nat
  | 0 => 15 | 1 => 105 | 2 => 71 | 3 => 76
  | 4 => 72 | 5 => 52 | 6 => 66 | 7 => 77
  | _ => 0

theorem bwSegment_bound (i : Nat) (hi : i < 8) :
    bwStart i + bwLength i ≤ 534 := by
  interval_cases i <;> decide

private theorem bwSegment_pos (i : Nat) (hi : i < 8) :
    0 < bwLength i := by
  interval_cases i <;> decide

private theorem bwSegment_join_index (i : Nat) (hi : i < 7) :
    bwStart i + bwLength i = bwStart (i+1) := by
  interval_cases i <;> decide

def bwSegment (i : Nat) (hi : i < 8) :
    List (Position 3 × PhysicalTile 3 Label) :=
  backwriteSegment (bwStart i) (bwLength i) (bwSegment_bound i hi)

/-- `k` terminal source segments in increasing route order; recursion adds
one earlier segment without expanding the long list. -/
def bwTail : (k : Nat) → k ≤ 8 →
    List (Position 3 × PhysicalTile 3 Label)
  | 0, _ => []
  | k+1, hk => bwSegment (7-k) (by omega) ++ bwTail k (by omega)

private theorem bwTail_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (k : Nat) (hk : k ≤ 8) :
    RouteOK S (canonicalIndex S.tileSet)
      (BWOcc s b final (bwStart (8-k))) (bwTail k hk) := by
  induction k with
  | zero =>
    simp [bwTail,RouteOK]
  | succ k ih =>
    cases k with
    | zero =>
      have h := backwrite_segment_routeOK S hstock s b final hs
        hstrength 457 77 (by decide)
      simpa [bwTail,bwSegment,bwStart,bwLength,BWOcc,BWBase]
        using h
    | succ j =>
      have hj : j < 7 := by omega
      have hprev := ih (by omega : j+1 ≤ 8)
      have hidx : bwStart (6-j) + bwLength (6-j) =
          bwStart (7-j) := by
        simpa only [show (6-j)+1=7-j by omega] using
          bwSegment_join_index (6-j) (by omega)
      have hbound : bwStart (6-j) + bwLength (6-j) +
          bwLength (7-j) ≤ 534 := by
        rw [hidx]
        exact bwSegment_bound (7-j) (by omega)
      have hrest : RouteOK S (canonicalIndex S.tileSet)
          (BWOcc s b final (bwStart (7-j)))
          (bwSegment (7-j) (by omega) ++ bwTail j (by omega)) := by
        simpa only [bwTail,show 8-(j+1)=7-j by omega] using hprev
      have hjoin := backwrite_segment_join S hstock s b final hs
        hstrength (bwStart (6-j)) (bwLength (6-j))
        (bwLength (7-j)) (bwSegment_pos (6-j) (by omega))
        (bwSegment_pos (7-j) (by omega)) hbound
        (bwTail j (by omega))
      have hresult := hjoin (by
        simpa only [BWOcc,BWBase,bwSegment,hidx] using hrest)
      simpa only [bwTail,show 8-(j+2)=6-j by omega,
        show 7-(j+1)=6-j by omega,
        BWOcc,BWBase,bwSegment,hidx,List.append_assoc] using hresult

/-- The eight source segments form the complete BACKWRITE route at the real
post-LO occupied cut. Its list equality to `backwritePiece` is separate. -/
theorem backwrite_eight_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet) (BWBase s b final)
      (bwTail 8 (by decide)) := by
  simpa only [BWOcc,bwStart,Nat.sub_self,prefixOccupied_zero] using
    bwTail_routeOK S hstock s b final hs hstrength 8 (by decide)

/-- The indexed eight-segment expression is exactly the source's complete
BACKWRITE role order. This is an append recurrence, not a tile census. -/
theorem bwTail_full_eq_segment :
    bwTail 8 (by decide) = backwriteSegment 0 534 (by decide) := by
  simp only [bwTail,bwSegment,bwStart,bwLength,
    Nat.reduceSub,Nat.reduceAdd]
  rw [backwriteSegment_append 0 15 519 (by decide)]
  rw [backwriteSegment_append 15 105 414 (by decide)]
  rw [backwriteSegment_append 120 71 343 (by decide)]
  rw [backwriteSegment_append 191 76 267 (by decide)]
  rw [backwriteSegment_append 267 72 195 (by decide)]
  rw [backwriteSegment_append 339 52 143 (by decide)]
  rw [backwriteSegment_append 391 66 77 (by decide)]
  rfl

theorem bwSegment_full_eq_backwritePiece :
    backwriteSegment 0 534 (by decide) =
      Q6StructuralBackwrite.backwritePiece := by
  unfold backwriteSegment Q6StructuralBackwrite.backwritePiece
  rw [← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext i
  simp [backwriteCell,Q6StructuralBackwrite.backwritePoint]

theorem bwTail_full_eq_backwritePiece :
    bwTail 8 (by decide) =
      Q6StructuralBackwrite.backwritePiece :=
  bwTail_full_eq_segment.trans bwSegment_full_eq_backwritePiece

private theorem prefixOccupied_mono_bound {n : Nat}
    (base : Finset (Position 3))
    (cell : Fin n → Position 3 × PhysicalTile 3 Label)
    {i j : Nat} (hij : i ≤ j) :
    prefixOccupied base cell i ⊆ prefixOccupied base cell j := by
  intro q hq
  rcases Finset.mem_union.mp hq with hb | hm
  · exact Finset.mem_union_left _ hb
  · obtain ⟨k,hk,hq⟩ := Finset.mem_image.mp hm
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨k,?_,hq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega

theorem marker_terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (hstrength : 0 < S.glue.strength
      (.guide true (step s b).2 .entrance)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) 89)
      ⟨markerCell s b 89, zp, guideCell s b 0⟩ := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 true)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos (markerPoint 89).1 (markerPoint 89).2.1
      (markerPoint 89).2.2) zp = pos 8 1 0
    decide
  · have hf := guideBase_fresh s b final 0
    intro hm
    apply hf
    have hm90 := prefixOccupied_mono_bound base (markerCell s b)
      (show 89 ≤ 90 by omega) hm
    by_cases hr : isTrigger s b = true
    · simp only [guideBase,hs,hr,ite_true] at hf
      exact False.elim (hf (Finset.mem_union_left _ hm90))
    · simp only [guideBase,hs,hr,ite_true,ite_false] at hf
      exact False.elim (hf hm90)
  · change indexedIncoming S _ (markerCell s b 89).2 zp = _
    have ho := (detour_outputs s b).1
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        (zm,some (.guide true (step s b).2 .entrance)) =
      Q6StructuralOddFamily.stationFamily.fibre zm
        (some (.guide true (step s b).2 .entrance)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Family.mem_fibre,hstock]
    simpa [zp,zm,Direction.opposite,AxisSign.opposite] using
      hlookup.trans (tail_guide_entry_fibre s b hs)
  · intro d hd
    let input := toward (markerPoint 89) (markerPrev 89)
    by_cases hz : d=input
    · left
      simpa only [hz,input, show (89 : Fin 90).val = 89 by decide] using
        marker_predecessor_occupied s b final 89
    · right
      have hout : toward (markerPoint 89) (markerNext 89) = zp := by decide
      have hdz : d ≠ zp := by simpa only using hd
      have hn : (markerCell s b 89).2 d = none := by
        change markerTile true (step s b).2 89 d = none
        simp [markerTile,input,hz,hout,hdz]
      simp [indexedIncoming,hn]

theorem backwrite_terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : 0 < S.glue.strength .backwriteResume) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false)) backwriteCell 533)
      ⟨backwriteCell 533, zp, guideCell s b 0⟩ := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)
  have ht : hasTail s = false := by
    obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hs
    simp only [hasTail,hp]
    rfl
  -- Lean 4.33: `unfold` leaves the bound proof typed against the folded list, so the
  -- `getElem_append` simp no longer fires; the closed point is a direct kernel decision.
  have hp : Q6StructuralBackwrite.backwritePoint 533 = (8,1,-1) := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos (Q6StructuralBackwrite.backwritePoint 533).1
      (Q6StructuralBackwrite.backwritePoint 533).2.1
      (Q6StructuralBackwrite.backwritePoint 533).2.2) zp = pos 8 1 0
    rw [hp]
    decide
  · have hf := guideBase_fresh s b final 0
    intro hm
    have hm534 := prefixOccupied_mono_bound base backwriteCell
      (show 533 ≤ 534 by omega) hm
    simp only [guideBase,ht,hs,ite_false,ite_true] at hf
    exact False.elim (hf hm534)
  · change indexedIncoming S _ (backwriteCell 533).2 zp = _
    have ho := (detour_outputs s b).2
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        (zm,some .backwriteResume) =
      Q6StructuralOddFamily.stationFamily.fibre zm
        (some .backwriteResume) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Family.mem_fibre,hstock]
    simpa [zp,zm,Direction.opposite,AxisSign.opposite] using
      hlookup.trans (trigger_guide_entry_fibre s b hs)
  · intro d hd
    let input := toward (Q6StructuralBackwrite.backwritePoint 533)
      (Q6StructuralBackwrite.predecessor 533)
    by_cases hz : d=input
    · left
      simpa only [hz,input, show (533 : Fin 534).val = 533 by decide] using
        backwrite_predecessor_occupied b final (step s b).1 533
    · right
      have hout : toward (Q6StructuralBackwrite.backwritePoint 533)
          (Q6StructuralBackwrite.successor 533) = zp := by
        rw [hp]
        change toward (8,1,-1) (8,1,0) = zp
        decide
      have hdz : d ≠ zp := by simpa only using hd
      have hn : (backwriteCell 533).2 d = none := by
        dsimp only [backwriteCell, Q6StructuralBackwrite.backwriteTile]
        rw [if_neg hz, hout, if_neg hdz]
      simp [indexedIncoming,hn]

private theorem tail_not_trigger (s : State) (b : Bool)
    (ht : hasTail s = true) : isTrigger s b = false := by
  by_cases hb : isTrigger s b = true
  · obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hb
    simp only [hasTail,hp] at ht
    cases ht
  · exact Bool.eq_false_iff.mpr hb

theorem marker_guide_fork_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true))
      (List.ofFn (markerCell s b) ++ List.ofFn (guideCell s b) ++ [forkCell s b]) := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 true)
  have hg : guideBase s b final = prefixOccupied base (markerCell s b) 90 := by
    simp [guideBase,base,hs,tail_not_trigger s b hs]
  have hsplit : guideCell s b 0 :: (List.ofFn (guideCell s b)).drop 1 =
      List.ofFn (guideCell s b) := by
    have hhead : (List.ofFn (guideCell s b))[0] = guideCell s b 0 := by
      simp
    simpa only [Nat.zero_add, List.drop_zero,hhead] using
      (List.cons_getElem_drop_succ
        (l := List.ofFn (guideCell s b)) (n := 0)
        (h := by simp))
  have hr : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied base (markerCell s b) 0)
      (List.ofFn (markerCell s b) ++
        (guideCell s b 0 ::
          ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b]))) := by
    apply Q6StructuralStoreComposition.route_extend_ofFn S
      (canonicalIndex S.tileSet) 90 (by decide) (markerCell s b)
      (prefixOccupied base (markerCell s b)) (guideCell s b 0)
      ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b])
    · intro j hj
      exact prefixOccupied_succ _ _ j hj
    · simpa only [prefixOccupied_zero,base] using
        marker_routeOK S hstock s b final hs (fun j hj => hstrength _)
    · intro i hi
      have he : i = 89 := Fin.ext (by omega)
      subst i
      exact ⟨zp,marker_terminal_localStep S hstock s b final hs (hstrength _)⟩
    · rw [←hg]
      have hguide := source_guide_fork_routeOK S hstock s b final hstrength
      simpa only [←List.cons_append,hsplit] using hguide
  have hshape : List.ofFn (markerCell s b) ++
      (guideCell s b 0 :: ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b])) =
      (List.ofFn (markerCell s b) ++ List.ofFn (guideCell s b)) ++ [forkCell s b] := by
    rw [←List.cons_append,hsplit,List.append_assoc]
  simpa only [prefixOccupied_zero,base,hshape] using hr

private def bwGuideTail (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  List.ofFn (guideCell s b) ++ [forkCell s b]

private theorem bwTail_guide_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (k : Nat) (hk : k ≤ 8) :
    RouteOK S (canonicalIndex S.tileSet)
      (BWOcc s b final (bwStart (8-k)))
      (bwTail k hk ++ bwGuideTail s b) := by
  have ht : hasTail s = false := by
    obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hs
    simp only [hasTail,hp]
    rfl
  have hg : guideBase s b final = BWOcc s b final 534 := by
    simp [guideBase,BWOcc,BWBase,ht,hs]
  induction k with
  | zero =>
    simpa only [bwTail,bwGuideTail,List.nil_append,bwStart,
      Nat.sub_zero,←hg] using
      source_guide_fork_routeOK S hstock s b final hstrength
  | succ k ih =>
    cases k with
    | zero =>
      let occupied := fun j : Nat => BWOcc s b final (457+j)
      have hr : RouteOK S (canonicalIndex S.tileSet)
          (occupied 0)
          (backwriteSegment 457 77 (by decide) ++ bwGuideTail s b) := by
        have hseg := backwrite_segment_routeOK S hstock s b final hs
          hstrength 457 77 (by decide)
        have hguide : RouteOK S (canonicalIndex S.tileSet)
            (occupied 77) (bwGuideTail s b) := by
          simpa only [occupied,Nat.reduceAdd,←hg,bwGuideTail] using
            source_guide_fork_routeOK S hstock s b final hstrength
        have hsplit : guideCell s b 0 :: (List.ofFn (guideCell s b)).drop 1 =
            List.ofFn (guideCell s b) := by
          have hhead : (List.ofFn (guideCell s b))[0] = guideCell s b 0 := by simp
          simpa only [Nat.zero_add,List.drop_zero,hhead] using
            (List.cons_getElem_drop_succ
              (l := List.ofFn (guideCell s b)) (n := 0) (h := by simp))
        have hcore : RouteOK S (canonicalIndex S.tileSet) (occupied 0)
            (backwriteSegment 457 77 (by decide) ++
              (guideCell s b 0 ::
                ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b]))) := by
          apply Q6StructuralStoreComposition.route_extend_ofFn S
            (canonicalIndex S.tileSet) 77 (by decide)
            (fun i : Fin 77 => backwriteCell ⟨457+i.val,by omega⟩)
            occupied (guideCell s b 0)
            ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b])
          · intro j hj
            simpa only [occupied,Nat.add_assoc] using
              prefixOccupied_succ (BWBase s b final) backwriteCell
                (457+j) (by omega)
          · simpa only [occupied,BWOcc,backwriteSegment,Nat.add_zero]
              using hseg
          · intro i hi
            have he : i = 76 := Fin.ext (by omega)
            subst i
            have hval : 457 + (76 : Fin 77).val = 533 := by decide
            refine ⟨zp,?_⟩
            convert backwrite_terminal_localStep S hstock s b final hs
              (hstrength _) using 1
            · simp only [occupied,BWOcc,BWBase,hval]
            · congr 1
          · simpa only [occupied,bwGuideTail,←List.cons_append,hsplit]
              using hguide
        simpa only [bwGuideTail,←List.cons_append,hsplit] using hcore
      simpa only [bwTail,bwSegment,bwStart,bwLength,
        Nat.reduceSub,Nat.reduceAdd,List.append_nil,occupied,BWOcc] using hr
    | succ j =>
      have hj : j < 7 := by omega
      have hprev := ih (by omega : j+1 ≤ 8)
      have hidx : bwStart (6-j) + bwLength (6-j) =
          bwStart (7-j) := by
        simpa only [show (6-j)+1=7-j by omega] using
          bwSegment_join_index (6-j) (by omega)
      have hbound : bwStart (6-j) + bwLength (6-j) +
          bwLength (7-j) ≤ 534 := by
        rw [hidx]
        exact bwSegment_bound (7-j) (by omega)
      have hrest : RouteOK S (canonicalIndex S.tileSet)
          (BWOcc s b final (bwStart (7-j)))
          (bwSegment (7-j) (by omega) ++
            (bwTail j (by omega) ++ bwGuideTail s b)) := by
        simpa only [bwTail,show 8-(j+1)=7-j by omega,
          List.append_assoc] using hprev
      have hjoin := backwrite_segment_join S hstock s b final hs
        hstrength (bwStart (6-j)) (bwLength (6-j))
        (bwLength (7-j)) (bwSegment_pos (6-j) (by omega))
        (bwSegment_pos (7-j) (by omega)) hbound
        (bwTail j (by omega) ++ bwGuideTail s b)
      have hresult := hjoin (by
        simpa only [BWOcc,BWBase,bwSegment,hidx] using hrest)
      simpa only [bwTail,show 8-(j+2)=6-j by omega,
        show 7-(j+1)=6-j by omega,
        BWOcc,BWBase,bwSegment,hidx,List.append_assoc] using hresult

theorem backwrite_guide_fork_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0) (postLoOccupied b final (step s b).1 false))
      (bwTail 8 (by decide) ++
        List.ofFn (guideCell s b) ++ [forkCell s b]) := by
  simpa only [bwGuideTail,BWOcc,BWBase,bwStart,Nat.sub_self,
    prefixOccupied_zero,List.append_assoc] using
    bwTail_guide_routeOK S hstock s b final hs hstrength 8 (by decide)

def nativeThroughLo (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  storePrefix s b ++ terminalCell s b .returnPort ::
    ((if hasTail s then List.ofFn (doubleCell s b) else []) ++
      List.ofFn (move s b))

private theorem double_full_fold (s : State) (b final : Bool) :
    (List.ofFn (doubleCell s b)).foldl (fun o m => insert m.1 o)
      (doubleBase b final (step s b).1) =
      doubleOccupied b final (step s b).1 30 := by
  have hf := Q6StructuralStoreComposition.fold_ofFn 30 (doubleCell s b)
    (doubleOccupied b final (step s b).1) (by
      intro j hj
      exact doubleOccupied_succ b final (step s b).1 j hj)
  simpa [doubleOccupied] using hf

private theorem move_full_fold (s : State) (b : Bool)
    (base : Finset (Position 3)) :
    (List.ofFn (move s b)).foldl (fun o m => insert m.1 o) base =
      insert (pos 7 1 0)
        (Q6StructuralReturnOrder.occupied base (step s b).1
          (Count (step s b).1 - 1)) := by
  let w := (step s b).1
  have hp : 0 < Count w := by cases w <;> decide
  have hl : Count w - 1 + 1 = Count w := by omega
  have hlast : Q6StructuralReturnOrder.point w
      ⟨Count w - 1,by omega⟩ = pos 7 1 0 := by
    have hcross : crossing w < (returnPoints true w).length := by
      cases w <;> decide
    have hlen : Count w = (returnPoints true w).length + 2 := rfl
    have hval : (⟨Count w - 1,by omega⟩ : Fin (Count w)).val =
        Count w - 1 := rfl
    unfold Q6StructuralReturnOrder.point Q6StructuralReturnOrder.ordered
    split_ifs <;> try omega
    cases w <;> decide
  have hf := Q6StructuralStoreComposition.fold_ofFn (Count w)
    (move s b) (Q6StructuralReturnOrder.occupied base w) (by
      intro j hj
      simpa only [w,move_position] using
        Q6StructuralReturnOrder.occupied_succ base w j hj)
  have hzero : Q6StructuralReturnOrder.occupied base w 0 = base := by
    simp [Q6StructuralReturnOrder.occupied]
  have hs := Q6StructuralReturnOrder.occupied_succ base w
    (Count w - 1) (by omega)
  have hfinal : Q6StructuralReturnOrder.occupied base w (Count w) =
      insert (pos 7 1 0)
        (Q6StructuralReturnOrder.occupied base w (Count w - 1)) := by
    simpa only [hl,hlast] using hs
  simpa only [hzero] using hf.trans hfinal

private theorem nativeThroughLo_fold (s : State) (b final : Bool) :
    (nativeThroughLo s b).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final)) =
      insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 (hasTail s)) := by
  simp only [nativeThroughLo,List.foldl_append,List.foldl_cons,
    storePrefix_occupied,Q6StructuralDoubleComposition.terminal_position]
  change (List.ofFn (move s b)).foldl (fun o m => insert m.1 o)
      ((if hasTail s then List.ofFn (doubleCell s b) else []).foldl
        (fun o m => insert m.1 o)
        (doubleBase b final (step s b).1)) = _
  by_cases ht : hasTail s = true
  · simp only [ht,ite_true,double_full_fold,move_full_fold,postLoOccupied]
  · simp only [ht,Bool.false_eq_true,ite_false,List.foldl_nil,
      move_full_fold,postLoOccupied]

/-- Actual post-LO source order, with exactly one of the two detours. -/
def stationContinuation (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  if hasTail s then
    List.ofFn (markerCell s b) ++ List.ofFn (guideCell s b) ++ [forkCell s b]
  else if isTrigger s b then
    bwTail 8 (by decide) ++ List.ofFn (guideCell s b) ++ [forkCell s b]
  else List.ofFn (guideCell s b) ++ [forkCell s b]

theorem stationContinuation_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 (hasTail s)))
      (stationContinuation s b) := by
  by_cases ht : hasTail s = true
  · simpa only [stationContinuation,ht,ite_true] using
      marker_guide_fork_routeOK S hstock s b final ht hstrength
  · by_cases hb : isTrigger s b = true
    · simpa only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,ite_true] using
        backwrite_guide_fork_routeOK S hstock s b final hb hstrength
    · have hg : guideBase s b final =
          insert (pos 7 1 0)
            (postLoOccupied b final (step s b).1 false) := by
        simp [guideBase,ht,hb]
      simpa only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,←hg] using
        source_guide_fork_routeOK S hstock s b final hstrength

private theorem ofFn_first_split {α : Type} {n : Nat} (hn : 0 < n)
    (f : Fin n → α) :
    List.ofFn f = f ⟨0,hn⟩ :: (List.ofFn f).drop 1 := by
  have hlen : 0 < (List.ofFn f).length := by simpa only [List.length_ofFn] using hn
  have hhead : (List.ofFn f)[0]'hlen = f ⟨0,hn⟩ := by simp
  simpa only [Nat.zero_add,List.drop_zero,hhead] using
    (List.cons_getElem_drop_succ (l := List.ofFn f) (n := 0)
      (h := hlen)).symm

private theorem bwTail_first_split :
    bwTail 8 (by decide) = backwriteCell 0 ::
      (bwTail 8 (by decide)).drop 1 := by
  have h := bwTail_full_eq_segment
  rw [backwriteSegment_cons 0 533 (by decide)] at h
  have he : bwTail 8 (by decide) = backwriteCell 0 ::
      backwriteSegment 1 533 (by decide) := by
    convert h using 1
    congr 1
  rw [he]
  simp only [List.drop_succ_cons,List.drop_zero]

theorem stationContinuation_first (s : State) (b : Bool) :
    stationContinuation s b = postLoNext s b ::
      (stationContinuation s b).drop 1 := by
  by_cases ht : hasTail s = true
  · simp only [stationContinuation,postLoNext,ht,ite_true]
    rw [ofFn_first_split (by decide : 0 < 90) (markerCell s b)]
    rfl
  · by_cases hb : isTrigger s b = true
    · simp only [stationContinuation,postLoNext,ht,hb,ite_false,ite_true]
      rw [bwTail_first_split]
      rfl
    · simp only [stationContinuation,postLoNext,ht,hb,ite_false]
      rw [ofFn_first_split (by decide : 0 < 63) (guideCell s b)]
      rfl

/-- Source route from the reader's last cell through store, optional double,
return, patched LO, the actual detour choice, guide, and fork. -/
theorem station_postReader_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (nativeThroughLo s b ++ stationContinuation s b) := by
  have hfirst : RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (nativeThroughLo s b ++ [postLoNext s b]) := by
    simpa only [nativeThroughLo] using
      store_return_postLo_routeOK S hstock s b final hstrength
  have hsecond : RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 (hasTail s)))
      (postLoNext s b :: (stationContinuation s b).drop 1) := by
    have hc := stationContinuation_routeOK S hstock s b final hstrength
    rw [stationContinuation_first] at hc
    exact hc
  have hr := Q6StructuralStoreComposition.route_join S
    (canonicalIndex S.tileSet) (nativeThroughLo s b)
    ((stationContinuation s b).drop 1) (postLoNext s b)
    (insert (readerPos b .branchLow) (entryOccupied b final)) hfirst (by
      rw [nativeThroughLo_fold]
      exact hsecond)
  rw [stationContinuation_first]
  exact hr

private def readerHead (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  ([.lu,.ln,.pb,.bl,.en,.branch,.branchBack] : List Role).map
    fun r => (readerPos b r,readerTile true s b r)

private theorem readerPiece_split (s : State) (b : Bool) :
    readerPiece true s b = readerHead s b ++
      [(readerPos b .branchLow,readerTile true s b .branchLow)] := by
  rfl

private theorem readerHead_fold (s : State) (b final : Bool) :
    (readerHead s b).foldl (fun o m => insert m.1 o)
      (Q6StructuralReaderSchedule.initialOccupied b final) =
      entryOccupied b final := by
  simp only [readerHead,entryOccupied,Q6StructuralReaderSchedule.occupied,
    Q6StructuralReaderSchedule.roles,Q6StructuralReaderSchedule.ordinal,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
    List.foldl_cons,List.foldl_nil]

private theorem nativeThroughLo_first (s : State) (b : Bool) :
    nativeThroughLo s b = startCell s b ::
      (nativeThroughLo s b).drop 1 := by
  have hlen : 0 < (nativeThroughLo s b).length := by
    simp [nativeThroughLo,storePrefix,initialRoles]
  have hhead : (nativeThroughLo s b)[0]'hlen = startCell s b := by
    simp [nativeThroughLo,storePrefix,initialRoles,initialCell,
      startCell,storeInitialCell]
  simpa only [Nat.zero_add,List.drop_zero,hhead] using
    (List.cons_getElem_drop_succ (l := nativeThroughLo s b) (n := 0)
      (h := hlen)).symm

/-- Complete odd source station route through its fork, with the reader
segment attached at its true seven-cell occupied cut. -/
theorem station_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Q6StructuralReaderSchedule.initialOccupied b final)
      (readerPiece true s b ++ nativeThroughLo s b ++
        stationContinuation s b) := by
  have hreader : RouteOK S (canonicalIndex S.tileSet)
      (Q6StructuralReaderSchedule.initialOccupied b final)
      (readerHead s b ++
        [(readerPos b .branchLow,readerTile true s b .branchLow)]) := by
    rw [←readerPiece_split]
    exact reader_routeOK S hstock s b final (fun k => hstrength _)
  have hpost := station_postReader_routeOK S hstock s b final hstrength
  have hsplit : nativeThroughLo s b ++ stationContinuation s b =
      startCell s b ::
        ((nativeThroughLo s b).drop 1 ++ stationContinuation s b) := by
    rw [nativeThroughLo_first]
    rfl
  have hsecond : RouteOK S (canonicalIndex S.tileSet)
      (entryOccupied b final)
      ((readerPos b .branchLow,readerTile true s b .branchLow) ::
        (nativeThroughLo s b ++ stationContinuation s b)) := by
    rw [hsplit]
    exact ⟨⟨xm,store_entry_localStep S hstock s b final (hstrength _)⟩,
      (by rw [←hsplit]; exact hpost)⟩
  have hr := Q6StructuralStoreComposition.route_join S
    (canonicalIndex S.tileSet) (readerHead s b)
    (nativeThroughLo s b ++ stationContinuation s b)
    (readerPos b .branchLow,readerTile true s b .branchLow)
    (Q6StructuralReaderSchedule.initialOccupied b final) hreader (by
      rw [readerHead_fold]
      exact hsecond)
  rw [readerPiece_split,List.append_assoc]
  simpa only [List.singleton_append,List.append_assoc] using hr

private theorem doublePiece_eq_ofFn (s : State) (b : Bool) :
    doublePiece true s b = List.ofFn (doubleCell s b) := by
  change (List.finRange 30).map (doubleCell s b) = List.ofFn (doubleCell s b)
  rw [←List.ofFn_eq_map]

theorem nativePiece_eq_route (s : State) (b : Bool) :
    nativePiece true s b = readerPiece true s b ++ nativeThroughLo s b := by
  have hstore := store_source_schedule s b
  have hreturn := nativeSchedule_order s b
  unfold nativePiece nativeThroughLo
  rw [hstore,←storePrefix_endpoint,doublePiece_eq_ofFn]
  rw [←hreturn]
  unfold nativeSchedule Q6StructuralReturnPath.nativeSource
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

private theorem markerPiece_eq_ofFn (s : State) (b : Bool) :
    markerPiece true (step s b).2 = List.ofFn (markerCell s b) := by
  unfold markerPiece
  rw [←List.ofFn_eq_map]
  rfl

private theorem patchedGuidePiece_eq_ofFn (s : State) (b : Bool) :
    patchedGuidePiece true s b = List.ofFn (guideCell s b) := by
  unfold patchedGuidePiece Q6StructuralGuide.guidePiece
  rw [List.map_map,←List.ofFn_eq_map]
  rfl

/-- The checked route is the original `stationPiece` constructor order,
including the trigger's source BACKWRITE list. -/
theorem stationPiece_eq_route (s : State) (b : Bool) :
    stationPiece true s b =
      readerPiece true s b ++ nativeThroughLo s b ++ stationContinuation s b := by
  rw [stationPiece,nativePiece_eq_route]
  rw [markerPiece_eq_ofFn,patchedGuidePiece_eq_ofFn]
  change (readerPiece true s b ++ nativeThroughLo s b) ++
    (if hasTail s then List.ofFn (markerCell s b) else []) ++
    (if isTrigger s b then Q6StructuralBackwrite.backwritePiece else []) ++
    List.ofFn (guideCell s b) ++ [forkCell s b] = _
  by_cases ht : hasTail s = true
  · have hb := tail_not_trigger s b ht
    simp only [stationContinuation,ht,hb,Bool.false_eq_true,ite_true,ite_false,
      List.nil_append,List.append_nil,List.append_assoc]
  · by_cases hb : isTrigger s b = true
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,ite_true,←bwTail_full_eq_backwritePiece,
        List.nil_append,List.append_assoc]
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,List.nil_append,List.append_assoc]

theorem stationPiece_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Q6StructuralReaderSchedule.initialOccupied b final)
      (stationPiece true s b) := by
  rw [stationPiece_eq_route]
  exact station_routeOK S hstock s b final hstrength

end Tile.Section4.Round3.Q6StructuralGuideFork

#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.station_fork_source
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.source_guide_fork_routeOK
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.backwrite_eight_routeOK
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.marker_terminal_localStep
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.backwrite_terminal_localStep
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.bwTail_full_eq_backwritePiece
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.station_routeOK
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.stationPiece_eq_route
#print axioms Tile.Section4.Round3.Q6StructuralGuideFork.stationPiece_routeOK
#check Tile.Section4.Round3.Q6StructuralGuideFork.stationPiece_eq_route
#check Tile.Section4.Round3.Q6StructuralGuideFork.stationPiece_routeOK
