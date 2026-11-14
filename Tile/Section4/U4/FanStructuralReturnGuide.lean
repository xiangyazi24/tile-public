/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralForkExit

@[expose] public section


/-! Structural receiver classification for the native return-to-guide handoff. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

namespace Tile.Section4.U4.FanStructuralStationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralExcursion Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralGuide Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralRoute Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralSerialReceivers
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.U4.FanStructuralRouteOK
open Tile.Section4.U4.FanStructuralGuideReceivers
open Tile.Section4.U4.FanStructuralReturnLo

/-- A tile does not receive the initial guide port on its west face. -/
def NoGuideEntranceXm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t xm ≠ some (.guide p s .entrance)

private theorem noEntranceXm_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s, g₁ ≠ .guide p s .entrance)
    (h₂ : ∀ p s, g₂ ≠ .guide p s .entrance) :
    NoGuideEntranceXm (tile2 d₁ g₁ d₂ g₂) := by
  intro p s
  simp only [tile2]
  split_ifs <;> cases p <;> simp_all

private theorem noEntranceXm_north_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : NorthPort) :
    NoGuideEntranceXm (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noEntranceXm_tile2 <;> intro p s <;> simp

private theorem noEntranceXm_readerTile (p : Parity) (s : State) (b : Bool)
    (r : FanStructuralReader.Role) :
    NoGuideEntranceXm (readerTile p s b r) := by
  intro q st
  cases r <;> simp [readerTile, xm, xp, ym, yp, zm, zp] <;>
    split_ifs <;> simp_all

private theorem noEntranceXm_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGuideEntranceXm (excursionTile p s b i) := by
  intro q st
  simp only [excursionTile]
  split_ifs <;> simp_all

private theorem noEntranceXm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoGuideEntranceXm x.2 := by
  obtain ⟨r,_,hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noEntranceXm_readerTile p s b r

private theorem noEntranceXm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoGuideEntranceXm x.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noEntranceXm_excursionTile p s b i

private theorem noEntranceXm_startTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (startTile p s b) := by
  cases p <;> exact noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (startSecondTile p s b) := noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (bridgeStartTile p s b) := noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEntranceXm (northCornerTile p s b) := noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGuideEntranceXm (northRunTile p s b i) := noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGuideEntranceXm x.2 := by
  cases p
  · simp [rawStorePiece,noEntranceXm_startTile,noEntranceXm_bridgeStartTile,
      noEntranceXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noEntranceXm_northRunTile false s b i
    · exact noEntranceXm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noEntranceXm_startTile,noEntranceXm_startSecondTile,
      noEntranceXm_bridgeStartTile,noEntranceXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noEntranceXm_northRunTile true s b i
    · exact noEntranceXm_oddTerminal true s b (a,t) h

private theorem noEntranceXm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideEntranceXm t) :
    NoGuideEntranceXm (changedStoreTile p s b q t) := by
  intro r st
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st

private theorem noEntranceXm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noEntranceXm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noEntranceXm_north_tile2 _ _ _ _
    · simpa only [hbridge] using noEntranceXm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noEntranceXm_changedStoreTile p s b q t ht

private theorem noEntranceXm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEntranceXm (returnTile p s b i) := by
  intro q st
  simp only [returnTile]
  split_ifs <;> simp_all

private theorem noEntranceXm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEntranceXm (changedReturnTile p s b i) := by
  intro q st
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noEntranceXm_returnTile p s b i q st

private theorem noEntranceXm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideEntranceXm t) :
    NoGuideEntranceXm (changedLoTile p s b q t) := by
  intro r st
  simpa [changedLoTile,xm,xp,zp] using ht r st

private theorem noEntranceXm_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  exact noEntranceXm_north_tile2 _ _ _ _

private theorem noEntranceXm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noEntranceXm_changedReturnTile p s b i
    · exact noEntranceXm_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noEntranceXm_changedReturnTile p s b i

private theorem noEntranceXm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGuideEntranceXm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noEntranceXm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideEntranceXm t := by
      cases p
      · exact noEntranceXm_evenLoTail false s b (q,t) (by simpa using hraw)
      · exact noEntranceXm_oddLoTail true s b (q,t) (by simpa using hraw)
    exact noEntranceXm_changedLoTile p s b q t ht

private theorem noEntranceXm_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStationPiece p s b) :
    NoGuideEntranceXm x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noEntranceXm_readerPiece p s b x hreader
  · exact noEntranceXm_nativeStorePiece p s b x hstore
  · exact noEntranceXm_excursionPiece p s b x hexcursion
  · exact noEntranceXm_nativeReturnPiece p s b x hreturn

private theorem noEntranceXm_roleTile (p : Parity) (r : FanStructuralRouteRoles.Role) :
    NoGuideEntranceXm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.guide q st .entrance)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.guide q st .entrance)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.guide q st .entrance)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | head i =>
      simp only [roleTile,headTile]
      split_ifs
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | some bay => simp [hbay]
        | none =>
            simp only [hbay]
            exact serialTile_ne_label (headPoints (-1)) (-1,8,5)
              (.route p .upperStart) (fun j => .route p (.headEdge j)) none i
              (.guide q st .entrance) (by simp) (by intro j; simp)
              (by intro d l h; cases h) xm
      · exact serialTile_ne_label (headPoints (-1)) (-1,8,5)
          (.route p .upperStart) (fun j => .route p (.headEdge j)) none i
          (.guide q st .entrance) (by simp) (by intro j; simp)
          (by intro d l h; cases h) xm
  | tailFork => simp [roleTile,tailForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all

private theorem guide_entrance_index (q p : Parity) (u s : State)
    (j : Fin 63) (hf : guideTile q u j xm = some (.guide p s .entrance)) :
    q = p ∧ u = s ∧ j = 0 := by
  have hlabel := guide_receiver_label q p u s j xm .entrance hf
  refine ⟨hlabel.1,hlabel.2,?_⟩
  have hport : FanStructuralGuide.incoming j = .entrance := by
    simp only [guideTile] at hf
    split_ifs at hf
    · exact (Label.guide.inj (Option.some.inj hf)).2.2
    · have h := (Label.guide.inj (Option.some.inj hf)).2.2
      simp only [FanStructuralGuide.outgoing] at h
      split_ifs at h <;> cases h
  have hzero : j.val = 0 := by
    by_contra h
    simp [FanStructuralGuide.incoming,h] at hport
  exact Fin.ext hzero

private theorem station_entrance_receiver (p : Parity) (s : State)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xm = some (.guide p s .entrance)) :
    t = guideTile p s 0 := by
  obtain ⟨q,u,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact False.elim (noEntranceXm_nativeStationPiece q u b (x,t) hnative p s hf)
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hguide
      have htile : guideTile q (nextState u b) j = t := congrArg Prod.snd hj
      rw [← htile] at hf ⊢
      obtain ⟨hp,hs,hj0⟩ := guide_entrance_index q p (nextState u b) s j hf
      subst q
      rw [hs,hj0]
  · have he : t = forkTile q u b := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    simp [forkTile,xm,xp] at hf

private theorem first_guide_incoming_direction :
    toward (thisPoint (0 : Fin 63)) (prevPoint (0 : Fin 63)) = xm := by decide

private theorem first_guide_xm (p : Parity) (s : State) :
    guideTile p s 0 xm = some (.guide p s .entrance) := by
  simp [guideTile,← first_guide_incoming_direction,FanStructuralGuide.incoming]

private theorem station_entrance_fibre (p : Parity) (u : State) (b : Bool) :
    stationFamily.fibre xm (some (.guide p (nextState u b) .entrance)) =
      {guideTile p (nextState u b) 0} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr
      (station_entrance_receiver p (nextState u b) t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨?_,first_guide_xm p (nextState u b)⟩
    apply (mem_stationFamily_stock_iff _).mpr
    have hguide : (guidePos 0,guideTile p (nextState u b) 0) ∈
        guidePiece p (nextState u b) := by
      apply List.mem_map.mpr
      refine ⟨(0 : Fin 63),by simp,?_⟩
      simp [guidePos,guideIndex_eq 0 (by decide)]
    refine ⟨p,u,b,guidePos 0,?_⟩
    unfold stationPiece
    exact List.mem_append_left _ (List.mem_append_right _ hguide)

theorem canonical_entrance_fibre (p : Parity) (u : State) (b : Bool) :
    canonicalFanFamily.fibre xm (some (.guide p (nextState u b) .entrance)) =
      {guideTile p (nextState u b) 0} := by
  have hr : routeRoleFamily.fibre xm
      (some (.guide p (nextState u b) .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noEntranceXm_roleTile q r p (nextState u b) hf
  have hb : bfLauncherFamily.fibre xm
      (some (.guide p (nextState u b) .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,xm,zm,xp] at hf
  simp only [canonicalFanFamily,Family.fibre_union]
  rw [hr,hb]
  simpa using station_entrance_fibre p u b

/-- The final Lo occurrence is the same source row for both parity branches. -/
def lastLoMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  loMove p (nextState s b) (if p then 0 else 2)

private theorem lastLo_position (p : Parity) (s : State) (b : Bool) :
    (lastLoMove p s b).1 = pos 7 1 0 := by
  cases p <;> simp [lastLoMove,loMove]

private theorem lastLo_xp (p : Parity) (s : State) (b : Bool) :
    (lastLoMove p s b).2 xp =
      some (.guide p (nextState s b) .entrance) := by
  cases p <;> simp [lastLoMove,loMove,loTile,count,tile2,xm,xp]

theorem entrance_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (lastLoMove p s b).2 xp ↔
      t = guideTile p (nextState s b) 0 := by
  have hf := canonical_entrance_fibre p s b
  rw [Tile.ATAM.mem_incomingTiles,lastLo_xp]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t xm = some (.guide p (nextState s b) .entrance) := by
      calc
        t xm = t xp.opposite := rfl
        _ = some g := hg
        _ = some (.guide p (nextState s b) .entrance) := he.symm
    have hm := Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre xm
        (some (.guide p (nextState s b) .entrance)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hrecv⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.guide p (nextState s b) .entrance,hrecv,rfl,hpos _⟩

private theorem guide0_position : guidePos 0 = pos 8 1 0 := by decide
private theorem lastLo_guide0_position : nbr (pos 7 1 0) xp = guidePos 0 := by decide
private theorem lastLo_previous_position : nbr (pos 7 1 0) xm = pos 6 1 0 := by decide

/-- The final patched Lo row enters the first actual guide row over the full
canonical FAN-local stock. The source predecessor is the Lo/return cell at
`(6,1,0)`; the next guide cell remains vacant. -/
theorem return_guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 6 1 0 ∈ occupied)
    (hfresh : guidePos 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨lastLoMove p s b,xp,(guidePos 0,guideTile p (nextState s b) 0)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [lastLo_position]
    exact lastLo_guide0_position
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (entrance_receiver_iff S hstock hpos p s b t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      left
      rw [lastLo_position,lastLo_previous_position]
      exact hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      have hx : d ≠ xp := by exact hd
      cases p <;> simp [lastLoMove,loMove,loTile,count,tile2,hm,hx]

theorem return_guide_pair_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 6 1 0}
      [lastLoMove p s b,(guidePos 0,guideTile p (nextState s b) 0)] := by
  exact ⟨⟨xp,return_guide_localStep S hstock hpos p s b _
    (by simp) (by simp [guide0_position,pos])⟩,trivial⟩

#print axioms canonical_entrance_fibre
#print axioms entrance_receiver_iff
#print axioms return_guide_localStep
#print axioms return_guide_pair_route


end Tile.Section4.U4.FanStructuralStationRoute
