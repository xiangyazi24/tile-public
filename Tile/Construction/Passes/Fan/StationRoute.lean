/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnRoute
public import Tile.Construction.Passes.Fan.RouteOK

@[expose] public section


/-! Source-native completion of the FAN guide through its decision fork. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.RouteComposition
open Tile.Construction.Passes.Fan.RouteOK

/-- A tile does not receive the terminal guide port on its west face. -/
def NoGuideForkXm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t xm ≠ some (.guide p s .fork)

private theorem noForkXm_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s, g₁ ≠ .guide p s .fork)
    (h₂ : ∀ p s, g₂ ≠ .guide p s .fork) :
    NoGuideForkXm (tile2 d₁ g₁ d₂ g₂) := by
  intro p s
  simp only [tile2]
  split_ifs <;> cases p <;> simp_all

private theorem noForkXm_north_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : NorthPort) :
    NoGuideForkXm (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noForkXm_tile2 <;> intro p s <;> simp

private theorem noForkXm_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) :
    NoGuideForkXm (readerTile p s b r) := by
  intro q st
  cases r <;> simp [readerTile, xm, xp, ym, yp, zm, zp] <;>
    split_ifs <;> simp_all

private theorem noForkXm_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGuideForkXm (excursionTile p s b i) := by
  intro q st
  simp only [excursionTile]
  split_ifs <;> simp_all

private theorem noForkXm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoGuideForkXm x.2 := by
  obtain ⟨r,_,hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForkXm_readerTile p s b r

private theorem noForkXm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoGuideForkXm x.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForkXm_excursionTile p s b i

private theorem noForkXm_startTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (startTile p s b) := by
  cases p <;> exact noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (startSecondTile p s b) := noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (bridgeStartTile p s b) := noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (northCornerTile p s b) := noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGuideForkXm (northRunTile p s b i) := noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGuideForkXm x.2 := by
  cases p
  · simp [rawStorePiece,noForkXm_startTile,noForkXm_bridgeStartTile,
      noForkXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noForkXm_northRunTile false s b i
    · exact noForkXm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noForkXm_startTile,noForkXm_startSecondTile,
      noForkXm_bridgeStartTile,noForkXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noForkXm_northRunTile true s b i
    · exact noForkXm_oddTerminal true s b (a,t) h

private theorem noForkXm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideForkXm t) :
    NoGuideForkXm (changedStoreTile p s b q t) := by
  intro r st
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st

private theorem noForkXm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noForkXm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForkXm_north_tile2 _ _ _ _
    · simpa only [hbridge] using noForkXm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noForkXm_changedStoreTile p s b q t ht

private theorem noForkXm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideForkXm (returnTile p s b i) := by
  intro q st
  simp only [returnTile]
  split_ifs <;> simp_all

private theorem noForkXm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideForkXm (changedReturnTile p s b i) := by
  intro q st
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForkXm_returnTile p s b i q st

private theorem noForkXm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideForkXm t) :
    NoGuideForkXm (changedLoTile p s b q t) := by
  intro r st
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht r st

private theorem noForkXm_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  exact noForkXm_north_tile2 _ _ _ _

private theorem noForkXm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForkXm_changedReturnTile p s b i
    · exact noForkXm_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForkXm_changedReturnTile p s b i

private theorem noForkXm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForkXm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideForkXm t := by
      cases p
      · exact noForkXm_evenLoTail false s b (q,t) (by simpa using hraw)
      · exact noForkXm_oddLoTail true s b (q,t) (by simpa using hraw)
    exact noForkXm_changedLoTile p s b q t ht

private theorem noForkXm_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStationPiece p s b) :
    NoGuideForkXm x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noForkXm_readerPiece p s b x hreader
  · exact noForkXm_nativeStorePiece p s b x hstore
  · exact noForkXm_excursionPiece p s b x hexcursion
  · exact noForkXm_nativeReturnPiece p s b x hreturn

private theorem incoming_ne_fork (i : Fin 63) :
    Tile.Construction.Passes.Fan.StructuralGuide.incoming i ≠ .fork := by
  unfold Tile.Construction.Passes.Fan.StructuralGuide.incoming
  split_ifs <;> simp

private theorem outgoing_eq_fork_iff (i : Fin 63) :
    Tile.Construction.Passes.Fan.StructuralGuide.outgoing i = .fork ↔ i.val = 62 := by
  simp [Tile.Construction.Passes.Fan.StructuralGuide.outgoing]
  omega

private theorem last_outgoing_direction :
    toward (thisPoint (62 : Fin 63)) (nextPoint (62 : Fin 63)) = xp := by decide

private theorem noForkXm_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoGuideForkXm (guideTile p s i) := by
  intro q st hf
  simp only [guideTile] at hf
  split_ifs at hf
  · have h := (Label.guide.inj (Option.some.inj hf)).2.2
    exact incoming_ne_fork i h
  · have h := (Label.guide.inj (Option.some.inj hf)).2.2
    have hi : i.val = 62 := (outgoing_eq_fork_iff i).mp h
    have he : i = (62 : Fin 63) := Fin.ext hi
    subst i
    have hd : xm = xp := by
        simpa only [last_outgoing_direction] using ‹xm = toward (thisPoint (62 : Fin 63))
            (nextPoint (62 : Fin 63))›
    cases hd

private theorem noForkXm_roleTile (p : Parity) (r :
    Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoGuideForkXm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.guide q st .fork)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.guide q st .fork)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.guide q st .fork)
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
              (.guide q st .fork) (by simp) (by intro j; simp)
              (by intro d l h; cases h) xm
      · exact serialTile_ne_label (headPoints (-1)) (-1,8,5)
          (.route p .upperStart) (fun j => .route p (.headEdge j)) none i
          (.guide q st .fork) (by simp) (by intro j; simp)
          (by intro d l h; cases h) xm
  | tailFork => simp [roleTile,tailForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all

private theorem station_fork_receiver (p : Parity) (s : State)
    (u : State) (b : Bool) (hs : nextState u b = s)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xm = some (.guide p s .fork)) :
    t = forkTile p u b := by
  obtain ⟨q,v,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact False.elim (noForkXm_nativeStationPiece q v c (x,t) hnative p s hf)
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hguide
      have he : guideTile q (nextState v c) j = t := congrArg Prod.snd hj
      rw [← he] at hf
      exact False.elim (noForkXm_guideTile q (nextState v c) j p s hf)
  · have he : t = forkTile q v c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf ⊢
    have hlabel : q = p ∧ nextState v c = s := by
      simpa [forkTile,xm,xp] using hf
    have hp : q = p := hlabel.1
    have hstate : nextState v c = s := hlabel.2
    subst q
    simp [forkTile,hs,hstate]

private theorem station_fork_fibre (p : Parity) (u : State) (b : Bool) :
    stationFamily.fibre xm (some (.guide p (nextState u b) .fork)) = {forkTile p u b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_fork_receiver p (nextState u b) u b rfl t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨?_,fork_guide_bond p u b⟩
    apply (mem_stationFamily_stock_iff _).mpr
    exact ⟨p,u,b,pos 31 1 0,by simp [stationPiece]⟩

theorem canonical_fork_fibre (p : Parity) (u : State) (b : Bool) :
    canonicalFanFamily.fibre xm (some (.guide p (nextState u b) .fork)) =
      {forkTile p u b} := by
  have hr : routeRoleFamily.fibre xm (some (.guide p (nextState u b) .fork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noForkXm_roleTile q r p (nextState u b) hf
  have hb : bfLauncherFamily.fibre xm (some (.guide p (nextState u b) .fork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,xm,zm,xp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hr,hb]
  simpa using station_fork_fibre p u b

/-- The final source guide point is immediately west of the fork; the fork
cell is absent from every preceding guide prefix. -/
private theorem guide_fork_position :
    nbr (guidePos 62) xp = pos 31 1 0 ∧
    pos 31 1 0 ∉ guideOccupied 62 := by
  decide +revert

private theorem guide_fork_parent :
    nbr (guidePos 62) xm ∈ guideOccupied 62 := by
  decide +revert

private theorem last_incoming_direction :
    toward (thisPoint (62 : Fin 63)) (prevPoint (62 : Fin 63)) = xm := by decide

/-- The physical last guide tile has exactly the source fork tile as its
receiver. This transports the singleton fibre through positive glue physics. -/
theorem fork_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S
      (guideTile p (nextState u b) (62 : Fin 63)) xp ↔
      t = forkTile p u b := by
  have hf := canonical_fork_fibre p u b
  rw [Tile.ATAM.mem_incomingTiles]
  have hface : guideTile p (nextState u b) (62 : Fin 63) xp =
      some (.guide p (nextState u b) .fork) := by
    simpa [last_outgoing_direction, Tile.Construction.Passes.Fan.StructuralGuide.outgoing] using
      guide_outgoing_face p (nextState u b) (62 : Fin 63)
  rw [hface]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xm = some (.guide p (nextState u b) .fork) := by
      calc
        t xm = t xp.opposite := rfl
        _ = some g := hg
        _ = some (.guide p (nextState u b) .fork) := he.symm
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre xm
        (some (.guide p (nextState u b) .fork)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.guide p (nextState u b) .fork,hface,rfl,hpos _⟩

/-- The guide's final source row steps into the physical fork under the
actual occupied guide prefix. Its only other live face sees its predecessor. -/
theorem guide62_fork_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied 62)
      ⟨guideMove p (nextState u b) 62, xp,
        (pos 31 1 0, forkTile p u b)⟩ := by
  refine ⟨guide_fork_position.1,guide_fork_position.2,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (fork_receiver_iff S hstock hpos p u b t).trans Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      exact Or.inl guide_fork_parent
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [guideMove, guideIndex_eq 62 (by decide), guideTile,
        last_incoming_direction,last_outgoing_direction,hm,hd]

/-- Follow the actual source order through the 63 guide cells and then place
the shared decision fork. The final row consumes the source `.fork` port. -/
theorem guide_fork_range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool)
    (n k : Nat) (hbound : k + n = 63) :
    RouteOK S (canonicalIndex S.tileSet) (guideOccupied k)
      (((List.range' k n).map (guideMove p (nextState u b))) ++
        [(pos 31 1 0, forkTile p u b)]) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
      rw [List.range'_succ, List.map_cons, List.cons_append]
      cases n with
      | zero =>
          have hk : k = 62 := by omega
          subst k
          change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
            (guideOccupied 62)
            ⟨guideMove p (nextState u b) 62, out,
              (pos 31 1 0, forkTile p u b)⟩) ∧ True
          exact ⟨⟨xp,guide62_fork_localStep S hstock hpos p u b⟩,trivial⟩
      | succ n =>
          change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
            (guideOccupied k)
            ⟨guideMove p (nextState u b) k, out,
              guideMove p (nextState u b) (k+1)⟩) ∧ _
          constructor
          · have hk : k < 63 := by omega
            have hk1 : k+1 < 63 := by omega
            exact ⟨_,guide_source_localStep S hstock hpos p (nextState u b)
              ⟨u,b,rfl⟩ ⟨k,hk⟩ hk1⟩
          · have h := ih (k+1) (by omega)
            convert h using 1 <;>
              simp [guideOccupied_succ, guideMove, List.range'_succ,
                List.map_cons, List.cons_append]

/-- The guide plus its source fork is a complete local station route.
The fork appears once as the shared sentinel for the later exit branch. -/
theorem guide_fork_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 7 1 0}
      (guidePiece p (nextState u b) ++
        [(pos 31 1 0, forkTile p u b)]) := by
  have h := guide_fork_range_route S hstock hpos p u b 63 0 (by omega)
  have heq : (List.range' 0 63).map (guideMove p (nextState u b)) =
      guidePiece p (nextState u b) := by
    apply List.ext_getElem
    · simp [guidePiece]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range']
      simp [guidePiece, guideMove, guidePos, guideIndex_eq i (by simpa using h₁)]
  simpa only [heq, guideOccupied, Finset.range_zero, Finset.image_empty,
    Finset.insert_empty] using h

#print axioms canonical_fork_fibre
#print axioms guide62_fork_localStep
#print axioms guide_fork_route

end Tile.Construction.Passes.Fan.StationRoute
