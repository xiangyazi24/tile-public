/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralStationRoute
public import Tile.Section4.U4.FanStructuralPositions

@[expose] public section


/-! Source-native FAN fork exit receivers.  The two live fork ports are
classified in the full canonical family, including the release-route roles. -/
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
open Tile.Section4.U4.FanStructuralPositions
open Tile.Section4.U4.FanStructuralRouteOK

private def NoLo3Zm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t zm ≠ some (.north (.lo p s 3))

private theorem fork_zp_position : nbr (pos 31 1 0) zp = pos 31 1 1 := by decide
private theorem fork_yp_position : nbr (pos 31 1 0) yp = pos 31 2 0 := by decide

private theorem noLo3Zm_readerOther (p : Parity) (s : State) (b : Bool)
    (r : FanStructuralReader.Role) (hr : r ≠ .lu) :
    NoLo3Zm (readerTile p s b r) := by
  intro q st
  cases r <;> cases b <;> simp_all [readerTile,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s, g₁ ≠ .north (.lo p s 3))
    (h₂ : ∀ p s, g₂ ≠ .north (.lo p s 3)) :
    NoLo3Zm (tile2 d₁ g₁ d₂ g₂) := by
  intro p s
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s (Option.some.inj h)
  · exact fun h => h₂ p s (Option.some.inj h)
  · simp

private theorem noLo3Zm_startTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (startTile p s b) := by
  intro q st
  cases p <;> simp [startTile,tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (startSecondTile p s b) := by
  intro q st
  simp [startSecondTile,tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (bridgeStartTile p s b) := by
  intro q st
  simp [bridgeStartTile,tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (northCornerTile p s b) := by
  intro q st
  simp [northCornerTile,tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoLo3Zm (northRunTile p s b i) := by
  intro q st
  simp [northRunTile,tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro q st; simp [tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro q st; simp [tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoLo3Zm x.2 := by
  cases p
  · simp [rawStorePiece,noLo3Zm_startTile,noLo3Zm_bridgeStartTile,
      noLo3Zm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noLo3Zm_northRunTile false s b i
    · exact noLo3Zm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noLo3Zm_startTile,noLo3Zm_startSecondTile,
      noLo3Zm_bridgeStartTile,noLo3Zm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noLo3Zm_northRunTile true s b i
    · exact noLo3Zm_oddTerminal true s b (a,t) h

private theorem noLo3Zm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoLo3Zm t) :
    NoLo3Zm (changedStoreTile p s b q t) := by
  intro r st
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st

private theorem noLo3Zm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noLo3Zm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · intro r st; simp [storeBridge,tile2,zm,xm,xp,ym,yp,zp]
    · simpa only [hbridge] using noLo3Zm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noLo3Zm_changedStoreTile p s b q t ht

private theorem noLo3Zm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoLo3Zm (returnTile p s b i) := by
  intro q st
  simp only [returnTile]
  split_ifs <;> simp_all

private theorem noLo3Zm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoLo3Zm (changedReturnTile p s b i) := by
  intro q st
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noLo3Zm_returnTile p s b i q st

private theorem noLo3Zm_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals intro q st; simp [tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  intro q st
  simp [tile2,zm,xm,xp,ym,yp,zp]

private theorem noLo3Zm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noLo3Zm_changedReturnTile p s b i
    · intro q st; simp [returnBridge,tile2,zm,xm,xp,ym,yp,zp]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noLo3Zm_changedReturnTile p s b i

private theorem noLo3Zm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoLo3Zm t) :
    NoLo3Zm (changedLoTile p s b q t) := by
  intro r st
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht r st

private theorem noLo3Zm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noLo3Zm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoLo3Zm t := by
      cases p
      · exact noLo3Zm_evenLoTail false s b (q,t) (by simpa using hraw)
      · exact noLo3Zm_oddLoTail true s b (q,t) (by simpa using hraw)
    exact noLo3Zm_changedLoTile p s b q t ht

private theorem noLo3Zm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoLo3Zm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st
  simp only [excursionTile]
  split_ifs <;> simp

private theorem noLo3Zm_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoLo3Zm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st
  simp only [guideTile]
  split_ifs <;> simp

private theorem noLo3Zm_forkTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (forkTile p s b) := by
  intro q st
  simp [forkTile,zm,xm,xp,ym,yp,zp]

private theorem station_lo3_receiver (p : Parity) (s : State)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.north (.lo p s 3))) :
    t = readerTile p s false .lu := by
  obtain ⟨q,v,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hpair | hexc
        · rcases List.mem_append.mp hpair with hreader | hstore
          · obtain ⟨r,_,hr⟩ := List.mem_map.mp hreader
            have he : readerTile q v c r = t := congrArg Prod.snd hr
            rw [← he] at hf ⊢
            by_cases hrole : r = FanStructuralReader.Role.lu
            · subst r
              have hlabel : q = p ∧ v = s := by
                simpa [readerTile,zm,xp] using hf
              rcases hlabel with ⟨rfl,rfl⟩
              cases c <;> rfl
            · exact False.elim (noLo3Zm_readerOther q v c r hrole p s hf)
          · exact False.elim (noLo3Zm_nativeStorePiece q v c (x,t) hstore p s hf)
        · exact False.elim (noLo3Zm_excursionPiece q v c (x,t) hexc p s hf)
      · exact False.elim (noLo3Zm_nativeReturnPiece q v c (x,t) hreturn p s hf)
    · exact False.elim (noLo3Zm_guidePiece q (nextState v c) (x,t) hguide p s hf)
  · have he : t = forkTile q v c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noLo3Zm_forkTile q v c p s hf)

private theorem station_lo3_fibre (p : Parity) (s : State) :
    stationFamily.fibre zm (some (.north (.lo p s 3))) =
      {readerTile p s false .lu} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_lo3_receiver p s t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨?_,by simp [readerTile,zm,xp]⟩
    apply (mem_stationFamily_stock_iff _).mpr
    exact ⟨p,s,false,readerPos false .lu,by simp [stationPiece,nativeStationPiece,readerPiece]⟩

private theorem noLo3Zm_roleTile (p : Parity) (r : FanStructuralRouteRoles.Role) :
    NoLo3Zm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.north (.lo q st 3))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) zm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.north (.lo q st 3))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) zm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.north (.lo q st 3))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) zm
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.lo q st 3)) (by simp) (by intro j; simp)
        (by intro d l h; cases h) zm
      have hne : zm ≠ zp := by decide
      simpa [roleTile,headTile,hne] using hbase
  | tailFork => simp [roleTile,tailForkTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all

theorem canonical_nextLU_fibre (p : Parity) (s : State) :
    canonicalFanFamily.fibre zm (some (.north (.lo p s 3))) =
      {readerTile p s false .lu} := by
  have hr : routeRoleFamily.fibre zm (some (.north (.lo p s 3))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noLo3Zm_roleTile q r p s hf
  have hb : bfLauncherFamily.fibre zm (some (.north (.lo p s 3))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,zm] at hf
  simp only [canonicalFanFamily,Family.fibre_union]
  rw [hr,hb]
  simpa using station_lo3_fibre p s

theorem nextLU_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (forkTile p s b) zp ↔
      t = readerTile p (nextState s b) false .lu := by
  have hf := canonical_nextLU_fibre p (nextState s b)
  rw [Tile.ATAM.mem_incomingTiles]
  have hface : forkTile p s b zp =
      some (.north (.lo p (nextState s b) 3)) := by rfl
  rw [hface]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t zm = some (.north (.lo p (nextState s b) 3)) := by
      calc
        t zm = t zp.opposite := rfl
        _ = some g := hg
        _ = some (.north (.lo p (nextState s b) 3)) := he.symm
    have hm := Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre zm
        (some (.north (.lo p (nextState s b) 3))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hrecv⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.north (.lo p (nextState s b) 3),hrecv,rfl,hpos _⟩

/-- The nonfinal source fork sends its `zp` port to the next station's
bit-independent LU tile. The other live fork output is blocked by carry. -/
theorem fork_exit_nonfinal_guarded_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (occupied : Finset (Position 3))
    (hguide : nbr (pos 31 1 0) xm ∈ occupied)
    (hguard : pos 31 2 0 ∈ occupied)
    (hfresh : pos 31 1 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 31 1 0, forkTile p s b),zp,
        (pos 31 1 1, readerTile p (nextState s b) false .lu)⟩ := by
  refine ⟨fork_zp_position,hfresh,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (nextLU_receiver_iff S hstock hpos p s b t).trans Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      exact Or.inl hguide
    by_cases hy : d = yp
    · subst d
      left
      rw [fork_yp_position]
      exact hguard
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [forkTile,hm,hy,hd]

#print axioms canonical_nextLU_fibre
#print axioms fork_exit_nonfinal_guarded_localStep

private def NoResetYm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p key, t ym ≠ some (.resetStart p key)

private theorem noResetYm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoResetYm x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro q key
  cases r <;> simp [readerTile,ym,xm,xp,yp,zm,zp]

private theorem noResetYm_north_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : NorthPort) :
    NoResetYm (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  intro p key
  simp only [tile2]
  split_ifs <;> simp

private theorem noResetYm_startTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (startTile p s b) := by
  cases p <;> exact noResetYm_north_tile2 _ _ _ _

private theorem noResetYm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (startSecondTile p s b) := noResetYm_north_tile2 _ _ _ _

private theorem noResetYm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (bridgeStartTile p s b) := noResetYm_north_tile2 _ _ _ _

private theorem noResetYm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (northCornerTile p s b) := noResetYm_north_tile2 _ _ _ _

private theorem noResetYm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoResetYm (northRunTile p s b i) := noResetYm_north_tile2 _ _ _ _

private theorem noResetYm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoResetYm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noResetYm_north_tile2 _ _ _ _

private theorem noResetYm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoResetYm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noResetYm_north_tile2 _ _ _ _

private theorem noResetYm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoResetYm x.2 := by
  cases p
  · simp [rawStorePiece,noResetYm_startTile,noResetYm_bridgeStartTile,
      noResetYm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noResetYm_northRunTile false s b i
    · exact noResetYm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noResetYm_startTile,noResetYm_startSecondTile,
      noResetYm_bridgeStartTile,noResetYm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noResetYm_northRunTile true s b i
    · exact noResetYm_oddTerminal true s b (a,t) h

private theorem noResetYm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoResetYm t) :
    NoResetYm (changedStoreTile p s b q t) := by
  intro r key
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r key

private theorem noResetYm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoResetYm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noResetYm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · intro r key; simp [storeBridge,tile2,ym,xm,xp,yp,zm,zp]
    · simpa only [hbridge] using noResetYm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noResetYm_changedStoreTile p s b q t ht

private theorem noResetYm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoResetYm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q key
  simp only [excursionTile]
  split_ifs <;> simp

private theorem noResetYm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoResetYm (returnTile p s b i) := by
  intro q key
  simp only [returnTile]
  split_ifs <;> simp_all

private theorem noResetYm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoResetYm (changedReturnTile p s b i) := by
  intro q key
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noResetYm_returnTile p s b i q key

private theorem noResetYm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoResetYm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noResetYm_changedReturnTile p s b i
    · intro q key; simp [returnBridge,tile2,ym,xm,xp,yp,zm,zp]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noResetYm_changedReturnTile p s b i

private theorem noResetYm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoResetYm t) :
    NoResetYm (changedLoTile p s b q t) := by
  intro r key
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht r key

private theorem noResetYm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoResetYm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noResetYm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoResetYm t := by
      cases p
      · have hmem : (q,t) ∈ evenLoTail false s b := by simpa using hraw
        intro r key
        simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with h | h | h
        all_goals have htile := congrArg Prod.snd h
        all_goals simp only [Prod.snd] at htile
        all_goals rw [htile]
        all_goals simp [tile2,ym,xm,xp,yp,zm,zp]
      · have hmem : (q,t) ∈ oddLoTail true s b := by simpa using hraw
        intro r key
        simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hmem
        have ht := congrArg Prod.snd hmem
        simp only [Prod.snd] at ht
        rw [ht]
        simp [tile2,ym,xm,xp,yp,zm,zp]
    exact noResetYm_changedLoTile p s b q t ht

private theorem noResetYm_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoResetYm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q key
  simp only [guideTile]
  split_ifs <;> simp

private theorem noResetYm_forkTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (forkTile p s b) := by
  intro q key
  simp [forkTile,ym,xm,xp,yp,zm,zp]

private theorem station_noResetYm (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ stationPiece p s b) :
    NoResetYm x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hpair | hexc
        · rcases List.mem_append.mp hpair with hreader | hstore
          · exact noResetYm_readerPiece p s b x hreader
          · exact noResetYm_nativeStorePiece p s b x hstore
        · exact noResetYm_excursionPiece p s b x hexc
      · exact noResetYm_nativeReturnPiece p s b x hreturn
    · exact noResetYm_guidePiece p (nextState s b) x hguide
  · have he := List.mem_singleton.mp hfork
    subst x
    exact noResetYm_forkTile p s b

private theorem resetHead_face (p : Parity) :
    resetHeadTile p ym = some (.resetStart p .live) := by
  cases p <;> decide +revert

private theorem reset_role_receiver (p q : Parity)
    (r : FanStructuralRouteRoles.Role)
    (hf : roleTile q r ym = some (.resetStart p .live)) :
    roleTile q r = resetHeadTile p := by
  cases r with
  | tail i =>
      by_cases hi : i.val = 0
      · have he : i = ⟨0,by decide⟩ := Fin.ext hi
        subst i
        have hp : q = p := by
          change resetHeadTile q ym = some (.resetStart p .live) at hf
          rw [resetHead_face] at hf
          cases q <;> cases p <;> simp_all
        subst q
        rfl
      · simp only [roleTile,serialTile] at hf
        split_ifs at hf <;> simp_all [hi]
  | lowerFirst i =>
      exact False.elim (serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun j => .route q (.lowerEdge true j))
        (some (xm,.west q .entrance)) i (.resetStart p .live)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym hf)
  | lowerMiddle i =>
      exact False.elim (serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route q (.lowerStart false)) (fun j => .route q (.lowerEdge false j))
        (some (xm,.west q .entrance)) i (.resetStart p .live)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym hf)
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun j => .route q (.headEdge j))
        none i (.resetStart p .live) (by simp) (by intro j; simp)
        (by intro d l h; cases h) ym
      have hne : ym ≠ zp := by decide
      have hfbase : serialTile (headPoints (-1)) (-1,8,5)
          (.route q .upperStart) (fun j => .route q (.headEdge j))
          none i ym = some (.resetStart p .live) := by
        simpa [roleTile,headTile,hne] using hf
      exact False.elim (hbase hfbase)
  | tailFork => simp [roleTile,tailForkTile,ym,xm,xp,yp,zm,zp] at hf
  | west i => simp [roleTile,westTile,ym,xm,xp,yp,zm,zp] at hf
  | middleFork => simp [roleTile,middleForkTile,ym,xm,xp,yp,zm,zp] at hf
  | gate bay => simp [roleTile,gateTile,ym,xm,xp,yp,zm,zp] at hf

theorem canonical_resetHead_fibre (p : Parity) :
    canonicalFanFamily.fibre ym (some (.resetStart p .live)) =
      {resetHeadTile p} := by
  have hs : stationFamily.fibre ym (some (.resetStart p .live)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,s,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
    exact station_noResetYm q s b (x,t) hx p .live hf
  have hr : routeRoleFamily.fibre ym (some (.resetStart p .live)) =
      {resetHeadTile p} := by
    ext t
    rw [Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hf ⊢
      exact Finset.mem_singleton.mpr (reset_role_receiver p q r hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      refine ⟨Family.gen_mem_stock routeRoleFamily (p,.tail ⟨0,by decide⟩),?_⟩
      exact resetHead_face p
  have hb : bfLauncherFamily.fibre ym (some (.resetStart p .live)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    have hzm : ym ≠ zm := by decide
    have hxp : ym ≠ xp := by decide
    simp [bfLauncherTile,hzm,hxp] at hf
  simp only [canonicalFanFamily,Family.fibre_union]
  rw [hs,hb]
  simpa using hr

private def NoDormantYm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t ym ≠ some (.resetStart p (.dormant s))

private theorem noDormantYm_roleTile (p : Parity)
    (r : FanStructuralRouteRoles.Role) : NoDormantYm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.resetStart q (.dormant st))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.resetStart q (.dormant st))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.resetStart q (.dormant st))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.resetStart q (.dormant st)) (by simp) (by intro j; simp)
        (by intro d l h; cases h) ym
      have hne : ym ≠ zp := by decide
      simpa [roleTile,headTile,hne] using hbase
  | tailFork => simp [roleTile,tailForkTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all

theorem canonical_dormantReset_fibre (p : Parity) (s : State) :
    canonicalFanFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
  have hs : stationFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,u,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
    exact station_noResetYm q u b (x,t) hx p (.dormant s) hf
  have hr : routeRoleFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noDormantYm_roleTile q r p s hf
  have hb : bfLauncherFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    have hzm : ym ≠ zm := by decide
    have hxp : ym ≠ xp := by decide
    simp [bfLauncherTile,hzm,hxp] at hf
  simp only [canonicalFanFamily,Family.fibre_union]
  rw [hs,hr,hb]
  simp

theorem dormantReset_incoming_empty (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (p : Parity) (s : State) (b : Bool)
    (hnotdone : nextState s b ≠ .done) :
    Tile.ATAM.incomingTiles S (forkTile p s b) yp = ∅ := by
  ext t
  simp only [Finset.notMem_empty,iff_false]
  intro ht
  rw [Tile.ATAM.mem_incomingTiles] at ht
  obtain ⟨hstockt,hbond⟩ := ht
  have hface : forkTile p s b yp =
      some (.resetStart p (.dormant (nextState s b))) := by
    simp [forkTile,resetKey,hnotdone,yp,xm,zp]
  rw [hface] at hbond
  obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
  have hrecv : t ym = some (.resetStart p (.dormant (nextState s b))) := by
    calc
      t ym = t yp.opposite := rfl
      _ = some g := hg
      _ = some (.resetStart p (.dormant (nextState s b))) := he.symm
  have hm := Family.mem_fibre.mpr ⟨by simpa only [hstock] using hstockt,hrecv⟩
  rw [canonical_dormantReset_fibre] at hm
  exact Finset.notMem_empty t hm

/-- For a nonfinal source transition, the reset side needs a carried guard
only when its next state is `done`; otherwise the dormant reset port has no
canonical FAN receiver. -/
theorem fork_exit_nonfinal_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (occupied : Finset (Position 3))
    (hguide : nbr (pos 31 1 0) xm ∈ occupied)
    (hguard : nextState s b = .done → pos 31 2 0 ∈ occupied)
    (hfresh : pos 31 1 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 31 1 0, forkTile p s b),zp,
        (pos 31 1 1, readerTile p (nextState s b) false .lu)⟩ := by
  refine ⟨fork_zp_position,hfresh,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (nextLU_receiver_iff S hstock hpos p s b t).trans Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      exact Or.inl hguide
    by_cases hy : d = yp
    · subst d
      by_cases hdone : nextState s b = .done
      · left
        rw [fork_yp_position]
        exact hguard hdone
      · right
        rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
        exact dormantReset_incoming_empty S hstock p s b hdone
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [forkTile,hm,hy,hd]

theorem resetHead_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (hdone : nextState s b = .done) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (forkTile p s b) yp ↔
      t = resetHeadTile p := by
  have hf := canonical_resetHead_fibre p
  rw [Tile.ATAM.mem_incomingTiles]
  have hface : forkTile p s b yp = some (.resetStart p .live) := by
    simp [forkTile,resetKey,hdone,yp,xm,zp]
  rw [hface]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t ym = some (.resetStart p .live) := by
      calc
        t ym = t yp.opposite := rfl
        _ = some g := hg
        _ = some (.resetStart p .live) := he.symm
    have hm := Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre ym (some (.resetStart p .live)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hrecv⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.resetStart p .live,hrecv,rfl,hpos _⟩

/-- When the semantic successor is `done`, the fork's `yp` output enters the
live reset head. Carry blocks the unselected `zp` output. -/
theorem fork_exit_final_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (hdone : nextState s b = .done)
    (occupied : Finset (Position 3))
    (hguide : nbr (pos 31 1 0) xm ∈ occupied)
    (hguard : pos 31 1 1 ∈ occupied)
    (hfresh : pos 31 2 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 31 1 0, forkTile p s b),yp,
        (pos 31 2 0, resetHeadTile p)⟩ := by
  refine ⟨fork_yp_position,hfresh,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (resetHead_receiver_iff S hstock hpos p s b hdone t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      exact Or.inl hguide
    by_cases hz : d = zp
    · subst d
      left
      rw [fork_zp_position]
      exact hguard
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [forkTile,hm,hz,hd]

/-- The two source-selected fork exits use the actual driver destination.
The final branch carries the unused `zp` destination; a nonfinal branch
carries the unused `yp` destination only when the next state is `done`. -/
theorem fork_exit_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → nextState s b = .done)
    (occupied : Finset (Position 3))
    (hguide : nbr (pos 31 1 0) xm ∈ occupied)
    (hguard : (final = true ∨ nextState s b = .done) →
      (if final then pos 31 1 1 else pos 31 2 0) ∈ occupied)
    (hfresh : (if final then pos 31 2 0 else pos 31 1 1) ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 31 1 0, forkTile p s b),if final then yp else zp,
        (fanDriver p).exit s b final⟩ := by
  cases final
  · simpa [fanDriver] using fork_exit_nonfinal_localStep S hstock hpos p s b
      occupied hguide (by intro hdone; simpa using hguard (Or.inr hdone))
      (by simpa using hfresh)
  · simpa [fanDriver] using fork_exit_final_localStep S hstock hpos p s b
      (hlive rfl) occupied hguide (by simpa using hguard (Or.inl rfl))
      (by simpa using hfresh)

/-- The actual source prefix is all native station rows followed by the guide;
the fork is appended once after this prefix. -/
def forkPrefix (p : Parity) (s : State) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  nativeStationPiece p s b ++ guidePiece p (nextState s b)

def forkOccupied (p : Parity) (s : State) (b final : Bool) :
    Finset (Position 3) :=
  ((fanDriver p).carried s b final ∪ (fanDriver p).parent s b final) ∪
    ((forkPrefix p s b).map Prod.fst).toFinset

private theorem forkPrefix_station (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ forkPrefix p s b) :
    m ∈ stationPiece p s b := by
  change m ∈ forkPrefix p s b ++ [(pos 31 1 0,forkTile p s b)]
  exact List.mem_append_left _ hm

private theorem fork_guide_predecessor (p : Parity) (s : State) (b : Bool) :
    nbr (pos 31 1 0) xm ∈
      ((forkPrefix p s b).map Prod.fst).toFinset := by
  have hp : nbr (pos 31 1 0) xm = guidePos 62 := by decide
  rw [hp]
  have hm : (guidePos 62,guideTile p (nextState s b) (62 : Fin 63)) ∈
      guidePiece p (nextState s b) := by
    apply List.mem_map.mpr
    refine ⟨(62 : Fin 63),by simp,?_⟩
    simp [guidePos,guideIndex_eq 62 (by decide)]
  have hprefix : (guidePos 62,guideTile p (nextState s b) (62 : Fin 63)) ∈
      forkPrefix p s b := List.mem_append_right _ hm
  have hpos : guidePos 62 ∈ (forkPrefix p s b).map Prod.fst :=
    List.mem_map_of_mem hprefix
  simpa using hpos

private theorem fork_guard_carried (p : Parity) (s : State) (b final : Bool)
    (h : final = true ∨ nextState s b = .done) :
    (if final then pos 31 1 1 else pos 31 2 0) ∈
      (fanDriver p).carried s b final := by
  cases final
  · rcases h with h | hdone
    · cases h
    · simp [fanDriver,hdone]
  · simp [fanDriver]

private theorem fork_exit_fresh (p : Parity) (s : State) (b final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉
      forkOccupied p s b final := by
  have hexit : (if final then pos 31 2 0 else pos 31 1 1) ∉
      (stationPiece p s b).map Prod.fst := by
    cases final with
    | false => simpa [fanDriver] using driver_exit_not_mem p s b false
    | true => simpa [fanDriver] using driver_exit_not_mem p s b true
  have hprefix : (if final then pos 31 2 0 else pos 31 1 1) ∉
      ((forkPrefix p s b).map Prod.fst).toFinset := by
    intro hm
    have hlist : (if final then pos 31 2 0 else pos 31 1 1) ∈
        (forkPrefix p s b).map Prod.fst := by simpa using hm
    obtain ⟨m,hm,he⟩ := List.mem_map.mp hlist
    apply hexit
    exact List.mem_map.mpr ⟨m,forkPrefix_station p s b m hm,he⟩
  have hcarry : (if final then pos 31 2 0 else pos 31 1 1) ∉
      (fanDriver p).carried s b final := by
    cases final <;> cases b <;> simp [fanDriver,readGuard,pos] <;>
      split_ifs <;> simp [pos]
  have hparent : (if final then pos 31 2 0 else pos 31 1 1) ∉
      (fanDriver p).parent s b final := by
    cases final <;> simp [fanDriver,pos]
  simp only [forkOccupied,Finset.mem_union,not_or]
  exact ⟨⟨hcarry,hparent⟩,hprefix⟩

/-- The conditional fork certificate uses exactly the driver's carried and
parent positions plus cells of the source prefix before the fork. -/
theorem fork_exit_source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → nextState s b = .done) :
    LocalStepOK S (canonicalIndex S.tileSet) (forkOccupied p s b final)
      ⟨(pos 31 1 0,forkTile p s b),if final then yp else zp,
        (fanDriver p).exit s b final⟩ := by
  apply fork_exit_localStep S hstock hpos p s b final hlive
  · exact Finset.mem_union_right _ (fork_guide_predecessor p s b)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (fork_guard_carried p s b final h))
  · exact fork_exit_fresh p s b final

/-- The source-selected fork and exit form the two-move branch route, with
precisely the actual carried and parent blockers plus the preceding station
cells. -/
theorem fork_exit_branch_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → nextState s b = .done) :
    RouteOK S (canonicalIndex S.tileSet) (forkOccupied p s b final)
      [(pos 31 1 0,forkTile p s b),(fanDriver p).exit s b final] := by
  exact ⟨⟨if final then yp else zp,
    fork_exit_source_localStep S hstock hpos p s b final hlive⟩,trivial⟩

#print axioms canonical_resetHead_fibre
#print axioms fork_exit_nonfinal_localStep
#print axioms fork_exit_final_localStep
#print axioms fork_exit_localStep
#print axioms fork_exit_source_localStep
#print axioms fork_exit_branch_route

end Tile.Section4.U4.FanStructuralStationRoute
