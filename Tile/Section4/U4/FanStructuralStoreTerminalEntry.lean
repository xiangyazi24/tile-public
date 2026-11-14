/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralStoreTerminalEntryReceivers
public import Tile.Section4.U4.FanStructuralReaderJoint
public import Tile.Section4.U4.FanStructuralStoreTerminalEntryExclusion

@[expose] public section


/-! The bridge-to-first-terminal step in the canonical FAN-local union.
Its receiving first-terminal tile is decoded from the native-store source grammar. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FanStructuralStoreTerminalEntry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralStoreTerminalEntryReceivers Tile.Section4.U4.FanStructuralStoreTerminalEntryExclusion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory

/-- The outgoing bridge-zero face identifies the native first-terminal tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t ym = some (.north (.bridge (transition p s b) 0 true))) :
    t = terminalTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noBridgeTrue q u c (x,t) hreader _ _ hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noBridgeTrue q u c (x,t) he _ (transition p s b) hf)
      · exact False.elim (noBridgeTrue_nativeReturnPiece q u c (x,t) hr _ (transition p s b) hf)
    · exact False.elim (guide_noBridgeTrue q (nextState u c) (x,t) hg _ (transition p s b) hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noBridgeTrue_forkTile q u c _ (transition p s b) hf)

/-- The exact first-terminal move occurs in its source station. -/
theorem terminal_mem_station (p : Parity) (s : State) (b : Bool) :
    terminalTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(terminalMove p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact terminal_mem_native p s b

/-- The station stock has exactly the first-terminal receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre ym (some (.north (.bridge (transition p s b) 0 true))) =
      {terminalTile p s b} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨terminal_mem_station p s b,by cases p <;> simp [terminalTile,tile2,ym,yp,xp,zm]⟩

/-- Shared launchers and release routes cannot receive the outgoing bridge-zero port. -/
private theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre ym (some (.north (.bridge (transition p s b) 0 true))) =
      {terminalTile p s b} := by
  let e := ym
  let g : Option Label := some (.north (.bridge (transition p s b) 0 true))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noBridgeTrue q r e (transition p s b) hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.bridge (transition p s b) 0 true)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b


open Tile.Section4.U4.FanStructuralNorthRunReceivers
open Tile.Section4.U4.FanStructuralStoreBridgeReceivers

/-- Even first-terminal receiving fibre: the native tile turns east. -/
theorem canonical_fibre_even (s : State) (b : Bool) :
    canonicalFanFamily.fibre ym (some (.north (.bridge (transition false s b) 0 true))) =
      {terminalTile false s b} := canonical_fibre false s b

/-- Odd first-terminal receiving fibre: the native tile turns down. -/
theorem canonical_fibre_odd (s : State) (b : Bool) :
    canonicalFanFamily.fibre ym (some (.north (.bridge (transition true s b) 0 true))) =
      {terminalTile true s b} := canonical_fibre true s b

private theorem terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (terminalMove p s b).1 ∉ occupied)
    (hback : pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge p s b,yp,terminalMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    fin_cases a <;>
      simp [storeBridge,terminalMove,nbr,Position.translate,Direction.step,AxisSign.coefficient,yp,pos] <;> omega
  · apply FanStructuralExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ yp (.north (.bridge (transition p s b) 0 true))
    · simp [storeBridge,tile2,yp,ym]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = ym
    · subst e
      left
      have hprev : nbr (storeBridge p s b).1 ym =
          pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := by
        funext a
        fin_cases a <;>
          simp [storeBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,ym,pos] <;> omega
      exact hprev.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [storeBridge,tile2,hb,he]

/-- Even bridge-to-first-terminal edge, with the last run row blocking ym. -/
theorem localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (terminalMove false s b).1 ∉ occupied)
    (hback : pos 0 (sourceStoreY (output s b).1 - 1) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge false s b,yp,terminalMove false s b⟩ :=
  terminal_localStep S hstock hpos false s b occupied hfresh hback

/-- Odd bridge-to-first-terminal edge, whose target retains its downward output. -/
theorem localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (terminalMove true s b).1 ∉ occupied)
    (hback : pos (-1) (sourceStoreY (output s b).1 - 1) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge true s b,yp,terminalMove true s b⟩ :=
  terminal_localStep S hstock hpos true s b occupied hfresh hback

private theorem terminal_vacant (p : Parity) (s : State) (b : Bool) :
    (terminalMove p s b).1 ∉ FanStructuralNorthRunRoute.occupied p b (northRunCount b (output s b).1) := by
  have h := FanStructuralNorthRunRoute.next_vacant p b (northRunCount b (output s b).1)
  have he : runPos p b (northRunCount b (output s b).1 + 1) = (terminalMove p s b).1 := by
    have hend := run_end b (output s b).1
    funext a
    fin_cases a <;> simp [runPos,terminalMove,pos] <;> omega
  simpa only [he] using h

private theorem last_occupied (p : Parity) (s : State) (b : Bool) :
    pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∈
      FanStructuralNorthRunRoute.occupied p b (northRunCount b (output s b).1) := by
  apply Finset.mem_insert_of_mem
  refine Finset.mem_image.mpr ⟨(lastIndex s b).val,Finset.mem_range.mpr (lastIndex s b).isLt,?_⟩
  exact last_position p s b

/-- Source prefix geometry discharges both premises for the even terminal entry. -/
theorem source_localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (FanStructuralNorthRunRoute.occupied false b (northRunCount b (output s b).1))
      ⟨storeBridge false s b,yp,terminalMove false s b⟩ :=
  localStep_even S hstock hpos s b _ (terminal_vacant false s b) (last_occupied false s b)

/-- Source prefix geometry discharges both premises for the odd terminal entry. -/
theorem source_localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (FanStructuralNorthRunRoute.occupied true b (northRunCount b (output s b).1))
      ⟨storeBridge true s b,yp,terminalMove true s b⟩ :=
  localStep_odd S hstock hpos s b _ (terminal_vacant true s b) (last_occupied true s b)

#print axioms canonical_fibre_even
#print axioms canonical_fibre_odd
#print axioms localStep_even
#print axioms localStep_odd
#print axioms source_localStep_even
#print axioms source_localStep_odd
end Tile.Section4.U4.FanStructuralStoreTerminalEntry
