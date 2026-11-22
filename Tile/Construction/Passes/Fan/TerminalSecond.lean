/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.TerminalSecondReceivers
public import Tile.Construction.Passes.Fan.TerminalFirst
public import Tile.Construction.Passes.Fan.TerminalSecondExclusion

@[expose] public section


/-! The second interior terminal fibre in the canonical FAN-local union.
The third terminal receiver is classified from the source native-store grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.TerminalSecond
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.TerminalSecondReceivers
open Tile.Construction.Passes.Fan.TerminalSecondExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The second terminal port identifies the native third terminal tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (receiveDir p) = some (.north (port p s b))) :
    t = (nextMove p s b).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noSecond q u c (x,t) hreader (receiveDir p) p s b hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noSecond q u c (x,t) he (receiveDir p) p s b hf)
      · exact False.elim (noSecond_nativeReturnPiece q u c (x,t) hr (receiveDir p) p s b hf)
    · exact False.elim (guide_noSecond q (nextState u c) (x,t) hg (receiveDir p) p s b hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noSecond_forkTile q u c (receiveDir p) p s b hf)

/-- The exact third terminal move occurs in its source station. -/
theorem next_mem_station (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(nextMove p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact next_mem_native p s b

/-- The station stock has exactly the third terminal receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre (receiveDir p) (some (.north (port p s b))) =
      {(nextMove p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨next_mem_station p s b,by cases p <;> simp [nextMove,rawNextMove,receiveDir,port,tile2,
        xp,xm,zp]⟩

/-- Shared launchers and release routes cannot receive the second terminal interior port. -/
private theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre (receiveDir p) (some (.north (port p s b))) =
      {(nextMove p s b).2} := by
  let e := receiveDir p
  let g : Option Label := some (.north (port p s b))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noSecond q r e p s b hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (port p s b)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b


open Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

/-- Direction of the second source terminal edge. -/
def out (_p : Parity) : Direction 3 := xp

/-- Incoming direction of the current second tile. -/
def back (p : Parity) : Direction 3 := if p then zp else xm

/-- The source current move is the already verified second terminal row. -/
def currentMove := Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove

private theorem second_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove p s b).1 ∉ occupied)
    (hback : (terminalMove p s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove p s b,out p,nextMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    cases p <;> fin_cases a <;>
      simp [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,nextMove,
          storeX,out,nbr,Position.translate,Direction.step,AxisSign.coefficient,xp,zm,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ (out p) (.north (port p s b))
    · cases p <;> simp [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalFirstReceivers.rawNextMove,out,port,tile2,ym,xp,xm,zp,
        zm]
    · cases p
      · exact canonical_fibre false s b
      · exact canonical_fibre true s b
  · intro e he
    by_cases hb : e = back p
    · subst e
      left
      have hprev : nbr (currentMove p s b).1 (back p) = (terminalMove p s b).1 := by
        funext a
        cases p <;> fin_cases a <;>
          simp [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,back,
              terminalMove,storeX,zp,xm,nbr,Position.translate,Direction.step,AxisSign.coefficient,
              ym,pos] <;> omega
      exact hprev.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp_all
                      [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
          Tile.Construction.Passes.Fan.TerminalFirstReceivers.rawNextMove,tile2,out,back]

/-- Even second terminal row moves east to the evenJog-1 receiver. -/
theorem localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove false s b).1 ∉ occupied) (hback : (terminalMove false s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove false s b,xp,nextMove false s b⟩ :=
  second_localStep S hstock hpos false s b occupied hfresh hback

/-- Odd second terminal row moves east to the oddRepair-1 receiver. -/
theorem localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove true s b).1 ∉ occupied) (hback : (terminalMove true s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove true s b,xp,nextMove true s b⟩ :=
  second_localStep S hstock hpos true s b occupied hfresh hback

/-- Prefix before consuming the second terminal tile: the first terminal tile
has joined the store bridge and complete run prefix. -/
def occupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  insert (terminalMove p s b).1 (Tile.Construction.Passes.Fan.TerminalFirst.occupied p s b)

/-- The third tile has x distinct from every earlier occupied source row. -/
theorem next_vacant (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).1 ∉ occupied p s b := by
  have hn (y z : Int) : (nextMove p s b).1 ≠ pos (storeX p) y z := by
    intro he
    have h := congrFun he (0 : Fin 3)
    cases p
    · change (2 : Int) = 0 at h; omega
    · change (0 : Int) = -1 at h; omega
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
  exact hn _ _ he.symm

/-- Source-prefix geometry discharges the even second interior step. -/
theorem source_localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied false s b)
      ⟨currentMove false s b,xp,nextMove false s b⟩ :=
  localStep_even S hstock hpos s b _ (next_vacant false s b) (Finset.mem_insert_self _ _)

/-- Source-prefix geometry discharges the odd second interior step. -/
theorem source_localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied true s b)
      ⟨currentMove true s b,xp,nextMove true s b⟩ :=
  localStep_odd S hstock hpos s b _ (next_vacant true s b) (Finset.mem_insert_self _ _)

#print axioms localStep_even
#print axioms localStep_odd
#print axioms source_localStep_even
#print axioms source_localStep_odd
end Tile.Construction.Passes.Fan.TerminalSecond
