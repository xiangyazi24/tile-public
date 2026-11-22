/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.TerminalTailExclusion
public import Tile.Construction.Passes.Fan.TerminalSecond

@[expose] public section


/-! The terminal suffix fibre in the canonical FAN-local union.
The native terminal suffix receiver is classified from the source native-store grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.TerminalTail
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.TerminalTailReceivers
open Tile.Construction.Passes.Fan.TerminalTailExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The terminal suffix port identifies the native terminal suffix tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (receiveDir p k) = some (.north (port p s b k))) :
    t = (nextMove p s b k).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noTail q u c (x,t) hreader (receiveDir p k) p s b k hf)
          · exact native_receiver p q s u b c k hk (x,t) hstore hf
        · exact False.elim (excursion_noTail q u c (x,t) he (receiveDir p k) p s b k hf)
      · exact False.elim (noTail_nativeReturnPiece q u c (x,t) hr (receiveDir p k) p s b k hf)
    · exact False.elim (guide_noTail q (nextState u c) (x,t) hg (receiveDir p k) p s b k hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noTail_forkTile q u c (receiveDir p k) p s b k hf)

/-- The exact native terminal suffix move occurs in its source station. -/
theorem next_mem_station (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    (nextMove p s b k).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(nextMove p s b k).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact next_mem_native p s b k hk

/-- The station stock has exactly the native terminal suffix receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    stationFamily.fibre (receiveDir p k) (some (.north (port p s b k))) =
      {(nextMove p s b k).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b k hk t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨next_mem_station p s b k hk,?_⟩
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals simp [nextMove,rawNextMove,changedStoreTile,receiveDir,port,tile2,xp,xm,yp,ym,zp,zm]

/-- Shared launchers and release routes cannot receive the terminal suffix port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    canonicalFanFamily.fibre (receiveDir p k) (some (.north (port p s b k))) =
      {(nextMove p s b k).2} := by
  let e := receiveDir p k
  let g : Option Label := some (.north (port p s b k))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noTail q r e p s b k hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (port p s b k)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b k hk

/-- Current source tile for each remaining terminal edge. -/
def currentMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  if k = 0 then Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove p s b
  else nextMove p s b (k - 1)

/-- Earlier terminal predecessor needed as the non-output blocker. -/
def backMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  if k = 0 then Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove p s b
  else if k = 1 then Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove p s b
  else nextMove p s b (k - 2)

/-- Remaining odd horizontal edges precede the final vertical drop. -/
def out (p : Parity) (k : Nat) : Direction 3 :=
  if p && decide (k < 2) then xp else zm

/-- Third rows receive west; subsequent even rows receive above. -/
def back (p : Parity) (k : Nat) : Direction 3 :=
  if p || decide (k = 0) then xm else zp

/-- Each remaining terminal edge has its actual patched native target.
This is the terminal-suffix local certificate consumed by nativeStorePiece_route. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p)
    (occupied : Finset (Position 3))
    (hfresh : (nextMove p s b k).1 ∉ occupied)
    (hback : (backMove p s b k).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove p s b k,out p k,nextMove p s b k⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals funext a; fin_cases a <;>
      simp [currentMove,nextMove,rawNextMove,northShift,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,out,nbr,Position.translate,
        Direction.step,AxisSign.coefficient,xp,zm,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ (out p k) (.north (port p s b k))
    · cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
      all_goals interval_cases k
      all_goals simp [currentMove,nextMove,rawNextMove,changedStoreTile,storeX,pos,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
            Tile.Construction.Passes.Fan.TerminalSecondReceivers.rawNextMove,
        out,port,tile2,ym,yp,xp,xm,zp,zm]
    · have he : (out p k).opposite = receiveDir p k := by
        cases p <;> by_cases h : k < 2 <;> simp [out,receiveDir,h,xp,xm,zp,zm,Direction.opposite,
            AxisSign.opposite]
      rw [he]
      exact canonical_fibre p s b k hk
  · intro e he
    by_cases hb : e = back p k
    · subst e
      left
      have hp : nbr (currentMove p s b k).1 (back p k) = (backMove p s b k).1 := by
        cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
        all_goals interval_cases k
        all_goals funext a; fin_cases a <;>
          simp [currentMove,backMove,nextMove,rawNextMove,northShift,
            Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
                Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
            back,nbr,Position.translate,Direction.step,AxisSign.coefficient,xm,zp,pos] <;> omega
      exact hp.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
      all_goals interval_cases k
      all_goals simp_all [currentMove,nextMove,rawNextMove,changedStoreTile,storeX,pos,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
            Tile.Construction.Passes.Fan.TerminalSecondReceivers.rawNextMove,
        tile2,out,back,xp,xm,yp,ym,zp,zm]

#print axioms canonical_fibre
#print axioms localStep
end Tile.Construction.Passes.Fan.TerminalTail
