/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ExcursionEntranceExclusion
public import Tile.Construction.Passes.Fan.ExcursionJoint
public import Tile.Construction.Passes.Fan.TerminalTailRoute

@[expose] public section


/-! Exact patched-store to excursion entrance handoff for the station route.
The source output is on zm and its sole canonical FAN-local receiver is the
first excursion tile on zp. The source above-neighbour is already occupied. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ExcursionEntrance
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralGuide (toward)
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.ExcursionReceivers
open Tile.Construction.Passes.Fan.ExcursionEntranceExclusion
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Every source output has an excursion first vertex. -/
theorem length_pos (w : Output) : 0 < (excursionPoints w).length := by decide +revert

def firstIndex (w : Output) : Fin (excursionPoints w).length := ⟨0,length_pos w⟩

/-- The source excursion begins immediately below the patched DST. -/
theorem first_point (w : Output) :
    excursionPoint w (firstIndex w) = (2,storedY w.1,-1) := by decide +revert

/-- The entrance port can occur only as the incoming face at index zero. -/
theorem receiver_zero (p : Parity) (s : State) (b : Bool)
    (j : Fin (excursionPoints (output s b)).length)
    (hf : excursionTile p s b j zp = some (.excursion p s b .entrance)) : j.val = 0 := by
  simp only [excursionTile] at hf
  split_ifs at hf
  · have he := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg (portCode (excursionPoints (output s b)).length) he
    rw [portCode_incoming (output s b) j] at hc
    exact hc
  · have he := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg (portCode (excursionPoints (output s b)).length) he
    rw [portCode_outgoing (output s b) j] at hc
    change j.val + 1 = 0 at hc
    omega

/-- The first source tile receives the entrance on zp. -/
theorem first_face (p : Parity) (s : State) (b : Bool) :
    excursionTile p s b (firstIndex (output s b)) zp = some (.excursion p s b .entrance) := by
  have hd : toward (excursionPoint (output s b) (firstIndex (output s b)))
      (predecessor (output s b) (firstIndex (output s b))) = zp := by
    rw [first_point]
    simp [predecessor,firstIndex,toward,zp]
    omega
  rw [← hd,incoming_face]
  simp [incoming,firstIndex]

/-- The station stock selects the actual first excursion tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zp = some (.excursion p s b .entrance)) :
    t = excursionTile p s b (firstIndex (output s b)) := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noExcEntrance_readerPiece q u c (x,t) hreader p s b hf)
          · exact False.elim (noExcEntrance_nativeStorePiece q u c (x,t) hstore p s b hf)
        · obtain ⟨j,_,ht⟩ := List.mem_map.mp he
          have heq := congrArg Prod.snd ht
          change excursionTile q u c j = t at heq
          rw [← heq] at hf ⊢
          obtain ⟨hq,hu,hc⟩ := receiver_label q p u s c b j zp .entrance hf
          subst q; subst u; subst c
          have hj : j = firstIndex (output s b) := Fin.ext (receiver_zero p s b j hf)
          subst j
          rfl
      · exact False.elim (noExcEntrance_nativeReturnPiece q u c (x,t) hr p s b hf)
    · exact False.elim (guide_noExcEntrance q (nextState u c) (x,t) hg p s b hf)
  · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
    change t = forkTile q u c at he
    rw [he] at hf
    exact False.elim (noExcEntrance_forkTile q u c p s b hf)

/-- Exact receiving fibre in the canonical FAN-local union. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zp (some (.excursion p s b .entrance)) =
      {excursionTile p s b (firstIndex (output s b))} := by
  have hs : stationFamily.fibre zp (some (.excursion p s b .entrance)) =
      {excursionTile p s b (firstIndex (output s b))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.ExcursionJoint.excursion_mem_station p s b _,
          first_face p s b⟩
  have hr : routeRoleFamily.fibre zp (some (.excursion p s b .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noExcEntrance q r p s b hf
  have hb : bfLauncherFamily.fibre zp (some (.excursion p s b .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union,hs,hr,hb,
      Finset.union_empty]

/-- First excursion move at the source entrance coordinate. -/
def entryMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 2 (storedY (output s b).1) (-1),excursionTile p s b (firstIndex (output s b)))

/-- The patched final DST is the terminal suffix's last target. -/
def storeLast (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove p s b
      (Tile.Construction.Passes.Fan.TerminalTailReceivers.count p - 1)

/-- The store-to-excursion edge with the actual native source tile. -/
theorem entry_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (entryMove p s b).1 ∉ occupied)
    (hback : pos 2 (storedY (output s b).1) 1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeLast p s b,zm,entryMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    cases p <;> fin_cases a <;>
      simp [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
        entryMove,northShift,nbr,Position.translate,Direction.step,AxisSign.coefficient,zm,pos]
    all_goals cases (output s b).1 <;> rfl
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ zm (.excursion p s b .entrance)
    · cases p <;> simp [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
        changedStoreTile,storeX,pos,tile2,zp,zm,yp,ym,xp]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = zp
    · subst e
      left
      have hp : nbr (storeLast p s b).1 zp = pos 2 (storedY (output s b).1) 1 := by
        funext a
        cases p <;> fin_cases a <;>
          simp [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
                Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
            northShift,nbr,Position.translate,Direction.step,AxisSign.coefficient,zp,pos]
        all_goals cases (output s b).1 <;> rfl
      exact hp.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp_all [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
        changedStoreTile,storeX,pos,tile2,zp,zm,yp,ym,xp]

#print axioms canonical_fibre
#print axioms entry_localStep
end Tile.Construction.Passes.Fan.ExcursionEntrance
