/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreBridgeExclusion
public import Tile.Construction.Passes.Fan.ReaderJoint

@[expose] public section


/-! The last-run-to-bridge step in the canonical FAN-local union.
Its receiving store-bridge tile is decoded from the native-store source grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreBridge
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreBridgeReceivers
open Tile.Construction.Passes.Fan.StoreBridgeExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The incoming bridge-zero face identifies the native store-bridge tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t ym = some (.north (.bridge (transition p s b) 0 false))) :
    t = (storeBridge p s b).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noBridgeZero q u c (x,t) hreader _ _ hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noBridgeZero q u c (x,t) he _ (transition p s b) hf)
      · exact False.elim (noBridgeZero_nativeReturnPiece q u c (x,t) hr _ (transition p s b) hf)
    · exact False.elim (guide_noBridgeZero q (nextState u c) (x,t) hg _ (transition p s b) hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noBridgeZero_forkTile q u c _ (transition p s b) hf)

/-- The exact store-bridge move occurs in its source station. -/
theorem bridge_mem_station (p : Parity) (s : State) (b : Bool) :
    (storeBridge p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(storeBridge p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact bridge_mem_native p s b

/-- The station stock has exactly the store-bridge receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre ym (some (.north (.bridge (transition p s b) 0 false))) =
      {(storeBridge p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨bridge_mem_station p s b,by simp [storeBridge,tile2,ym,yp]⟩

/-- Shared launchers and release routes cannot receive the incoming bridge-zero port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre ym (some (.north (.bridge (transition p s b) 0 false))) =
      {(storeBridge p s b).2} := by
  let e := ym
  let g : Option Label := some (.north (.bridge (transition p s b) 0 false))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noBridgeZero q r e (transition p s b) hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.bridge (transition p s b) 0 false)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b


open Tile.Construction.Passes.Fan.NorthRunReceivers

/-- The patched final run row leads to the inserted store bridge. The next
bridge-to-terminal edge is outside this theorem. -/
theorem bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (storeBridge p s b).1 ∉ occupied)
    (hback : pos (storeX p) (sourceStoreY (output s b).1 - 2) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨nativeRunMove p s b (lastIndex s b),yp,storeBridge p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (nativeRunMove p s b (lastIndex s b)).1 yp = (storeBridge p s b).1
    rw [last_position]
    funext a
    fin_cases a <;>
      simp [storeBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,yp,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ yp (.north (.bridge (transition p s b) 0 false))
    · rw [last_tile]
      simp [tile2,yp,ym]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = ym
    · subst e
      left
      change nbr (nativeRunMove p s b (lastIndex s b)).1 ym ∈ occupied
      simpa only [last_predecessor] using hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      change (nativeRunMove p s b (lastIndex s b)).2 e = none
      rw [last_tile]
      simp [tile2,hb,he]

/-- The bridge lies beyond every earlier run position, hence is vacant at
the cut immediately before the final run row is consumed. -/
theorem bridge_vacant (p : Parity) (s : State) (b : Bool) :
    (storeBridge p s b).1 ∉ Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b
        (lastIndex s b).val := by
  have h := Tile.Construction.Passes.Fan.NorthRunRoute.next_vacant p b (lastIndex s b).val
  have he : runPos p b ((lastIndex s b).val+1) = (storeBridge p s b).1 := by
    have hn := count_two b (output s b).1
    have hend := run_end b (output s b).1
    funext a
    fin_cases a <;> simp [runPos,lastIndex,storeBridge,pos] <;> omega
  simpa only [he] using h

/-- The Y−2 source run predecessor belongs to the actual earlier-row prefix. -/
theorem predecessor_occupied (p : Parity) (s : State) (b : Bool) :
    pos (storeX p) (sourceStoreY (output s b).1 - 2) 2 ∈
      Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b (lastIndex s b).val := by
  have h := Tile.Construction.Passes.Fan.NorthRunRoute.previous_occupied p b (lastIndex s b).val
  change nbr (nativeRunMove p s b (lastIndex s b)).1 ym ∈ _ at h
  simpa only [last_predecessor] using h

/-- Source prefix positions discharge target vacancy and the actual Y−2
blocker for the final-run-to-bridge step. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b (lastIndex s b).val)
      ⟨nativeRunMove p s b (lastIndex s b),yp,storeBridge p s b⟩ := by
  exact bridge_localStep S hstock hpos p s b _
    (bridge_vacant p s b) (predecessor_occupied p s b)

#print axioms canonical_fibre
#print axioms bridge_localStep
#print axioms source_localStep
end Tile.Construction.Passes.Fan.StoreBridge
