/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreStartExclusion
public import Tile.Construction.Passes.Fan.ReaderJoint

@[expose] public section


/-! The SA→SB upward store step in the canonical FAN-local union.
Its receiving bridge tile is decoded from the native-store source grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreLift
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart Tile.Construction.Passes.Fan.StoreStartExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The SA→SB receiving face identifies the native bridge-start tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.north (.store (transition p s b) .saSb))) :
    t = bridgeStartTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noStart q u c (x,t) hreader _ _ _ hf)
          · exact native_lift_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noStart q u c (x,t) he _ (transition p s b) .saSb hf)
      · exact False.elim (noStart_nativeReturnPiece q u c (x,t) hr _ (transition p s b) .saSb hf)
    · exact False.elim (guide_noStart q (nextState u c) (x,t) hg _ (transition p s b) .saSb hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noStart_forkTile q u c _ (transition p s b) .saSb hf)

/-- The exact bridge-start move occurs in its source station. -/
theorem lift_mem_station (p : Parity) (s : State) (b : Bool) :
    bridgeStartTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos (storeX p) (sourceStartY b) 1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact lift_mem_native p s b

/-- The station stock has exactly the bridge-start receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre zm (some (.north (.store (transition p s b) .saSb))) =
      {bridgeStartTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨lift_mem_station p s b,by simp [bridgeStartTile,tile2,zp,zm,transitionOf]⟩

/-- Shared launchers and release routes cannot receive the SA→SB store port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zm (some (.north (.store (transition p s b) .saSb))) =
      {bridgeStartTile p s b} := by
  let e := zm
  let g : Option Label := some (.north (.store (transition p s b) .saSb))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noStart q r e (transition p s b) .saSb hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.store (transition p s b) .saSb)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b


/-- One source store lift from the parity-selected ground tile to its
vertical bridge. This is consumed by the native-store route composition. -/
theorem storeLift_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos (storeX p) (sourceStartY b) 1 ∉ occupied)
    (hback : nbr (pos (storeX p) (sourceStartY b) 0) xp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 0,
          if p then startSecondTile p s b else startTile p s b),zp,
        (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 0) zp =
      pos (storeX p) (sourceStartY b) 1
    cases p <;> cases b <;> decide
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ zp (.north (.store (transition p s b) .saSb))
    · cases p <;> simp [startTile,startSecondTile,tile2,xp,xm,zp,transitionOf]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = xp
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp [startTile,startSecondTile,tile2,hb,he]

#print axioms station_receiver
#print axioms canonical_fibre
#print axioms storeLift_localStep
end Tile.Construction.Passes.Fan.StoreLift
