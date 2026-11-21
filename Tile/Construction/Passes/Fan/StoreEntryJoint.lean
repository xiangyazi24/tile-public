/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreEntryExclusion
public import Tile.Construction.Passes.Fan.ReaderJoint

@[expose] public section


/-! The reader-to-store entry fibre in the canonical FAN-local union.
The start receiver is classified from the source native-store grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreEntryJoint
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreReceivers Tile.Construction.Passes.Fan.StoreEntryExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The SA receiving face in a station identifies the native-store start tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xp = some (.north (.sa p s b))) :
    t = startTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noSA_xp q p u s c b (x,t) hreader hf)
          · exact nativeStore_sa_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noSA q u c (x,t) he _ p s b hf)
      · exact False.elim (noSA_nativeReturnPiece q u c (x,t) hr _ p s b hf)
    · exact False.elim (guide_noSA q (nextState u c) (x,t) hg _ p s b hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noSA_forkTile q u c _ p s b hf)

/-- The exact native-store start occurs in its source station. -/
theorem start_mem_station (p : Parity) (s : State) (b : Bool) :
    startTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos 0 (sourceStartY b) 0,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact start_mem_native p s b

/-- The station stock has exactly the source native-store entry receiver. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre xp (some (.north (.sa p s b))) =
      {startTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨start_mem_station p s b,by cases p <;> simp [startTile,tile2,xp,xm,zp]⟩

/-- Shared launchers and release routes cannot receive the store-entry SA port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre xp (some (.north (.sa p s b))) =
      {startTile p s b} := by
  let e := xp
  let g : Option Label := some (.north (.sa p s b))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noSA q r e p s b hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.sa p s b)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b


#print axioms station_receiver
#print axioms canonical_fibre
end Tile.Construction.Passes.Fan.StoreEntryJoint
