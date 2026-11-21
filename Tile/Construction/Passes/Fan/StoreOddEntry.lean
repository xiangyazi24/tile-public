/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreStartExclusion
public import Tile.Construction.Passes.Fan.ReaderJoint

@[expose] public section


/-! The odd SA→SA2 westward store step in the canonical FAN-local union.
Its receiving ground tile is decoded from the native-store source grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreOddEntry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart Tile.Construction.Passes.Fan.StoreStartExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The odd SA→SA2 port identifies the second ground tile
in the north17-patched native store. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 xp = some (.north (.store (transition p s b) .saSa2))) :
    x.2 = startSecondTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = startSecondTile p s b := by
    subst x
    have hfraw := changed_face q u c a t xp (transition p s b) .saSa2 hf
    have he := raw_receiver p q s u b c .saSa2 (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change a = pos (-1) (sourceStartY b) 0 at ha
    change t = startSecondTile p s b at ht
    subst a; subst t
    exact changed_low q u c b _ rfl _
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,xp,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The exact odd second-start move survives north17 translation and patching. -/
theorem second_mem_native (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    (pos (-1) (sourceStartY b) 0,startSecondTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos (-1) (sourceStartY b) 0,startSecondTile p s b) ∈
      rawStorePiece p s b := by subst p; simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos (-1) (sourceStartY b) 0 ≠
      pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  have hshift : northShift (sourceStoreY (output s b).1)
      (pos (-1) (sourceStartY b) 0) = pos (-1) (sourceStartY b) 0 := by
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hz,hshift,changed_low p s b b (pos (-1) (sourceStartY b) 0) rfl]


/-- The odd SA→SA2 receiving face identifies the native odd second-start tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xp = some (.north (.store (transition p s b) .saSa2))) :
    t = startSecondTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noStart q u c (x,t) hreader _ _ _ hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noStart q u c (x,t) he _ (transition p s b) .saSa2 hf)
      · exact False.elim (noStart_nativeReturnPiece q u c (x,t) hr _ (transition p s b) .saSa2 hf)
    · exact False.elim (guide_noStart q (nextState u c) (x,t) hg _ (transition p s b) .saSa2 hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noStart_forkTile q u c _ (transition p s b) .saSa2 hf)

/-- The exact odd second-start move occurs in its source station. -/
theorem second_mem_station (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    startSecondTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos (-1) (sourceStartY b) 0,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact second_mem_native p s b hp

/-- The station stock has exactly the odd second-start receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    stationFamily.fibre xp (some (.north (.store (transition p s b) .saSa2))) =
      {startSecondTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨second_mem_station p s b hp,by simp [startSecondTile,tile2,zp,zm,transitionOf]⟩

/-- Shared launchers and release routes cannot receive the odd SA→SA2 store port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    canonicalFanFamily.fibre xp (some (.north (.store (transition p s b) .saSa2))) =
      {startSecondTile p s b} := by
  let e := xp
  let g : Option Label := some (.north (.store (transition p s b) .saSa2))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noStart q r e (transition p s b) .saSa2 hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.store (transition p s b) .saSa2)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b hp


/-- Odd store start moves west once before lifting. This source edge is
required by nativeStorePiece_route and the structural driver route field. -/
theorem oddEntry_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos (-1) (sourceStartY b) 0 ∉ occupied)
    (hback : nbr (pos 0 (sourceStartY b) 0) xp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 0 (sourceStartY b) 0,startTile true s b),xm,
        (pos (-1) (sourceStartY b) 0,startSecondTile true s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (pos 0 (sourceStartY b) 0) xm = pos (-1) (sourceStartY b) 0
    cases b <;> decide
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xm (.north (.store (transition true s b) .saSa2))
    · simp [startTile,tile2,xp,xm,transitionOf]
    · exact canonical_fibre true s b rfl
  · intro e he
    by_cases hb : e = xp
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [startTile,tile2,hb,he]

#print axioms canonical_fibre
#print axioms oddEntry_localStep
end Tile.Construction.Passes.Fan.StoreOddEntry
