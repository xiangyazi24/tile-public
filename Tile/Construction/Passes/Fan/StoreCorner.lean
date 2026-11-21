/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreLift

@[expose] public section


/-! The SB→SC upward store step in the canonical FAN-local union.
Its receiving north-corner tile is decoded from the native-store source grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreCorner
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart Tile.Construction.Passes.Fan.StoreStartExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The SB→SC upward port receives precisely the original north-corner tile
in the north17-patched native store. -/
theorem native_corner_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 zm = some (.north (.store (transition p s b) .sbSc))) :
    x.2 = northCornerTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = northCornerTile p s b := by
    subst x
    have hfraw := changed_face q u c a t zm (transition p s b) .sbSc hf
    have he := raw_receiver p q s u b c .sbSc (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change a = pos (storeX p) (sourceStartY b) 2 at ha
    change t = northCornerTile p s b at ht
    subst a; subst t
    exact changed_low q u c b _ rfl _
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,zm,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The exact north-corner move survives north17 translation and patching. -/
theorem corner_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b) ∈
      rawStorePiece p s b := by cases p <;> simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos (storeX p) (sourceStartY b) 2 ≠
      pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b = sourceStoreY (output s b).1 at h
    have hne : sourceStartY b ≠ sourceStoreY (output s b).1 := by
      cases (output s b).1 <;> cases b <;> decide
    exact hne h
  have hshift : northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStartY b) 2) = pos (storeX p) (sourceStartY b) 2 := by
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hz,hshift,changed_low p s b b (pos (storeX p) (sourceStartY b) 2) rfl]

/-- The SB→SC receiving face identifies the native north-corner tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.north (.store (transition p s b) .sbSc))) :
    t = northCornerTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noStart q u c (x,t) hreader _ _ _ hf)
          · exact native_corner_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noStart q u c (x,t) he _ (transition p s b) .sbSc hf)
      · exact False.elim (noStart_nativeReturnPiece q u c (x,t) hr _ (transition p s b) .sbSc hf)
    · exact False.elim (guide_noStart q (nextState u c) (x,t) hg _ (transition p s b) .sbSc hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noStart_forkTile q u c _ (transition p s b) .sbSc hf)

/-- The exact north-corner move occurs in its source station. -/
theorem corner_mem_station (p : Parity) (s : State) (b : Bool) :
    northCornerTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos (storeX p) (sourceStartY b) 2,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact corner_mem_native p s b

/-- The station stock has exactly the north-corner receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre zm (some (.north (.store (transition p s b) .sbSc))) =
      {northCornerTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨corner_mem_station p s b,by simp [northCornerTile,tile2,yp,zm,transitionOf]⟩

/-- Shared launchers and release routes cannot receive the SB→SC store port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zm (some (.north (.store (transition p s b) .sbSc))) =
      {northCornerTile p s b} := by
  let e := zm
  let g : Option Label := some (.north (.store (transition p s b) .sbSc))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noStart q r e (transition p s b) .sbSc hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.store (transition p s b) .sbSc)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b


/-- The SB→SC upward edge from bridge start to north corner. This bounded
step supplies an obligation for the future nativeStorePiece_route composition. -/
theorem storeCorner_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos (storeX p) (sourceStartY b) 2 ∉ occupied)
    (hback : nbr (pos (storeX p) (sourceStartY b) 1) zm ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b),zp,
        (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 1) zp =
      pos (storeX p) (sourceStartY b) 2
    cases p <;> cases b <;> decide
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ zp (.north (.store (transition p s b) .sbSc))
    · simp [bridgeStartTile,tile2,zm,zp,transitionOf]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = zm
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [bridgeStartTile,tile2,hb,he]

#print axioms native_corner_receiver
#print axioms corner_mem_native
#print axioms canonical_fibre
#print axioms storeCorner_localStep
end Tile.Construction.Passes.Fan.StoreCorner
