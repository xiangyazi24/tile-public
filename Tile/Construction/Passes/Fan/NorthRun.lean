/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.NorthRunReceivers

@[expose] public section


/-! The interior north-run step in the canonical FAN-local union.
Its receiving native north-run tile is decoded from the native-store source grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.NorthRun
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.NorthRunReceivers
open Tile.Construction.Passes.Fan.StoreNorthEntryExclusion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The northPath-0 receiving face identifies the native north-run tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t ym = some (.north (.northPath (transition p s b) i.val))) :
    t = (nativeRunMove p s b i).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noNorth q u c (x,t) hreader _ _ _ hf)
          · exact native_receiver p q s u b c i.val i.isLt (x,t) hstore hf
        · exact False.elim (excursion_noNorth q u c (x,t) he _ (transition p s b) i.val hf)
      · exact False.elim (noNorth_nativeReturnPiece q u c (x,t) hr _ (transition p s b) i.val hf)
    · exact False.elim (guide_noNorth q (nextState u c) (x,t) hg _ (transition p s b) i.val hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noNorth_forkTile q u c _ (transition p s b) i.val hf)

/-- The exact native north-run move occurs in its source station. -/
theorem native_mem_station (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    (nativeRunMove p s b i).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(nativeRunMove p s b i).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact native_mem p s b i

/-- The station stock has exactly the native north-run receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    stationFamily.fibre ym (some (.north (.northPath (transition p s b) i.val))) =
      {(nativeRunMove p s b i).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b i t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨native_mem_station p s b i,native_incoming p s b i⟩

/-- Shared launchers and release routes cannot receive the source northPath port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    canonicalFanFamily.fibre ym (some (.north (.northPath (transition p s b) i.val))) =
      {(nativeRunMove p s b i).2} := by
  let e := ym
  let g : Option Label := some (.north (.northPath (transition p s b) i.val))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noNorth q r e (transition p s b) i.val hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.northPath (transition p s b) i.val)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b i


/-- Consecutive source north-run rows are adjacent in yp. -/
theorem run_next (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) yp = runPos p b (i+1) := by
  funext a
  fin_cases a <;>
    simp [runPos,nbr,Position.translate,Direction.step,AxisSign.coefficient,yp,pos] <;> omega

/-- Every source run row with a successor precedes the last-row patch. -/
theorem interior_unpatched (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (hi : i.val + 1 < northRunCount b (output s b).1) :
    (nativeRunMove p s b i).2 = northRunTile p s b i := by
  have hn (x z : Int) : runPos p b i.val ≠ pos x (sourceStoreY (output s b).1) z := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have hb := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  have hm : runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + (i.val : Int) = sourceStoreY (output s b).1 - 1 at h
    have hend := run_end b (output s b).1
    have hib : (i.val : Int) + 1 < (northRunCount b (output s b).1 : Int) := by exact_mod_cast hi
    omega
  funext e
  simp [nativeRunMove,rawRunMove,changedStoreTile,hn,hm]

/-- One ordinary northPath edge, including its patched last-row receiver.
The last run row's outgoing bridge edge is deliberately outside i+1<n. -/
theorem interior_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (hi : i.val + 1 < northRunCount b (output s b).1)
    (occupied : Finset (Position 3))
    (hfresh : runPos p b (i.val+1) ∉ occupied)
    (hback : nbr (runPos p b i.val) ym ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨nativeRunMove p s b i,yp,nativeRunMove p s b ⟨i.val+1,hi⟩⟩ := by
  refine ⟨run_next p b i.val,hfresh,?_,?_⟩
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ yp (.north (.northPath (transition p s b) (i.val+1)))
    · rw [interior_unpatched p s b i hi]
      simp [northRunTile,tile2,yp,ym,transitionOf]
    · exact canonical_fibre p s b ⟨i.val+1,hi⟩
  · intro e he
    by_cases hb : e = ym
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      change (nativeRunMove p s b i).2 e = none
      rw [interior_unpatched p s b i hi]
      simp [northRunTile,tile2,hb,he]

#print axioms canonical_fibre
#print axioms interior_localStep
end Tile.Construction.Passes.Fan.NorthRun
