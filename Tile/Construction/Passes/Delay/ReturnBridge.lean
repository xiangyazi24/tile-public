/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.ReturnReceivers

@[expose] public section


/-! The two source-facing receiver fibres at the inserted DELAY north17
return bridge. They are consumed by the indexed native-return route. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnBridge

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Return
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.ReturnIndexed
open Tile.Construction.Passes.Delay.ReturnReceivers
open Tile.Construction.Passes.Delay.Store

private theorem changedReturn_bridgeTrue_decode (μ ν : Mode)
    (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (tr : Transition)
    (hf : changedReturnTile μ p s b i yp =
      some (.north ν (.bridge tr 1 true))) :
    crossesIn p (delta s b).1 i = true ∧
      μ = ν ∧ transitionOf p s b = tr := by
  by_cases hin : crossesIn p (delta s b).1 i = true
  · have he : (.north μ (.bridge (transitionOf p s b) 1 true) : Label) =
        .north ν (.bridge tr 1 true) := by
      simpa [changedReturnTile,hin,yp,ym] using hf
    exact ⟨hin,(Label.north.inj he).1,
      (NorthPort.bridge.inj (Label.north.inj he).2).1⟩
  · have hraw : returnTile μ p s b i yp =
        some (.north ν (.bridge tr 1 true)) := by
      simpa [changedReturnTile,hin,yp,ym] using hf
    simp [returnTile] at hraw
    split_ifs at hraw <;> simp_all

theorem nativeReturn_bridgeTrue_yp (μ ν : Mode) (p q : Parity)
    (s t : DState) (b c : Bool)
    (j : Fin (returnPoints q (delta t c).1).length)
    (hj : crossesIn q (delta t c).1 j = true)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPath μ p s b)
    (hf : x.2 yp = some (.north ν
      (.bridge (transitionOf q t c) 1 true))) :
    x.2 = (returnMove ν q t c j).2 := by
  rw [nativeReturnPath_eq_chunks] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (delta s b).1 i = true
  · simp only [returnChunk,hc,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · obtain ⟨hin,hm,htr⟩ := changedReturn_bridgeTrue_decode μ ν p s b i
        (transitionOf q t c) hf
      have hp : p = q := congrArg Transition.parity htr
      have hs : s = t := congrArg Transition.current htr
      have hb : b = c := congrArg Transition.readBit htr
      subst p; subst s; subst b; subst μ
      have he := return_crossesIn_unique q (delta t c).1 i j hin hj
      subst i
      rfl
    · simp [returnBridge,tile2,yp,ym] at hf
  · have hfalse : crossesDown p (delta s b).1 i = false := by
      cases hval : crossesDown p (delta s b).1 i <;> simp_all
    have hxmove : x = returnMove μ p s b i := by
      simpa [returnChunk,hfalse] using hpart
    subst x
    obtain ⟨hin,hm,htr⟩ := changedReturn_bridgeTrue_decode μ ν p s b i
      (transitionOf q t c) hf
    have hp : p = q := congrArg Transition.parity htr
    have hs : s = t := congrArg Transition.current htr
    have hb : b = c := congrArg Transition.readBit htr
    subst p; subst s; subst b; subst μ
    have he := return_crossesIn_unique q (delta t c).1 i j hin hj
    subst i
    rfl

private theorem returnMove_mem_path (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    returnMove μ p s b i ∈ nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,?_⟩
  by_cases hc : crossesDown p (delta s b).1 i = true <;>
    simp [returnChunk,hc]

private theorem returnBridge_mem_path (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : crossesDown p (delta s b).1 i = true) :
    returnBridge μ p s b ∈ nativeReturnPath μ p s b := by
  rw [nativeReturnPath_eq_chunks]
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,?_⟩
  simp [returnChunk,hi]

theorem delayFamily_bridgeFalse_yp_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : crossesDown p (delta s b).1 i = true) :
    delayFamily.fibre yp
      (some (.north μ (.bridge (transitionOf p s b) 1 false))) =
      {(returnBridge μ p s b).2} := by
  ext tile
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨ν,q,t,c,x,hx⟩ := returnPath_wire_source tile ht yp _
      (by simp [isReturnPathWire]) hface
    rcases hx with hstore | hreturn
    · exact False.elim (nativeStore_no_bridge1 ν μ q t c
        (transitionOf p s b) false (x,tile) hstore yp hface)
    · exact Finset.mem_singleton.mpr
        (nativeReturn_bridgeFalse_yp ν μ q p t s c b
          (x,tile) hreturn hface)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst tile
    have hpath := returnBridge_mem_path μ p s b i hi
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(returnBridge μ p s b).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · simp [returnBridge,tile2,yp,ym]

theorem delayFamily_bridgeTrue_yp_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (j : Fin (returnPoints p (delta s b).1).length)
    (hj : crossesIn p (delta s b).1 j = true) :
    delayFamily.fibre yp
      (some (.north μ (.bridge (transitionOf p s b) 1 true))) =
      {(returnMove μ p s b j).2} := by
  ext tile
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨ν,q,t,c,x,hx⟩ := returnPath_wire_source tile ht yp _
      (by simp [isReturnPathWire]) hface
    rcases hx with hstore | hreturn
    · exact False.elim (nativeStore_no_bridge1 ν μ q t c
        (transitionOf p s b) true (x,tile) hstore yp hface)
    · exact Finset.mem_singleton.mpr
        (nativeReturn_bridgeTrue_yp ν μ q p t s c b j hj
          (x,tile) hreturn hface)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst tile
    have hpath := returnMove_mem_path μ p s b j
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_),?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(returnMove μ p s b j).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hpath)))
    · simp [returnMove,changedReturnTile,hj,yp,ym]

/-- The source return polyline enters the second north17 bridge on the very
next point after its unique downward crossing. -/
theorem crossing_next_is_in (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    crossesIn p w ⟨i.val + 1, hi⟩ = true := by
  cases p <;> cases w <;> decide +revert

theorem crossing_next_iff (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length) :
    crossesDown p w i = crossesIn p w ⟨i.val + 1, hi⟩ := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_source_point (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    returnPoint p w i =
      (if p == .odd then 5 else 3, sourceStoreY w, 3) := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_output_dir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (successor p w i) = ym := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_not_in (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    crossesIn p w i = false := by
  cases p <;> cases w <;> decide +revert

theorem crossing_in_input_dir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesIn p w i = true) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) = yp := by
  cases p <;> cases w <;> decide +revert

theorem return_no_reverse (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) ≠
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (successor p w i) := by
  cases p <;> cases w <;> decide +revert

theorem crossing_down_bridge_neighbor (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnMove μ p s b i).1 ym =
      (returnBridge μ p s b).1 := by
  have hq := crossing_down_source_point p (delta s b).1 i hc
  simp only [returnMove,returnBridge]
  rw [hq]
  ext k
  fin_cases k <;>
    simp [nbr,northShift,pos,Position.translate,Direction.step,
      Pi.single_apply,AxisSign.coefficient,ym] <;> omega

theorem crossing_down_output_face (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    (returnMove μ p s b i).2 ym =
      some (.north μ (.bridge (transitionOf p s b) 1 false)) := by
  simp [returnMove,changedReturnTile,hc]

theorem crossing_down_other_empty (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true)
    (d : Direction 3) (hdir : d ≠ ym)
    (hinput : d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 i)
      (predecessor p (delta s b).1 i)) :
    (returnMove μ p s b i).2 d = none := by
  have hno := crossing_down_not_in p (delta s b).1 i hc
  have hout := crossing_down_output_dir p (delta s b).1 i hc
  simp [returnMove,changedReturnTile,returnTile,hdir,hinput,hout,hno]

/-- The source return tile enters the inserted second bridge. The explicit
cut contains its predecessor and leaves the bridge site vacant. -/
theorem crossing_down_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true)
    (occupied : Finset (Position 3))
    (hprev : nbr (returnMove μ p s b i).1
      (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (predecessor p (delta s b).1 i)) ∈ occupied)
    (hvacant : (returnBridge μ p s b).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnMove μ p s b i,ym,returnBridge μ p s b⟩ := by
  refine ⟨crossing_down_bridge_neighbor μ p s b i hc,hvacant,?_,?_⟩
  · have hface := crossing_down_output_face μ p s b i hc
    have hop : ym.opposite = yp := by decide
    simp only [indexedIncoming,hface,hpositive,↓reduceIte,hop]
    ext tile
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (yp,some (.north μ (.bridge (transitionOf p s b) 1 false))) tile]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,delayFamily_bridgeFalse_yp_fibre μ p s b i hc]
  · intro d hne
    by_cases hp : d = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p (delta s b).1 i)
        (predecessor p (delta s b).1 i)
    · left
      subst d
      exact hprev
    · right
      have hnone := crossing_down_other_empty μ p s b i hc d hne hp
      simp [indexedIncoming,hnone]

theorem crossing_next_source_point (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    returnPoint p w ⟨i.val + 1, hi⟩ =
      (if p == .odd then 5 else 3, sourceStoreY w - 1, 3) := by
  cases p <;> cases w <;> decide +revert

theorem bridge_down_neighbor_next (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnBridge μ p s b).1 ym =
      (returnMove μ p s b ⟨i.val + 1, hi⟩).1 := by
  have hq := crossing_next_source_point p (delta s b).1 i hi hc
  simp only [returnMove,returnBridge]
  rw [hq]
  ext k
  fin_cases k <;>
    simp [nbr,northShift,pos,Position.translate,Direction.step,
      Pi.single_apply,AxisSign.coefficient,ym] <;> omega

theorem bridge_up_neighbor_previous (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true) :
    nbr (returnBridge μ p s b).1 yp =
      (returnMove μ p s b i).1 := by
  have hq := crossing_down_source_point p (delta s b).1 i hc
  simp only [returnMove,returnBridge]
  rw [hq]
  ext k
  fin_cases k <;>
    simp [nbr,northShift,pos,Position.translate,Direction.step,
      Pi.single_apply,AxisSign.coefficient,yp] <;> omega

/-- The inserted bridge emits its second wire to the next source return
tile. Its upward face is blocked by the preceding return placement. -/
theorem bridge_next_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length)
    (hi : i.val + 1 < (returnPoints p (delta s b).1).length)
    (hc : crossesDown p (delta s b).1 i = true)
    (occupied : Finset (Position 3))
    (hprev : (returnMove μ p s b i).1 ∈ occupied)
    (hvacant : (returnMove μ p s b ⟨i.val + 1, hi⟩).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnBridge μ p s b,ym,
        returnMove μ p s b ⟨i.val + 1, hi⟩⟩ := by
  refine ⟨bridge_down_neighbor_next μ p s b i hi hc,hvacant,?_,?_⟩
  · have hface : (returnBridge μ p s b).2 ym =
        some (.north μ (.bridge (transitionOf p s b) 1 true)) := by
      simp [returnBridge,tile2,ym,yp]
    have hop : ym.opposite = yp := by decide
    have hin := crossing_next_is_in p (delta s b).1 i hi hc
    simp only [indexedIncoming,hface,hpositive,↓reduceIte,hop]
    ext tile
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (yp,some (.north μ (.bridge (transitionOf p s b) 1 true))) tile]
    rw [hstock]
    rw [← Tile.Construction.Family.Family.mem_fibre,
      delayFamily_bridgeTrue_yp_fibre μ p s b ⟨i.val + 1, hi⟩ hin]
  · intro d hne
    by_cases hp : d = yp
    · left
      subst d
      rw [bridge_up_neighbor_previous μ p s b i hc]
      exact hprev
    · right
      simp [indexedIncoming,returnBridge,tile2,hne,hp]

end Tile.Construction.Passes.Delay.ReturnBridge
