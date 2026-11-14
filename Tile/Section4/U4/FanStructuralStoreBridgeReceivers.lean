/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralNorthRunRoute

@[expose] public section


/-! The first north17 store bridge receiver. The patched last run row
outputs bridge 0 false on yp; only the inserted store bridge receives it on ym. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FanStructuralStoreBridgeReceivers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStore Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralStoreStart
open Tile.Section4.U4.FanStructuralNorthRunReceivers

/-- Absence of the incoming first-store-bridge label. -/
def NoBridgeZero (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (tr : Transition), t e ≠ some (.north (.bridge tr 0 false))

private theorem noBridgeZero_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr, g₁ ≠ .north (.bridge tr 0 false))
    (h₂ : ∀ tr, g₂ ≠ .north (.bridge tr 0 false)) :
    NoBridgeZero (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr (Option.some.inj h)
  · exact fun h => h₂ tr (Option.some.inj h)
  · simp

private theorem noBridgeZero_startTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (startTile p s b) := by
  cases p <;> apply noBridgeZero_tile2 <;> intro tr <;> simp

private theorem noBridgeZero_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (startSecondTile p s b) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

private theorem noBridgeZero_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (bridgeStartTile p s b) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

private theorem noBridgeZero_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (northCornerTile p s b) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

private theorem noBridgeZero_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoBridgeZero (northRunTile p s b i) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

private theorem noBridgeZero_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeZero_tile2 <;> intro tr <;> simp

private theorem noBridgeZero_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoBridgeZero x.2 := by
  cases p
  · simp [rawStorePiece, noBridgeZero_startTile, noBridgeZero_bridgeStartTile,
      noBridgeZero_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeZero_northRunTile false s b i
    · exact noBridgeZero_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noBridgeZero_startTile, noBridgeZero_startSecondTile,
      noBridgeZero_bridgeStartTile, noBridgeZero_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeZero_northRunTile true s b i
    · exact noBridgeZero_oddTerminal true s b (a, t) h

/-- The raw source contains no bridge-zero labels. Native patches on ym
either install bridge 0 true or preserve that raw face, never bridge 0 false. -/
theorem changed_no_bridge_ym (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (ht : NoBridgeZero t) (tr : Transition) :
    changedStoreTile q u c a t ym ≠ some (.north (.bridge tr 0 false)) := by
  intro hf
  simp [changedStoreTile,ym,yp,xp,zm] at hf
  split_ifs at hf
  · simp at hf
  · exact ht ym tr hf

/-- The inserted store bridge is the sole native-store receiving tile. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.bridge (transition p s b) 0 false))) :
    x.2 = (storeBridge p s b).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noBridgeZero_rawStorePiece q u c (a,t) hraw
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · subst a
    simp only [↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have he : transition q u c = transition p s b := by
        simpa [storeBridge,tile2,ym,yp] using hf
      obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c he
      subst q; subst u; subst c
      rfl
    · exact False.elim (changed_no_bridge_ym q u c _ t ht _ hf)
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    subst x
    exact False.elim (changed_no_bridge_ym q u c a t ht _ hf)

/-- The first raw terminal row triggers insertion of the store bridge. -/
theorem bridge_mem_native (p : Parity) (s : State) (b : Bool) :
    storeBridge p s b ∈ nativeStorePiece p s b := by
  have hraw : ∃ t, (pos (storeX p) (sourceStoreY (output s b).1) 2,t) ∈ rawStorePiece p s b := by
    cases p
    · refine ⟨tile2 ym (.north (.northPath (transition false s b) (northRunCount b (output s b).1)))
        xp (.north (.evenJog (transition false s b) 0)),?_⟩
      simp [rawStorePiece,evenTerminal,transitionOf,storeX]
    · refine ⟨tile2 ym (.north (.northPath (transition true s b) (northRunCount b (output s b).1)))
        zm (.north (.oddRepair (transition true s b) 0)),?_⟩
      simp [rawStorePiece,oddTerminal,transitionOf,storeX]
  obtain ⟨t,ht⟩ := hraw
  apply List.mem_flatMap.mpr
  exact ⟨_,ht,by simp⟩

/-- The four source run lengths all leave a previous run row at the bridge cut. -/
theorem count_two (b w : Bool) : 2 ≤ northRunCount b w := by
  cases b <;> cases w <;> decide

/-- The last actual north-run row, immediately before the bridge. -/
def lastIndex (s : State) (b : Bool) : Fin (northRunCount b (output s b).1) :=
  ⟨northRunCount b (output s b).1 - 1,by have h := count_two b (output s b).1; omega⟩

/-- The final run row is at Y−1. -/
theorem last_position (p : Parity) (s : State) (b : Bool) :
    (nativeRunMove p s b (lastIndex s b)).1 = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := by
  have hn := count_two b (output s b).1
  have hend := run_end b (output s b).1
  funext a
  fin_cases a <;> simp [nativeRunMove,rawRunMove,runPos,lastIndex,pos] <;> omega

/-- Exact faces of the final native run row, including its bridge output. -/
theorem last_tile (p : Parity) (s : State) (b : Bool) :
    (nativeRunMove p s b (lastIndex s b)).2 =
      tile2 ym (.north (.northPath (transition p s b) (northRunCount b (output s b).1 - 1)))
        yp (.north (.bridge (transition p s b) 0 false)) := by
  have hp : (rawRunMove p s b (lastIndex s b)).1 =
      pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := last_position p s b
  have hn (x z : Int) : (rawRunMove p s b (lastIndex s b)).1 ≠
      pos x (sourceStoreY (output s b).1) z := by
    intro he
    have h := congrFun (hp.symm.trans he) (1 : Fin 3)
    change sourceStoreY (output s b).1 - 1 = sourceStoreY (output s b).1 at h
    omega
  change ∀ (x z : Int), runPos p b (northRunCount b (output s b).1 - 1) ≠
    pos x (sourceStoreY (output s b).1) z at hn
  funext e
  by_cases he : e = yp
  · subst e
    simp [nativeRunMove,changedStoreTile,hp,tile2,yp,ym]
  · simp [nativeRunMove,changedStoreTile,hn,he,rawRunMove,northRunTile,tile2,transitionOf,lastIndex]

/-- The incoming neighbour at the bridge cut is the preceding run row at Y−2. -/
theorem last_predecessor (p : Parity) (s : State) (b : Bool) :
    nbr (nativeRunMove p s b (lastIndex s b)).1 ym =
      pos (storeX p) (sourceStoreY (output s b).1 - 2) 2 := by
  rw [last_position]
  funext a
  fin_cases a <;>
    simp [nbr,Position.translate,Direction.step,AxisSign.coefficient,ym,pos] <;> omega

/-- Y−2 is an actual preceding run row, not merely an arbitrary blocker. -/
theorem penultimate_position (p : Parity) (s : State) (b : Bool) :
    ∃ j : Fin (northRunCount b (output s b).1),
      j.val + 1 = (lastIndex s b).val ∧
      (nativeRunMove p s b j).1 = pos (storeX p) (sourceStoreY (output s b).1 - 2) 2 := by
  have hn := count_two b (output s b).1
  refine ⟨⟨northRunCount b (output s b).1 - 2,by omega⟩,?_,?_⟩
  · simp [lastIndex]; omega
  · have hend := run_end b (output s b).1
    funext a
    fin_cases a <;> simp [nativeRunMove,rawRunMove,runPos,pos] <;> omega

#print axioms native_receiver
#print axioms bridge_mem_native
#print axioms last_tile
#print axioms penultimate_position
end Tile.Section4.U4.FanStructuralStoreBridgeReceivers
