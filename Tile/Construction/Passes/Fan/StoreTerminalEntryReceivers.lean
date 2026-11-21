/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreBridge

@[expose] public section


/-! The first terminal receiver after the inserted store bridge. The even
source turns east; the odd source turns down. Both retain their native faces. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart
open Tile.Construction.Passes.Fan.NorthRunReceivers

/-- First raw terminal tile, with the source parity-selected outgoing port. -/
def rawTerminalTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  if p then tile2 ym (.north (.northPath (transition p s b) (northRunCount b (output s b).1)))
    zm (.north (.oddRepair (transition p s b) 0))
  else tile2 ym (.north (.northPath (transition p s b) (northRunCount b (output s b).1)))
    xp (.north (.evenJog (transition p s b) 0))

/-- First native terminal tile: ym receives bridge 0 true, with the original
parity-selected outgoing label and direction unchanged. -/
def terminalTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  if p then tile2 ym (.north (.bridge (transition p s b) 0 true))
    zm (.north (.oddRepair (transition p s b) 0))
  else tile2 ym (.north (.bridge (transition p s b) 0 true))
    xp (.north (.evenJog (transition p s b) 0))

/-- North17 translates the first terminal row from Y to Y+1. -/
def terminalMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (pos (storeX p) (sourceStoreY (output s b).1 + 1) 2,terminalTile p s b)

/-- Absence of the incoming outgoing first-store-bridge label. -/
def NoBridgeTrue (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (tr : Transition), t e ≠ some (.north (.bridge tr 0 true))

private theorem noBridgeTrue_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr, g₁ ≠ .north (.bridge tr 0 true))
    (h₂ : ∀ tr, g₂ ≠ .north (.bridge tr 0 true)) :
    NoBridgeTrue (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr (Option.some.inj h)
  · exact fun h => h₂ tr (Option.some.inj h)
  · simp

private theorem noBridgeTrue_startTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (startTile p s b) := by
  cases p <;> apply noBridgeTrue_tile2 <;> intro tr <;> simp

private theorem noBridgeTrue_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (startSecondTile p s b) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

private theorem noBridgeTrue_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (bridgeStartTile p s b) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

private theorem noBridgeTrue_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (northCornerTile p s b) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

private theorem noBridgeTrue_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoBridgeTrue (northRunTile p s b i) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

private theorem noBridgeTrue_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeTrue_tile2 <;> intro tr <;> simp

private theorem noBridgeTrue_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoBridgeTrue x.2 := by
  cases p
  · simp [rawStorePiece, noBridgeTrue_startTile, noBridgeTrue_bridgeStartTile,
      noBridgeTrue_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeTrue_northRunTile false s b i
    · exact noBridgeTrue_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noBridgeTrue_startTile, noBridgeTrue_startSecondTile,
      noBridgeTrue_bridgeStartTile, noBridgeTrue_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeTrue_northRunTile true s b i
    · exact noBridgeTrue_oddTerminal true s b (a, t) h

/-- The raw terminal coordinate identifies its parity-specific head tile.
Initial rows and run rows have smaller y; all other terminal rows differ in x or z. -/
theorem raw_at_terminal (p : Parity) (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (hx : (pos (storeX p) (sourceStoreY (output s b).1) 2,t) ∈ rawStorePiece p s b) :
    t = rawTerminalTile p s b := by
  have hinit (x z : Int) (v : PhysicalTile 3 Label) :
      (pos (storeX p) (sourceStoreY (output s b).1) 2,t) ≠ (pos x (sourceStartY b) z,v) := by
    intro he
    have h := congrFun (congrArg Prod.fst he) (1 : Fin 3)
    change sourceStoreY (output s b).1 = sourceStartY b at h
    have hn := Tile.Construction.Passes.Fan.StoreBridgeReceivers.count_two b (output s b).1
    have hend := run_end b (output s b).1
    omega
  have hrun (i : Fin (northRunCount b (output s b).1)) :
      (runPos p b i.val,northRunTile p s b i) ≠
        (pos (storeX p) (sourceStoreY (output s b).1) 2,t) := by
    intro he
    have h := congrFun (congrArg Prod.fst he) (1 : Fin 3)
    have hi := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  cases p
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((he | he | he) | hr) | ht
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · obtain ⟨i,_,he⟩ := List.mem_map.mp hr
      exact False.elim (hrun i he)
    · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with he | he | he | he | he
      · exact congrArg Prod.snd he
      all_goals
        have h0 := congrFun (congrArg Prod.fst he) (0 : Fin 3)
        norm_num [pos,storeX] at h0
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((he | he) | he | he) | hr) | ht
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · obtain ⟨i,_,he⟩ := List.mem_map.mp hr
      exact False.elim (hrun i he)
    · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with he | he | he | he | he | he
      · exact congrArg Prod.snd he
      all_goals
        have h2 := congrFun (congrArg Prod.fst he) (2 : Fin 3)
        first | change (2 : Int) = 1 at h2 | change (2 : Int) = 0 at h2
        omega

/-- Exact effect of the receiving-face patch at the first terminal coordinate. -/
theorem changed_terminal (p : Parity) (s : State) (b : Bool) :
    changedStoreTile p s b (pos (storeX p) (sourceStoreY (output s b).1) 2)
      (rawTerminalTile p s b) = terminalTile p s b := by
  have hl : pos (storeX p) (sourceStoreY (output s b).1) 2 ≠
      pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStoreY (output s b).1 = sourceStoreY (output s b).1 - 1 at h
    omega
  have hz : pos (storeX p) (sourceStoreY (output s b).1) 2 ≠
      pos 2 (sourceStoreY (output s b).1) 0 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (2 : Int) = 0 at h
    omega
  funext e
  simp only [changedStoreTile,hl,hz,false_and,true_and,↓reduceIte]
  cases p <;> simp [rawTerminalTile,terminalTile,tile2] <;> split_ifs <;> rfl

/-- A bridge-true receiving face can only be the first-terminal native patch. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.bridge (transition p s b) 0 true))) :
    x.2 = terminalTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noBridgeTrue_rawStorePiece q u c (a,t) hraw
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = terminalTile p s b := by
    subst x
    have hf' := hf
    simp [changedStoreTile,ym,yp,xp,zm] at hf'
    by_cases ha : a = pos (storeX q) (sourceStoreY (output u c).1) 2
    · have htr : transition q u c = transition p s b := by simpa [ha,ym] using hf'
      obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c htr
      subst q; subst u; subst c
      subst a
      have htile := raw_at_terminal p s b t hraw
      subst t
      exact changed_terminal p s b
    · have hface : t ym = some (.north (.bridge (transition p s b) 0 true)) := by
        simpa [ha,ym] using hf'
      exact False.elim (ht ym _ hface)
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The first patched terminal move occurs at Y+1 in the native store. -/
theorem terminal_mem_native (p : Parity) (s : State) (b : Bool) :
    terminalMove p s b ∈ nativeStorePiece p s b := by
  have hraw : (pos (storeX p) (sourceStoreY (output s b).1) 2,rawTerminalTile p s b) ∈
      rawStorePiece p s b := by
    cases p <;> simp [rawStorePiece,evenTerminal,oddTerminal,rawTerminalTile,transitionOf,storeX]
  apply List.mem_flatMap.mpr
  refine ⟨_,hraw,?_⟩
  have hs : northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStoreY (output s b).1) 2) =
      pos (storeX p) (sourceStoreY (output s b).1 + 1) 2 := by simp [northShift,pos]
  simp [hs,changed_terminal,terminalMove]

#print axioms raw_at_terminal
#print axioms native_receiver
#print axioms terminal_mem_native
end Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers
