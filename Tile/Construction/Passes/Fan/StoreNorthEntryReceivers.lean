/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreCorner

@[expose] public section


/-! The first northbound store edge. The run always has at least twelve
rows, so index zero precedes both the terminal and north17 patch boundary. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreNorthEntryReceivers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart

/-- The four source north-run lengths are positive. -/
theorem count_pos (b w : Bool) : 0 < northRunCount b w := by
  cases b <;> cases w <;> decide

/-- Index zero in the source north-run range. -/
def firstIndex (s : State) (b : Bool) : Fin (northRunCount b (output s b).1) :=
  ⟨0,count_pos b (output s b).1⟩

/-- The exact source first north-run move. -/
def firstMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (pos (storeX p) (sourceStartY b + 1) 2,northRunTile p s b (firstIndex s b))

private theorem even_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ evenTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) 0)) := by
  intro hf
  have hn := count_pos c (output u c).1
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  omega

private theorem odd_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ oddTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) 0)) := by
  intro hf
  have hn := count_pos c (output u c).1
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  omega

private theorem run_receiver (p q : Parity) (s u : State) (b c : Bool)
    (i : Fin (northRunCount c (output u c).1))
    (hf : northRunTile q u c i ym = some (.north (.northPath (transition p s b) 0))) :
    (pos (storeX q) (sourceStartY c + 1 + (i.val : Int)) 2,northRunTile q u c i) =
      firstMove p s b := by
  have ht : transition q u c = transition p s b ∧ i.val = 0 := by
    simpa [northRunTile,transitionOf,tile2,ym,yp] using hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c ht.1
  subst q; subst u; subst c
  have hi : i = firstIndex s b := Fin.ext ht.2
  subst i
  simp [firstMove,firstIndex]

/-- The corner's northPath-0 output has exactly source run row zero as
its raw store receiver. The terminal label uses the positive run length. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) 0))) :
    x = firstMove p s b := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p false s u b c i hf
    · exact False.elim (even_terminal_excludes p false s u b c x hterm hf)
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,xm] at hf
    · simp [startSecondTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p true s u b c i hf
    · exact False.elim (odd_terminal_excludes p true s u b c x hterm hf)

/-- The first run row has y=0 or4, below both north17 patch levels. -/
theorem changed_first (q p : Parity) (u s : State) (c b : Bool)
    (t : PhysicalTile 3 Label) :
    changedStoreTile q u c (firstMove p s b).1 t = t := by
  have hn (x z : Int) : (firstMove p s b).1 ≠
      pos x (sourceStoreY (output u c).1) z := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (output u c).1 at h
    have hne : sourceStartY b + 1 ≠ sourceStoreY (output u c).1 := by
      cases (output u c).1 <;> cases b <;> decide
    exact hne h
  have hm : (firstMove p s b).1 ≠
      pos (storeX q) (sourceStoreY (output u c).1 - 1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (output u c).1 - 1 at h
    have hne : sourceStartY b + 1 ≠ sourceStoreY (output u c).1 - 1 := by
      cases (output u c).1 <;> cases b <;> decide
    exact hne h
  funext e
  simp [changedStoreTile,hn,hm]

/-- Native store patches never introduce a northPath port. -/
theorem changed_face (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (e : Direction 3) (tr : Transition)
    (hf : changedStoreTile q u c a t e = some (.north (.northPath tr 0))) :
    t e = some (.north (.northPath tr 0)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> simp_all

/-- The first north-run receiver is unchanged by the native-store patches. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) 0))) :
    x.2 = (firstMove p s b).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (firstMove p s b).2 := by
    subst x
    have hfraw := changed_face q u c a t ym (transition p s b) hf
    have he := raw_receiver p q s u b c (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    dsimp only at ha ht
    rw [ha,ht]
    exact changed_first q p u s c b _
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The exact first run move belongs to the native store at its source position. -/
theorem first_mem_native (p : Parity) (s : State) (b : Bool) :
    firstMove p s b ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : firstMove p s b ∈ rawStorePiece p s b := by
    have hr : firstMove p s b ∈ (List.finRange (northRunCount b (output s b).1)).map
        (fun i => (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
                    northRunTile p s b i)) := by
      apply List.mem_map.mpr
      refine ⟨firstIndex s b,by simp,?_⟩
      simp [firstMove,firstIndex]
    cases p <;> simp only [rawStorePiece,List.mem_append] <;> aesop
  refine ⟨_,hmem,?_⟩
  have hn : (firstMove p s b).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (output s b).1 at h
    have hne : sourceStartY b + 1 ≠ sourceStoreY (output s b).1 := by
      cases (output s b).1 <;> cases b <;> decide
    exact hne h
  have hshift : northShift (sourceStoreY (output s b).1) (firstMove p s b).1 =
      (firstMove p s b).1 := by
    change northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStartY b + 1) 2) = pos (storeX p) (sourceStartY b + 1) 2
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hn,hshift,changed_first p p s s b b]

#print axioms raw_receiver
#print axioms native_receiver
#print axioms first_mem_native
end Tile.Construction.Passes.Fan.StoreNorthEntryReceivers
