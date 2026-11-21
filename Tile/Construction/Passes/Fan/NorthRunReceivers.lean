/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreNorthEntry

@[expose] public section


/-! Interior north-run receivers retain the actual native patch at the last
run row. The terminal at northPath n is outside the index range k<n. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.NorthRunReceivers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart

/-- Coordinates for a source north-run row; the natural index starts at zero. -/
def runPos (p : Parity) (b : Bool) (i : Nat) : Position 3 :=
  pos (storeX p) (sourceStartY b + 1 + (i : Int)) 2

/-- The source north-run move before the native outgoing-port patch. -/
def rawRunMove (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : Position 3 × PhysicalTile 3 Label :=
  (runPos p b i.val,northRunTile p s b i)

/-- The actual native row. Its position lies below the north17 insertion;
the last row retains the bridge label on its outgoing face. -/
def nativeRunMove (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : Position 3 × PhysicalTile 3 Label :=
  ((rawRunMove p s b i).1,
    changedStoreTile p s b (rawRunMove p s b i).1 (rawRunMove p s b i).2)

/-- The source run length ends exactly one row below the terminal. -/
theorem run_end (b w : Bool) :
    sourceStartY b + 1 + (northRunCount b w : Int) = sourceStoreY w := by
  cases b <;> cases w <;> decide

/-- Every run index is below the native insertion threshold. -/
theorem run_below (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    (runPos p b i.val) 1 < sourceStoreY (output s b).1 := by
  change sourceStartY b + 1 + (i.val : Int) < sourceStoreY (output s b).1
  have hi : (i.val : Int) < (northRunCount b (output s b).1 : Int) := by exact_mod_cast i.isLt
  have he := run_end b (output s b).1
  omega

/-- North17 shifts no run-row position. -/
theorem shift_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    northShift (sourceStoreY (output s b).1) (runPos p b i.val) = runPos p b i.val := by
  have hn := not_le.mpr (run_below p s b i)
  change pos (storeX p)
    (sourceStartY b + 1 + (i.val : Int) +
      if sourceStoreY (output s b).1 ≤ sourceStartY b + 1 + (i.val : Int) then 1 else 0) 2 = _
  change ¬sourceStoreY (output s b).1 ≤ sourceStartY b + 1 + (i.val : Int) at hn
  simp [hn,runPos]

private theorem even_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ evenTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) k)) := by
  intro hf
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf.1
  subst q; subst u; subst c
  omega

private theorem odd_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ oddTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) k)) := by
  intro hf
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf.1
  subst q; subst u; subst c
  omega

private theorem run_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (i : Fin (northRunCount c (output u c).1))
    (hf : northRunTile q u c i ym = some (.north (.northPath (transition p s b) k))) :
    q = p ∧ u = s ∧ c = b ∧ rawRunMove q u c i = rawRunMove p s b ⟨k,hk⟩ := by
  have ht : transition q u c = transition p s b ∧ i.val = k := by
    simpa [northRunTile,transitionOf,tile2,ym,yp] using hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c ht.1
  subst q; subst u; subst c
  have hi : i = ⟨k,hk⟩ := Fin.ext ht.2
  subst i
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A receiving run label below the terminal index determines all semantic
parameters and the exact raw source move. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) k))) :
    q = p ∧ u = s ∧ c = b ∧ x = rawRunMove p s b ⟨k,hk⟩ := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p false s u b c k hk i hf
    · exact False.elim (even_terminal_excludes p false s u b c k hk x hterm hf)
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,xm] at hf
    · simp [startSecondTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p true s u b c k hk i hf
    · exact False.elim (odd_terminal_excludes p true s u b c k hk x hterm hf)

/-- Native patches never introduce northPath labels. -/
theorem changed_face (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (e : Direction 3) (tr : Transition) (k : Nat)
    (hf : changedStoreTile q u c a t e = some (.north (.northPath tr k))) :
    t e = some (.north (.northPath tr k)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> simp_all

/-- The actual native receiver includes its outgoing bridge patch when the
queried row is the last run row. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) k))) :
    x.2 = (nativeRunMove p s b ⟨k,hk⟩).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (nativeRunMove p s b ⟨k,hk⟩).2 := by
    subst x
    have hfraw := changed_face q u c a t ym (transition p s b) k hf
    obtain ⟨hq,hu,hc,he⟩ := raw_receiver p q s u b c k hk (a,t) hraw hfraw
    subst q; subst u; subst c
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    dsimp only at ha ht
    rw [ha,ht]
    rfl
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- Every native run row occurs at its source position in nativeStorePiece. -/
theorem native_mem (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    nativeRunMove p s b i ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : rawRunMove p s b i ∈ rawStorePiece p s b := by
    have hr : rawRunMove p s b i ∈ (List.finRange (northRunCount b (output s b).1)).map
        (fun j => (runPos p b j.val,northRunTile p s b j)) := by
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    cases p <;> simp only [rawStorePiece,List.mem_append] <;> aesop
  refine ⟨_,hmem,?_⟩
  have hn : (rawRunMove p s b i).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have hi := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  change runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 at hn
  simp [hn,nativeRunMove,rawRunMove,shift_run]

/-- The native patch never changes the incoming ym face of a run row. -/
theorem native_incoming (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    (nativeRunMove p s b i).2 ym = some (.north (.northPath (transition p s b) i.val)) := by
  have hn : (rawRunMove p s b i).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have hi := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  change runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 at hn
  simp [nativeRunMove,changedStoreTile,hn,northRunTile,tile2,ym,yp,xp,zm,rawRunMove,transitionOf]

#print axioms raw_receiver
#print axioms native_receiver
#print axioms native_mem
#print axioms native_incoming
end Tile.Construction.Passes.Fan.NorthRunReceivers
