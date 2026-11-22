/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreTerminalEntry

@[expose] public section


/-! The remaining terminal suffix receivers required by nativeStorePiece_route,
which feeds the structural fanDriver route obligation. The final target retains its excursion
patch. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.TerminalTailReceivers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart

/-- Number of edges after the third terminal row. -/
def count (p : Parity) : Nat := if p then 3 else 2

/-- Remaining raw terminal input port. -/
def port (p : Parity) (s : State) (b : Bool) (k : Nat) : NorthPort :=
  if p then .oddRepair (transition p s b) (k + 2) else .evenDrop (transition p s b)
                                                          ⟨k % 2, Nat.mod_lt _ (by decide)⟩

/-- Odd horizontal suffix edges receive west; all final drops receive above. -/
def receiveDir (p : Parity) (k : Nat) : Direction 3 :=
  if p && decide (k < 2) then xm else zp

/-- Source target of the k-th edge after the third terminal row. -/
def rawNextMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (output s b).1
  if p then
    if k = 0 then (pos 1 y 1, tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3)))
    else if k = 1 then (pos 2 y 1, tile2 xm (.north (.oddRepair tr 3)) zm
                        (.north (.oddRepair tr 4)))
    else (pos 2 y 0, tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))
  else if k = 0 then (pos 2 y 1, tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1)))
  else (pos 2 y 0, tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))

/-- The actual target, including north17 translation and the final excursion patch. -/
def nextMove (p : Parity) (s : State) (b : Bool) (k : Nat) : PhysicalMove 3 Label :=
  let m := rawNextMove p s b k
  (northShift (sourceStoreY (output s b).1) m.1, changedStoreTile p s b m.1 m.2)

/-- No remaining terminal input port on any face. -/
def NoTail (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (s : State) (b : Bool) (k : Nat),
    t e ≠ some (.north (port p s b k))

private theorem noTail_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b k, g₁ ≠ .north (port p s b k))
    (h₂ : ∀ p s b k, g₂ ≠ .north (port p s b k)) :
    NoTail (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b k (Option.some.inj h)
  · exact fun h => h₂ p s b k (Option.some.inj h)
  · simp

private theorem noTail_startTile (p : Parity) (s : State) (b : Bool) :
    NoTail (startTile p s b) := by
  cases p <;> apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]
private theorem noTail_startSecond (p : Parity) (s : State) (b : Bool) :
    NoTail (startSecondTile p s b) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]
private theorem noTail_bridgeStart (p : Parity) (s : State) (b : Bool) :
    NoTail (bridgeStartTile p s b) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]
private theorem noTail_northCorner (p : Parity) (s : State) (b : Bool) :
    NoTail (northCornerTile p s b) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]
private theorem noTail_northRun (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoTail (northRunTile p s b i) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]

private theorem even_receiver (p : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : PhysicalMove 3 Label)
    (hx : x ∈ evenTerminal false u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) :
    false = p ∧ u = s ∧ c = b ∧ x = rawNextMove p s b k := by
  cases p <;> simp only [count, Bool.false_eq_true, ↓reduceIte] at hk
  all_goals interval_cases k
  all_goals simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
  all_goals
    obtain ⟨_,hu,hc⟩ := transition_key false false s u b c hf
    subst u; subst c
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem odd_receiver (p : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : PhysicalMove 3 Label)
    (hx : x ∈ oddTerminal true u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) :
    true = p ∧ u = s ∧ c = b ∧ x = rawNextMove p s b k := by
  cases p <;> simp only [count, Bool.false_eq_true, ↓reduceIte] at hk
  all_goals interval_cases k
  all_goals simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
  all_goals
    obtain ⟨_,hu,hc⟩ := transition_key true true s u b c hf
    subst u; subst c
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- The receiving face recovers exactly the source suffix move and its parameters. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : Position 3 × PhysicalTile 3 Label)
        (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) : q = p ∧ u = s ∧ c = b ∧ x =
        rawNextMove p s b k := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hr) | ht
    · exact False.elim (noTail_startTile false u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_bridgeStart false u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_northCorner false u c (receiveDir p k) p s b k hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noTail_northRun false u c i (receiveDir p k) p s b k hf)
    · exact even_receiver p s u b c k hk x ht hf
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hr) | ht
    · exact False.elim (noTail_startTile true u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_startSecond true u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_bridgeStart true u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_northCorner true u c (receiveDir p k) p s b k hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noTail_northRun true u c i (receiveDir p k) p s b k hf)
    · exact odd_receiver p s u b c k hk x ht hf

/-- Native patches cannot introduce a suffix input port. -/
theorem changed_face (q p : Parity) (u s : State) (c b : Bool) (k : Nat)
    (a : Position 3) (t : PhysicalTile 3 Label)
    (hf : changedStoreTile q u c a t (receiveDir p k) = some (.north (port p s b k))) :
    t (receiveDir p k) = some (.north (port p s b k)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> cases p <;> simp_all [port]

/-- The canonical physical target is identified including its final patch. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) :
    x.2 = (nextMove p s b k).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (nextMove p s b k).2 := by
    subst x
    have hfraw := changed_face q p u s c b k a t hf
    obtain ⟨hq,hu,hc,he⟩ := raw_receiver p q s u b c k hk (a,t) hraw hfraw
    subst q; subst u; subst c
    exact congrArg (fun m : PhysicalMove 3 Label => changedStoreTile p s b m.1 m.2) he
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp only [storeBridge,tile2] at hf
      split_ifs at hf <;> cases p <;> simp_all [port]
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- Exact source membership for each bounded suffix target. -/
theorem next_mem_native (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : nextMove p s b k ∈ nativeStorePiece p s b := by
  have hraw : rawNextMove p s b k ∈ rawStorePiece p s b := by
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals simp [rawNextMove,rawStorePiece,evenTerminal,oddTerminal,transitionOf]
  apply List.mem_flatMap.mpr
  refine ⟨_,hraw,?_⟩
  by_cases hb : (rawNextMove p s b k).1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false]
    right
    simp [nextMove,hb]
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false]
    rfl

#print axioms raw_receiver
#print axioms native_receiver
#print axioms next_mem_native
end Tile.Construction.Passes.Fan.TerminalTailReceivers
