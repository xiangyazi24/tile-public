/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreTerminalEntry

@[expose] public section


/-! The first interior terminal edge, separately keyed by the source parity:
evenJog 0 goes east; oddRepair 0 goes down. No later terminal edge is checked. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.TerminalFirstReceivers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StoreStart

/-- The parity-specific first terminal output label. -/
def port (p : Parity) (s : State) (b : Bool) : NorthPort :=
  if p then .oddRepair (transition p s b) 0 else .evenJog (transition p s b) 0

/-- The receiving direction on the second terminal row. -/
def receiveDir (p : Parity) : Direction 3 := if p then zp else xm

/-- The raw second terminal move retains the source next-edge label. -/
def rawNextMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  if p then (pos (-1) (sourceStoreY (output s b).1) 1,
    tile2 zp (.north (.oddRepair (transition p s b) 0)) xp
        (.north (.oddRepair (transition p s b) 1)))
  else (pos 1 (sourceStoreY (output s b).1) 2,
    tile2 xm (.north (.evenJog (transition p s b) 0)) xp (.north (.evenJog (transition p s b) 1)))

/-- The second terminal row after the north17 translation. Its tile is unpatched. -/
def nextMove (p : Parity) (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (pos (if p then -1 else 1) (sourceStoreY (output s b).1 + 1) (if p then 1 else 2),
    (rawNextMove p s b).2)

/-- Absence of both parity-specific first terminal ports. -/
def NoFirst (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (s : State) (b : Bool), t e ≠ some (.north (port p s b))

private theorem noFirst_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (port p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (port p s b)) :
    NoFirst (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

private theorem noFirst_startTile (p : Parity) (s : State) (b : Bool) :
    NoFirst (startTile p s b) := by
  cases p <;> apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]
private theorem noFirst_startSecond (p : Parity) (s : State) (b : Bool) :
    NoFirst (startSecondTile p s b) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]
private theorem noFirst_bridgeStart (p : Parity) (s : State) (b : Bool) :
    NoFirst (bridgeStartTile p s b) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]
private theorem noFirst_northCorner (p : Parity) (s : State) (b : Bool) :
    NoFirst (northCornerTile p s b) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]
private theorem noFirst_northRun (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoFirst (northRunTile p s b i) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]

private theorem even_receiver (p : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ evenTerminal false u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases p
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
    obtain ⟨_,hu,hc⟩ := transition_key false false s u b c hf
    subst u; subst c
    rfl
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf

private theorem odd_receiver (p : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ oddTerminal true u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases p
  · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
  · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
    obtain ⟨_,hu,hc⟩ := transition_key true true s u b c hf
    subst u; subst c
    rfl

/-- The receiving face recovers exactly the second source terminal move. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hr) | ht
    · exact False.elim (noFirst_startTile false u c _ p s b hf)
    · exact False.elim (noFirst_bridgeStart false u c _ p s b hf)
    · exact False.elim (noFirst_northCorner false u c _ p s b hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noFirst_northRun false u c i _ p s b hf)
    · exact even_receiver p s u b c x ht hf
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hr) | ht
    · exact False.elim (noFirst_startTile true u c _ p s b hf)
    · exact False.elim (noFirst_startSecond true u c _ p s b hf)
    · exact False.elim (noFirst_bridgeStart true u c _ p s b hf)
    · exact False.elim (noFirst_northCorner true u c _ p s b hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noFirst_northRun true u c i _ p s b hf)
    · exact odd_receiver p s u b c x ht hf

/-- The second row misses every patch site, by x in the even case and z in the odd case. -/
theorem changed_next (q p : Parity) (u s : State) (c b : Bool) :
    changedStoreTile q u c (rawNextMove p s b).1 (rawNextMove p s b).2 = (rawNextMove p s b).2 := by
  have hs (y : Int) : (rawNextMove p s b).1 ≠ pos (storeX q) y 2 := by
    intro he
    have h0 := congrFun he (0 : Fin 3)
    have h2 := congrFun he (2 : Fin 3)
    cases p <;> cases q
    all_goals first | (change (1 : Int) = 0 at h0; omega) |
      (change (1 : Int) = -1 at h0; omega) | (change (1 : Int) = 2 at h2; omega)
  have hd (y : Int) : (rawNextMove p s b).1 ≠ pos 2 y 0 := by
    intro he
    have h0 := congrFun he (0 : Fin 3)
    have h2 := congrFun he (2 : Fin 3)
    cases p
    · change (1 : Int) = 2 at h0; omega
    · change (1 : Int) = 0 at h2; omega
  funext e
  simp [changedStoreTile,hs,hd]

/-- No native patch introduces either first-terminal port. -/
theorem changed_face (q p : Parity) (u s : State) (c b : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label)
    (hf : changedStoreTile q u c a t (receiveDir p) = some (.north (port p s b))) :
    t (receiveDir p) = some (.north (port p s b)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> cases p <;> simp_all [port]

/-- Native receiving types coincide with the unpatched second terminal tile. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x.2 = (nextMove p s b).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (nextMove p s b).2 := by
    subst x
    have hfraw := changed_face q p u s c b a t hf
    have he := raw_receiver p q s u b c (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    dsimp only at ha ht
    rw [ha,ht]
    exact changed_next q p u s c b
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      cases p <;> simp [storeBridge,tile2,receiveDir,port,xm,ym,yp,zp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The next source move appears in the actual native store after translation. -/
theorem next_mem_native (p : Parity) (s : State) (b : Bool) :
    nextMove p s b ∈ nativeStorePiece p s b := by
  have hraw : rawNextMove p s b ∈ rawStorePiece p s b := by
    cases p <;> simp [rawNextMove,rawStorePiece,evenTerminal,oddTerminal,transitionOf]
  apply List.mem_flatMap.mpr
  refine ⟨_,hraw,?_⟩
  have hs : northShift (sourceStoreY (output s b).1) (rawNextMove p s b).1 =
      (nextMove p s b).1 := by
    cases p <;> simp [northShift,rawNextMove,nextMove,pos]
  have ht := changed_next p p s s b b
  by_cases hb : (rawNextMove p s b).1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · have h0 := congrFun hb (0 : Fin 3)
    have h2 := congrFun hb (2 : Fin 3)
    cases p
    · change (1 : Int) = 0 at h0; omega
    · change (1 : Int) = 2 at h2; omega
  · simp [hb,hs,ht,nextMove]

#print axioms raw_receiver
#print axioms native_receiver
#print axioms next_mem_native
end Tile.Construction.Passes.Fan.TerminalFirstReceivers
