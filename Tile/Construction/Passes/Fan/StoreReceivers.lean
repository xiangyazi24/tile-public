/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ExcursionExit

@[expose] public section


/-! Source store entry decoding for the reader-to-store handoff. The SA
port identifies the semantic parity/control/read key before any store patch. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreReceivers
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- Absence of every store-entry port from every physical face. -/
def NoSA (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (s : State) (b : Bool), t e ≠ some (.north (.sa p s b))

private theorem noSA_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (.sa p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (.sa p s b)) :
    NoSA (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

private theorem noSA_startSecond (p : Parity) (s : State) (b : Bool) :
    NoSA (startSecondTile p s b) := by
  apply noSA_tile2 <;> intro q u c <;> simp

private theorem noSA_bridgeStart (p : Parity) (s : State) (b : Bool) :
    NoSA (bridgeStartTile p s b) := by
  apply noSA_tile2 <;> intro q u c <;> simp

private theorem noSA_northCorner (p : Parity) (s : State) (b : Bool) :
    NoSA (northCornerTile p s b) := by
  apply noSA_tile2 <;> intro q u c <;> simp

private theorem noSA_northRun (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoSA (northRunTile p s b i) := by
  apply noSA_tile2 <;> intro q u c <;> simp

private theorem noSA_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoSA x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> intro q u c <;> simp

private theorem noSA_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoSA x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> intro q u c <;> simp

/-- Only the initial source store row can carry an SA port. -/
theorem rawStore_sa_profile (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b,
      x = (pos 0 (sourceStartY b) 0,startTile p s b) ∨ NoSA x.2 := by
  cases p
  · intro x hx
    simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (noSA_bridgeStart false s b)
    · exact Or.inr (noSA_northCorner false s b)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (noSA_northRun false s b i)
    · exact Or.inr (noSA_evenTerminal false s b x hterm)
  · intro x hx
    simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (noSA_startSecond true s b)
    · exact Or.inr (noSA_bridgeStart true s b)
    · exact Or.inr (noSA_northCorner true s b)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (noSA_northRun true s b i)
    · exact Or.inr (noSA_oddTerminal true s b x hterm)

/-- The SA receiving face recovers the complete semantic reader key. -/
theorem start_receiver_label (p q : Parity) (s u : State) (b c : Bool)
    (hf : startTile q u c xp = some (.north (.sa p s b))) :
    q = p ∧ u = s ∧ c = b := by
  cases q <;> simpa [startTile,tile2,xp,xm,zp] using hf

/-- North17 bridges and the excursion patch introduce no SA port. -/
theorem noSA_changedStore (p : Parity) (s : State) (b : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (ht : NoSA t) :
    NoSA (changedStoreTile p s b a t) := by
  intro e q u c
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e q u c

/-- The entry row is outside every north17 and excursion patch site. -/
theorem changedStore_start (p : Parity) (s : State) (b : Bool) :
    changedStoreTile p s b (pos 0 (sourceStartY b) 0) (startTile p s b) = startTile p s b := by
  have hz : ∀ x y : Int, pos 0 (sourceStartY b) 0 ≠ pos x y 2 := by
    intro x y he
    have h := congrFun he (2 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  have hx : ∀ y : Int, pos 0 (sourceStartY b) 0 ≠ pos 2 y 0 := by
    intro y he
    have h := congrFun he (0 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  funext e
  simp [changedStoreTile,hz,hx]

/-- Patching a raw source store cannot introduce another SA receiver. -/
theorem patched_rawStore_sa_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : changedStoreTile q u c x.1 x.2 xp = some (.north (.sa p s b))) :
    changedStoreTile q u c x.1 x.2 = startTile p s b := by
  rcases rawStore_sa_profile q u c x hx with he | hn
  · subst x
    rw [changedStore_start] at hf ⊢
    obtain ⟨hq,hu,hc⟩ := start_receiver_label p q s u b c hf
    subst q
    subst u
    subst c
    rfl
  · exact False.elim (noSA_changedStore q u c x.1 x.2 hn xp p s b hf)

/-- The inserted north17 bridge carries no SA port; all other native rows
inherit the raw source classification. -/
theorem nativeStore_sa_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 xp = some (.north (.sa p s b))) : x.2 = startTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · subst a
    simp only [↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have hn : NoSA (storeBridge q u c).2 := by
        apply noSA_tile2 <;> intro p s b <;> simp
      exact False.elim (hn xp p s b hf)
    · exact patched_rawStore_sa_receiver p q s u b c _ hraw hf
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    subst x
    exact patched_rawStore_sa_receiver p q s u b c (a,t) hraw hf

/-- The reader-side store entry is below the north17 insertion threshold. -/
theorem start_position (b w : Bool) :
    northShift (sourceStoreY w) (pos 0 (sourceStartY b) 0) = pos 0 (sourceStartY b) 0 := by
  cases b <;> cases w <;> decide

/-- The source entry receiver occurs at the original native store start. -/
theorem start_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos 0 (sourceStartY b) 0,startTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos 0 (sourceStartY b) 0,startTile p s b) ∈ rawStorePiece p s b := by
    cases p <;> simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos 0 (sourceStartY b) 0 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  simp [hz,start_position,changedStore_start]

#print axioms rawStore_sa_profile
#print axioms start_receiver_label
#print axioms changedStore_start
#print axioms nativeStore_sa_receiver
#print axioms start_mem_native
end Tile.Construction.Passes.Fan.StoreReceivers
