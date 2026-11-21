/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreEntryRoute

@[expose] public section


/-! Source receiver decoding for the three private store-start edges.
These are the optional parity jog and the two upward edges before the
northbound run; they feed the complete native-store route. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreStart
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- The direction receiving each source store-start port. -/
def receiveDir : StoreEdge → Direction 3
  | .saSa2 => xp | .saSb | .sbSc => zm

/-- The source move selected by a receiving store-start port. -/
def receiver (p : Parity) (s : State) (b : Bool) : StoreEdge →
    Position 3 × PhysicalTile 3 Label
  | .saSa2 => (pos (-1) (sourceStartY b) 0,startSecondTile p s b)
  | .saSb => (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b)
  | .sbSc => (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b)

/-- Full transition labels retain the source parity, state and read bit. -/
theorem transition_key (p q : Parity) (s u : State) (b c : Bool)
    (h : transition q u c = transition p s b) : q = p ∧ u = s ∧ c = b := by
  exact ⟨congrArg Transition.parity h,congrArg Transition.current h,
    congrArg Transition.readBit h⟩

/-- Tiles beyond the store-start prefix have no store-start edge label. -/
def NoStart (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (tr : Transition) (k : StoreEdge),
    t e ≠ some (.north (.store tr k))

private theorem noStart_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr k, g₁ ≠ .north (.store tr k))
    (h₂ : ∀ tr k, g₂ ≠ .north (.store tr k)) :
    NoStart (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr k (Option.some.inj h)
  · exact fun h => h₂ tr k (Option.some.inj h)
  · simp

private theorem noStart_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoStart (northRunTile p s b i) := by
  apply noStart_tile2 <;> intro tr k <;> simp

private theorem noStart_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoStart x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noStart_tile2 <;> intro tr k <;> simp

private theorem noStart_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoStart x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noStart_tile2 <;> intro tr k <;> simp

/-- Every store-start-labelled source move is one of the four initial rows. -/
theorem raw_profile (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece p s b) :
    x = (pos 0 (sourceStartY b) 0,startTile p s b) ∨
    x = receiver p s b .saSa2 ∨ x = receiver p s b .saSb ∨
    x = receiver p s b .sbSc ∨ NoStart x.2 := by
  cases p
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_run false s b i))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_evenTerminal false s b x hterm))))
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_run true s b i))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_oddTerminal true s b x hterm))))

/-- Matching a receiving port recovers the whole source move, including its
position. The outgoing faces cannot be mistaken for incoming faces. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool) (k : StoreEdge)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 (receiveDir k) = some (.north (.store (transition p s b) k))) :
    x = receiver p s b k := by
  rcases raw_profile q u c x hx with rfl | rfl | rfl | rfl | hn
  · cases q <;> cases k <;>
      simp [startTile,tile2,receiveDir,xp,xm,yp,ym,zp,zm] at hf
  · cases k <;> simp [receiver,startSecondTile,tile2,receiveDir,xp,xm,zp,zm] at hf
    obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf
    subst q; subst u; subst c
    rfl
  · cases k <;> simp [receiver,bridgeStartTile,tile2,receiveDir,xp,xm,zp,zm] at hf
    obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf
    subst q; subst u; subst c
    rfl
  · cases k <;> simp [receiver,northCornerTile,tile2,receiveDir,xp,xm,yp,ym,zp,zm] at hf
    obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf
    subst q; subst u; subst c
    rfl
  · exact False.elim (hn _ _ _ hf)

/-- All reader-side store prefix rows lie strictly below both north17
patch levels, independent of the encoded transition. -/
theorem changed_low (q : Parity) (u : State) (c b : Bool)
    (a : Position 3) (ha : a 1 = sourceStartY b) (t : PhysicalTile 3 Label) :
    changedStoreTile q u c a t = t := by
  have hy : sourceStartY b ≠ sourceStoreY (output u c).1 := by
    cases b <;> cases (output u c).1 <;> decide
  have hym : sourceStartY b ≠ sourceStoreY (output u c).1 - 1 := by
    cases b <;> cases (output u c).1 <;> decide
  have hn (x z : Int) : a ≠ pos x (sourceStoreY (output u c).1) z := by
    intro h
    have h' := congrFun h (1 : Fin 3)
    change a 1 = sourceStoreY (output u c).1 at h'
    exact hy (ha.symm.trans h')
  have hm : a ≠ pos (storeX q) (sourceStoreY (output u c).1 - 1) 2 := by
    intro h
    have h' := congrFun h (1 : Fin 3)
    change a 1 = sourceStoreY (output u c).1 - 1 at h'
    exact hym (ha.symm.trans h')
  funext e
  simp [changedStoreTile,hn,hm]

/-- The store-start labels cannot be introduced by a north17/excursion patch. -/
theorem changed_face (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (e : Direction 3)
    (tr : Transition) (k : StoreEdge)
    (hf : changedStoreTile q u c a t e = some (.north (.store tr k))) :
    t e = some (.north (.store tr k)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> simp_all

/-- The SA→SB upward port receives precisely the original bridge-start tile
in the north17-patched native store. -/
theorem native_lift_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 zm = some (.north (.store (transition p s b) .saSb))) :
    x.2 = bridgeStartTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = bridgeStartTile p s b := by
    subst x
    have hfraw := changed_face q u c a t zm (transition p s b) .saSb hf
    have he := raw_receiver p q s u b c .saSb (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change a = pos (storeX p) (sourceStartY b) 1 at ha
    change t = bridgeStartTile p s b at ht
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

/-- The exact bridge-start move survives north17 translation and patching. -/
theorem lift_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b) ∈
      rawStorePiece p s b := by cases p <;> simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos (storeX p) (sourceStartY b) 1 ≠
      pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (1 : Int) = 2 at h
    omega
  have hshift : northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStartY b) 1) = pos (storeX p) (sourceStartY b) 1 := by
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hz,hshift,changed_low p s b b (pos (storeX p) (sourceStartY b) 1) rfl]

#print axioms raw_receiver
#print axioms native_lift_receiver
#print axioms lift_mem_native
end Tile.Construction.Passes.Fan.StoreStart
