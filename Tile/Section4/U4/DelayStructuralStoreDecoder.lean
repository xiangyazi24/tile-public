/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStoreRoute
public import Tile.Section4.U4.DelayStructuralStoreReceivers

@[expose] public section


/-! Source membership decoder for the odd start-second store receiver used by
`PassDriverDelay.delay_obligations`. Parity is split before exposing source
list membership, so the optional odd cell is never coerced into the even path. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStoreDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralStoreReceivers
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralStoreRoute

private theorem other_xp (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : t = startTile μ p s b ∨ t = bridgeStartTile μ p s b ∨
      t = northCornerTile μ p s b ∨
      (∃ i : Fin (northRunCount b (delta s b).1), t = northRunTile μ p s b i)) :
    t xp ≠ some (.north μ (.store (transitionOf p s b) .saSa2)) := by
  rcases ht with rfl | rfl | rfl | ⟨i,rfl⟩
  · cases p <;> simp [startTile, tile2, xp, xm, zp]
  all_goals simp [bridgeStartTile, northCornerTile, northRunTile,
      tile2, xp, xm, zm, yp, ym]


private theorem even_terminal_xp (μ : Mode) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ evenTerminal μ .even s b) :
    x.2 xp ≠ some (.north μ (.store (transitionOf .even s b) .saSa2)) := by
  simp only [evenTerminal, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, xp, xm, zm, zp, ym]

private theorem odd_terminal_xp (μ : Mode) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ oddTerminal μ .odd s b) :
    x.2 xp ≠ some (.north μ (.store (transitionOf .odd s b) .saSa2)) := by
  simp only [oddTerminal, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, xp, xm, zm, zp, ym]

/-- The only data carried by the odd second-start incoming port is the
source mode and semantic transition. -/
theorem startSecond_saSa2_parameters (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (hf : startSecondTile μ p s b xp = some (.north μ₀ (.store tr₀ .saSa2))) :
    μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  simpa [startSecondTile, tile2, xp] using hf

private theorem other_xp_any (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (t : PhysicalTile 3 DelayStructuralCore.Label)
    (ht : t = startTile μ p s b ∨ t = bridgeStartTile μ p s b ∨
      t = northCornerTile μ p s b ∨
      (∃ i : Fin (northRunCount b (delta s b).1), t = northRunTile μ p s b i)) :
    t xp ≠ some (.north μ₀ (.store tr₀ .saSa2)) := by
  rcases ht with rfl | rfl | rfl | ⟨i,rfl⟩
  · cases p <;> simp [startTile, tile2, xp, xm, zp]
  all_goals simp [bridgeStartTile, northCornerTile, northRunTile,
      tile2, xp, xm, zm, yp, ym]

private theorem even_terminal_xp_any (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ evenTerminal μ .even s b) :
    x.2 xp ≠ some (.north μ₀ (.store tr₀ .saSa2)) := by
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, xp, xm, zm, zp, ym]

private theorem odd_terminal_xp_any (μ μ₀ : Mode) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ oddTerminal μ .odd s b) :
    x.2 xp ≠ some (.north μ₀ (.store tr₀ .saSa2)) := by
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2, xp, xm, zm, zp, ym]

/-- A source `.saSa2` receiver keeps exactly the transition encoded by its
face, without assuming that it equals the queried station parameters. -/
theorem rawStore_saSa2_any (μ μ₀ : Mode) (p : Parity) (s : DState) (b : Bool)
    (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 xp = some (.north μ₀ (.store tr₀ .saSa2))) :
    p = .odd ∧ x = (pos (-1) (sourceStartY b) 0, startSecondTile μ p s b) ∧
      μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  cases p
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (other_xp_any μ μ₀ .even s b tr₀ _ (by simp) hf)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_xp_any μ μ₀ .even s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (even_terminal_xp_any μ μ₀ s b tr₀ x hterm hf)
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp only [List.mem_append, beq_self_eq_true, ↓reduceIte,
        List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hstart
      rcases hstart with (hfirst | hsecond) | hthird | hfourth
      · subst x
        exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _ (Or.inl rfl) hf)
      · subst x
        obtain ⟨rfl, htr⟩ := startSecond_saSa2_parameters μ μ₀ .odd s b tr₀ hf
        exact ⟨rfl, rfl, rfl, htr⟩
      · subst x
        exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inl rfl)) hf)
      · subst x
        exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _
          (Or.inr (Or.inr (Or.inl rfl))) hf)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_xp_any μ μ₀ .odd s b tr₀ _
        (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (odd_terminal_xp_any μ μ₀ s b tr₀ x hterm hf)

/-- The `.saSa2` source port occurs on the odd second start tile only. -/
theorem rawStore_saSa2_receiver (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 xp = some (.north μ (.store (transitionOf p s b) .saSa2))) :
    p = .odd ∧ x = (pos (-1) (sourceStartY b) 0, startSecondTile μ p s b) := by
  cases p
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp only [List.mem_append, List.mem_singleton, List.not_mem_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hstart
      simp at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (other_xp μ .even s b _
        (by simp) hf)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_xp μ .even s b _ (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (even_terminal_xp μ s b x hterm hf)
  · simp only [rawStorePiece, List.mem_append] at hx
    rcases hx with (hstart | hrun) | hterm
    · simp only [List.mem_append, beq_self_eq_true, ↓reduceIte,
        List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hstart
      rcases hstart with (hfirst | hsecond) | hthird | hfourth
      · subst x
        exact False.elim (other_xp μ .odd s b _ (Or.inl rfl) hf)
      · subst x
        exact ⟨rfl, rfl⟩
      · subst x
        exact False.elim (other_xp μ .odd s b _ (Or.inr (Or.inl rfl)) hf)
      · subst x
        exact False.elim (other_xp μ .odd s b _ (Or.inr (Or.inr (Or.inl rfl))) hf)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
      exact False.elim (other_xp μ .odd s b _ (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))) hf)
    · exact False.elim (odd_terminal_xp μ s b x hterm hf)


/-- The inserted bridge is vertical; a native `.saSa2` receiver is the
source's odd second start tile after the north17 patch. -/
theorem nativeStore_saSa2_receiver (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 xp = some (.north μ (.store (transitionOf p s b) .saSa2))) :
    p = .odd ∧ x.2 = startSecondTile μ p s b := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, xp, ym, yp] at hf
    · change changedStoreTile μ p s b _ t xp = _ at hf
      rw [changedStore_xp] at hf
      have h := rawStore_saSa2_receiver μ p s b (q,t)
        (by simpa only [hbridge] using hraw) hf
      rcases h with ⟨hp, he⟩
      have hq := congrArg Prod.fst he
      have ht := congrArg Prod.snd he
      change q = pos (-1) (sourceStartY b) 0 at hq
      change t = startSecondTile μ p s b at ht
      rw [hbridge] at hq
      have hz := congrFun hq 2
      change (2 : Int) = 0 at hz
      omega
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t xp = _ at hf
    rw [changedStore_xp] at hf
    have h := rawStore_saSa2_receiver μ p s b (q,t) hraw hf
    rcases h with ⟨hp, he⟩
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (-1) (sourceStartY b) 0 at hq
    change t = startSecondTile μ p s b at ht
    subst q; subst t
    exact ⟨hp, by simp [changedStoreTile, pos, yp, ym]⟩

/-- The native bridge cannot create an extra `.saSa2` receiver; the
surviving tile and encoded transition come from the odd source start. -/
theorem nativeStore_saSa2_any (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 xp = some (.north μ₀ (.store tr₀ .saSa2))) :
    p = .odd ∧ x.2 = startSecondTile μ p s b ∧
      μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, xp, ym, yp] at hf
    · change changedStoreTile μ p s b _ t xp = _ at hf
      rw [changedStore_xp] at hf
      obtain ⟨hp, he, hm, htr⟩ := rawStore_saSa2_any μ μ₀ p s b tr₀
        (q,t) (by simpa only [hbridge] using hraw) hf
      have hq := congrArg Prod.fst he
      change q = pos (-1) (sourceStartY b) 0 at hq
      rw [hbridge] at hq
      have hz := congrFun hq 2
      change (2 : Int) = 0 at hz
      omega
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t xp = _ at hf
    rw [changedStore_xp] at hf
    obtain ⟨hp, he, hm, htr⟩ := rawStore_saSa2_any μ μ₀ p s b tr₀ (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (-1) (sourceStartY b) 0 at hq
    change t = startSecondTile μ p s b at ht
    subst q; subst t
    exact ⟨hp, by simp [changedStoreTile, pos, yp, ym], hm, htr⟩

/-- The source odd second start survives the native north17 translation. -/
theorem startSecond_mem_nativeStore (μ : Mode) (s : DState) (b : Bool) :
    ∃ q, (q, startSecondTile μ .odd s b) ∈ nativeStorePiece μ .odd s b := by
  let q := pos (-1) (sourceStartY b) 0
  let y := sourceStoreY (delta s b).1
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q, startSecondTile μ .odd s b), ?_, ?_⟩
  · simp [rawStorePiece, q]
  · simp [q, y, changedStoreTile, pos, yp, ym]

/-- Exact typed whole-family receiver fibre of the odd reader/store handoff.
The transition record itself fixes parity, current state and read bit. -/
theorem delayFamily_store_saSa2_fibre (μ : Mode) (s : DState) (b : Bool) :
    delayFamily.fibre xp (some (.north μ (.store (transitionOf .odd s b) .saSa2))) =
      {startSecondTile μ .odd s b} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht xp
      (.north μ (.store (transitionOf .odd s b) .saSa2)) rfl hf
    obtain ⟨hp,he,hm,htr⟩ := nativeStore_saSa2_any μ' μ p' s' b'
      (transitionOf .odd s b) (q,t) hq hf
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := startSecond_mem_nativeStore μ s b
      refine ⟨μ,.odd,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [startSecondTile, tile2, xp]

/-- Source odd parity places the second start tile immediately west of the
first; the parent to the east blocks its other occupied face. -/
theorem odd_startSecond_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos 1 (sourceStartY b) 0 ∈ occupied)
    (hvacant : pos (-1) (sourceStartY b) 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 0 (sourceStartY b) 0, startTile μ .odd s b), xm,
        (pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b)⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos 0 (sourceStartY b) 0) xm = pos (-1) (sourceStartY b) 0
    cases b <;> decide
  · have hface : startTile μ .odd s b xm =
        some (.north μ (.store (transitionOf .odd s b) .saSa2)) := by
      simp [startTile, tile2, xm, xp]
    have hop : xm.opposite = xp := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (xp, some (.north μ (.store (transitionOf .odd s b) .saSa2))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Family.mem_fibre, delayFamily_store_saSa2_fibre]
  · intro d hne
    by_cases hxp : d = xp
    · left
      subst d
      have hgeom : nbr (pos 0 (sourceStartY b) 0) xp =
          pos 1 (sourceStartY b) 0 := by
        cases b <;> decide
      rw [hgeom]
      exact hparent
    · right
      simp [indexedIncoming, startTile, tile2, hne, hxp]

#check nativeStore_saSa2_receiver
#print axioms nativeStore_saSa2_receiver
#check startSecond_saSa2_parameters
#print axioms startSecond_saSa2_parameters
#check nativeStore_saSa2_any
#print axioms nativeStore_saSa2_any
#check delayFamily_store_saSa2_fibre
#print axioms delayFamily_store_saSa2_fibre
#check odd_startSecond_localStep
#print axioms odd_startSecond_localStep

#check rawStore_saSa2_receiver
#print axioms rawStore_saSa2_receiver

end Tile.Section4.U4.DelayStructuralStoreDecoder
