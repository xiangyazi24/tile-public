/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Driver
public import Tile.Construction.Passes.Delay.StoreCorner

@[expose] public section


/-! The first north-run receiver of the actual DELAY station route.  The
constructor classifier in StoreRoute already excludes all non-store families;
this file resolves the remaining native-store source position. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreNorth

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.StoreRoute

theorem northRunCount_pos (b w : Bool) : 0 < northRunCount b w := by
  cases b <;> cases w <;> decide

def firstNorthRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Label :=
  northRunTile μ p s b ⟨0, northRunCount_pos b (delta s b).1⟩

private theorem start_ym_ne (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition) (t : PhysicalTile 3 Label)
    (ht : t = startTile μ p s b ∨ t = startSecondTile μ p s b ∨
      t = bridgeStartTile μ p s b ∨ t = northCornerTile μ p s b) :
    t ym ≠ some (.north μ₀ (.northPath tr₀ 0)) := by
  rcases ht with rfl | rfl | rfl | rfl
  all_goals cases p <;> simp [startTile, startSecondTile,
    bridgeStartTile, northCornerTile, tile2, ym, xp, xm, zp, zm, yp]

private theorem terminal_ym_ne (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b) :
    x.2 ym ≠ some (.north μ₀ (.northPath tr₀ 0)) := by
  cases p
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ evenTerminal μ .even s b at hx
    simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [tile2, ym, xp, xm, zp, zm]
    all_goals
      intro _ _ hzero
      exact (Nat.ne_of_gt (northRunCount_pos b (delta s b).1)) hzero
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ oddTerminal μ .odd s b at hx
    simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [tile2, ym, xp, xm, zp, zm]
    all_goals
      intro _ _ hzero
      exact (Nat.ne_of_gt (northRunCount_pos b (delta s b).1)) hzero

theorem rawStore_northPath0_any (μ μ₀ : Mode) (p : Parity) (s : DState)
    (b : Bool) (tr₀ : Transition) (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ 0))) :
    x = (pos (storeX p) (sourceStartY b + 1) 2,
      firstNorthRunTile μ p s b) ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (start_ym_ne μ μ₀ .even s b tr₀ _
        (by simp) hf)
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals exact False.elim (start_ym_ne μ μ₀ .odd s b tr₀ _
        (by simp) hf)
  · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
    subst x
    have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ ∧ i.val = 0 := by
      simpa [northRunTile, tile2, ym] using hf
    have hi : i = ⟨0, northRunCount_pos b (delta s b).1⟩ :=
      Fin.ext hkey.2.2
    subst i
    exact ⟨by simp [firstNorthRunTile], hkey.1, hkey.2.1⟩
  · exact False.elim (terminal_ym_ne μ μ₀ p s b tr₀ x
      hterminal hf)

private theorem firstY_sep (b w : Bool) :
    sourceStartY b + 1 ≠ sourceStoreY w - 1 ∧
    sourceStartY b + 1 ≠ sourceStoreY w := by
  cases b <;> cases w <;> decide

private theorem changedStore_ym_of_ne (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hq : q ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2) :
    changedStoreTile μ p s b q t ym = t ym := by
  simp [changedStoreTile, ym, yp, hq]

theorem nativeStore_northPath0_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ 0))) :
    x.2 = firstNorthRunTile μ p s b ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, ym, yp] at hf
    · change changedStoreTile μ p s b _ t ym = _ at hf
      simp [changedStoreTile, hbridge, ym, yp] at hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t ym = _ at hf
    rw [changedStore_ym_of_ne μ p s b q t hbridge] at hf
    obtain ⟨he,hm,htr⟩ := rawStore_northPath0_any μ μ₀ p s b tr₀ (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b + 1) 2 at hq
    change t = firstNorthRunTile μ p s b at ht
    subst q; subst t
    have hsep := firstY_sep b (delta s b).1
    exact ⟨by simp [changedStoreTile, pos, yp, ym, hsep.1, hsep.2], hm, htr⟩

theorem firstNorthRun_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, firstNorthRunTile μ p s b) ∈ nativeStorePiece μ p s b := by
  let q := pos (storeX p) (sourceStartY b + 1) 2
  let y := sourceStoreY (delta s b).1
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q, firstNorthRunTile μ p s b), ?_, ?_⟩
  · simp only [rawStorePiece, List.mem_append]
    left
    right
    apply List.mem_map.mpr
    refine ⟨⟨0, northRunCount_pos b (delta s b).1⟩, by simp, ?_⟩
    simp [q, firstNorthRunTile]
  · have hsep := firstY_sep b (delta s b).1
    simp [q,y,changedStoreTile,pos,yp,ym,hsep.1,hsep.2]

theorem delayFamily_northPath0_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre ym
      (some (.north μ (.northPath (transitionOf p s b) 0))) =
        {firstNorthRunTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.northPath (transitionOf p s b) 0)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_northPath0_any μ' μ p' s' b'
      (transitionOf p s b) (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := firstNorthRun_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [firstNorthRunTile, northRunTile, tile2, ym]

#check rawStore_northPath0_any
#print axioms rawStore_northPath0_any
#check delayFamily_northPath0_fibre
#print axioms delayFamily_northPath0_fibre

/-- The corner rises north into the first run tile; its vertical input is
blocked by the already placed bridge start. -/
theorem corner_firstRun_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hbridge : pos (storeX p) (sourceStartY b) 1 ∈ occupied)
    (hvacant : pos (storeX p) (sourceStartY b + 1) 2 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 2, northCornerTile μ p s b), yp,
        (pos (storeX p) (sourceStartY b + 1) 2,
          firstNorthRunTile μ p s b)⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 2) yp =
      pos (storeX p) (sourceStartY b + 1) 2
    cases p <;> cases b <;> decide
  · have hface : northCornerTile μ p s b yp =
        some (.north μ (.northPath (transitionOf p s b) 0)) := by
      simp [northCornerTile, tile2, yp, zm]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.northPath (transitionOf p s b) 0))) t]
    rw [hstock]
    simp only [Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_northPath0_fibre]
  · intro d hne
    by_cases hzm : d = zm
    · left
      subst d
      have hgeom : nbr (pos (storeX p) (sourceStartY b) 2) zm =
          pos (storeX p) (sourceStartY b) 1 := by
        cases p <;> cases b <;> decide
      rw [hgeom]
      exact hbridge
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, northCornerTile, tile2, hzm, hyp]

#check corner_firstRun_localStep
#print axioms corner_firstRun_localStep

end Tile.Construction.Passes.Delay.StoreNorth
