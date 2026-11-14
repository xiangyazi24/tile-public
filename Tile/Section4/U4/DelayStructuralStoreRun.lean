/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStoreBridge0

@[expose] public section


/-! Source-indexed internal DELAY north-run receivers for the typed driver route.
The final raw row is patched on `yp`; its `ym` receiver remains unchanged. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralStoreRoute

def runMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) : PhysicalMove 3 Label :=
  let q := pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2
  (northShift (sourceStoreY (delta s b).1) q,
    changedStoreTile μ p s b q (northRunTile μ p s b i))

private theorem start_not_northPath (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (t : PhysicalTile 3 Label)
    (ht : t = startTile μ p s b ∨ t = startSecondTile μ p s b ∨
      t = bridgeStartTile μ p s b ∨ t = northCornerTile μ p s b) :
    t ym ≠ some (.north μ₀ (.northPath tr₀ j)) := by
  rcases ht with rfl | rfl | rfl | rfl
  all_goals cases p <;> simp [startTile, startSecondTile,
    bridgeStartTile, northCornerTile, tile2, ym, xp, xm, zp, zm, yp]

private theorem terminal_not_northPath (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (j : Fin (northRunCount b (delta s b).1))
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b) :
    x.2 ym ≠ some (.north μ₀ (.northPath tr₀ j.val)) := by
  cases p
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ evenTerminal μ .even s b at hx
    simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [tile2, ym, xp, xm, zp, zm]
    all_goals intro _ _ heq; exact (Nat.ne_of_gt j.isLt) heq
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ oddTerminal μ .odd s b at hx
    simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [tile2, ym, xp, xm, zp, zm]
    all_goals intro _ _ heq; exact (Nat.ne_of_gt j.isLt) heq

theorem rawStore_northPath_index (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (j : Fin (northRunCount b (delta s b).1))
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ j.val))) :
    x = (pos (storeX p) (sourceStartY b + 1 + (j.val : Int)) 2,
      northRunTile μ p s b j) ∧ μ = μ₀ ∧ transitionOf p s b = tr₀ := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (start_not_northPath μ μ₀ .even s b tr₀ j.val _
        (by simp) hf)
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals exact False.elim (start_not_northPath μ μ₀ .odd s b tr₀ j.val _
        (by simp) hf)
  · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
    subst x
    have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ ∧ i.val = j.val := by
      simpa [northRunTile, tile2, ym] using hf
    have hi : i = j := Fin.ext hkey.2.2
    subst i
    exact ⟨rfl, hkey.1, hkey.2.1⟩
  · exact False.elim (terminal_not_northPath μ μ₀ p s b tr₀ j x
      hterminal hf)

theorem nativeStore_northPath_index (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (j : Fin (northRunCount b (delta s b).1))
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ j.val))) :
    x.2 = (runMove μ p s b j).2 ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, ym, yp] at hf
    · change changedStoreTile μ p s b _ t ym = _ at hf
      simp [changedStoreTile, hbridge, ym, yp] at hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t ym = _ at hf
    have heq : changedStoreTile μ p s b q t ym = t ym := by
      simp [changedStoreTile, hbridge, ym, yp]
    rw [heq] at hf
    obtain ⟨he,hm,htr⟩ :=
      rawStore_northPath_index μ μ₀ p s b tr₀ j (q,t) hraw hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b + 1 + (j.val : Int)) 2 at hq
    change t = northRunTile μ p s b j at ht
    subst q; subst t
    exact ⟨rfl,hm,htr⟩

private theorem terminal_nonfirst_northPath (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)
    (hq : x.1 ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2) :
    x.2 ym ≠ some (.north μ₀ (.northPath tr₀ j)) := by
  cases p
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ evenTerminal μ .even s b at hx
    simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hq rfl)
    all_goals simp [tile2, ym, xp, xm, zp, zm]
  · simp only [BEq.beq, ↓reduceIte] at hx
    change x ∈ oddTerminal μ .odd s b at hx
    simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hq rfl)
    all_goals simp [tile2, ym, xp, xm, zp, zm]

private theorem rawStore_northPath_nonterminal (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b)
    (hq : x.1 ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ j))) :
    ∃ i : Fin (northRunCount b (delta s b).1),
      x = (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) ∧ μ = μ₀ ∧
        transitionOf p s b = tr₀ ∧ i.val = j := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals exact False.elim (start_not_northPath μ μ₀ .even s b tr₀ j _
        (by simp) hf)
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals exact False.elim (start_not_northPath μ μ₀ .odd s b tr₀ j _
        (by simp) hf)
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hrun
    subst x
    have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ ∧ i.val = j := by
      simpa [northRunTile, tile2, ym] using hf
    exact ⟨i,rfl,hkey.1,hkey.2.1,hkey.2.2⟩
  · exact False.elim (terminal_nonfirst_northPath μ μ₀ p s b tr₀ j x
      hterminal hq hf)

theorem nativeStore_northPath_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition) (j : Nat)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.northPath tr₀ j))) :
    ∃ i : Fin (northRunCount b (delta s b).1),
      x.2 = (runMove μ p s b i).2 ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ ∧ i.val = j := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, ym, yp] at hf
    · change changedStoreTile μ p s b _ t ym = _ at hf
      simp [changedStoreTile, hbridge, ym, yp] at hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    change changedStoreTile μ p s b q t ym = _ at hf
    have heq : changedStoreTile μ p s b q t ym = t ym := by
      simp [changedStoreTile, hbridge, ym, yp]
    rw [heq] at hf
    obtain ⟨i,he,hm,htr,hi⟩ := rawStore_northPath_nonterminal
      μ μ₀ p s b tr₀ j (q,t) hraw hbridge hf
    have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 at hq
    change t = northRunTile μ p s b i at ht
    subst q; subst t
    exact ⟨i,rfl,hm,htr,hi⟩

private theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

theorem runMove_mem_nativeStore (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (northRunCount b (delta s b).1)) :
    runMove μ p s b i ∈ nativeStorePiece μ p s b := by
  let q := pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2
  let y := sourceStoreY (delta s b).1
  have hq : q ≠ pos (storeX p) y 2 :=
    runRaw_ne_terminal p b (delta s b).1 i
  apply List.mem_flatMap.mpr
  refine ⟨(q,northRunTile μ p s b i), ?_, ?_⟩
  · simp only [rawStorePiece, List.mem_append]
    left
    right
    apply List.mem_map.mpr
    exact ⟨i,by simp,rfl⟩
  · simp [runMove, q, y, hq]

theorem delayFamily_northPath_index_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (j : Fin (northRunCount b (delta s b).1)) :
    delayFamily.fibre ym
      (some (.north μ (.northPath (transitionOf p s b) j.val))) =
        {(runMove μ p s b j).2} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.northPath (transitionOf p s b) j.val)) rfl hf
    obtain ⟨i,he,hm,htr,hi⟩ := nativeStore_northPath_any
      μ' μ p' s' b' (transitionOf p s b) j.val (q,t) hq hf
    have hp : p' = p := congrArg Transition.parity htr
    have hs : s' = s := congrArg Transition.current htr
    have hb : b' = b := congrArg Transition.readBit htr
    subst μ'; subst p'; subst s'; subst b'
    have hij : i = j := Fin.ext hi
    subst i
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,(runMove μ p s b j).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (runMove_mem_nativeStore μ p s b j))))
    · have hq := runRaw_ne_terminal p b (delta s b).1 j
      simp [runMove, changedStoreTile, northRunTile, tile2,
        ym, yp, hq]

theorem runMove_position (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (northRunCount b (delta s b).1)) :
    (runMove μ p s b i).1 =
      pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 := by
  have hlt := runY_lt b (delta s b).1 i
  simp [runMove, northShift, pos, hlt, show
    ¬sourceStoreY (delta s b).1 ≤
      sourceStartY b + 1 + (i.val : Int) from Int.not_le.mpr hlt]

private theorem runY_before_last (b w : Bool)
    (i : Fin (northRunCount b w))
    (hnext : i.val + 1 < northRunCount b w) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w - 1 := by
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hnext ⊢ <;> omega

private theorem runRaw_ne_last (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w))
    (hnext : i.val + 1 < northRunCount b w) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w - 1) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_before_last b w i hnext
  simp [pos] at hy
  omega

/-- An internal north-run edge of the actual typed driver station.  The
last run tile is excluded here because its `yp` port is patched to bridge0. -/
theorem runMove_next_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1))
    (hnext : i.val + 1 < northRunCount b (delta s b).1)
    (occupied : Finset (Position 3))
    (hprev : pos (storeX p) (sourceStartY b + (i.val : Int)) 2 ∈ occupied)
    (hvacant : (runMove μ p s b ⟨i.val + 1,hnext⟩).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨runMove μ p s b i, yp, runMove μ p s b ⟨i.val + 1,hnext⟩⟩ := by
  let j : Fin (northRunCount b (delta s b).1) := ⟨i.val + 1,hnext⟩
  let q := pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2
  have hlast : q ≠ pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 :=
    runRaw_ne_last p b (delta s b).1 i hnext
  have hterm : q ≠ pos (storeX p) (sourceStoreY (delta s b).1) 2 :=
    runRaw_ne_terminal p b (delta s b).1 i
  refine ⟨?_, hvacant, ?_, ?_⟩
  · rw [runMove_position μ p s b i, runMove_position μ p s b j]
    change nbr (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2) yp =
      pos (storeX p) (sourceStartY b + 1 + (j.val : Int)) 2
    ext k
    fin_cases k <;> norm_num [j, nbr, Position.translate,
      Direction.step, AxisSign.coefficient, yp, pos] <;> omega
  · have hface : (runMove μ p s b i).2 yp =
        some (.north μ (.northPath (transitionOf p s b) j.val)) := by
      simp [runMove, changedStoreTile, northRunTile, tile2,
        yp, ym, q, hlast, hterm, j]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.northPath (transitionOf p s b) j.val))) t]
    rw [hstock]
    rw [← Family.mem_fibre, delayFamily_northPath_index_fibre]
  · intro d hne
    by_cases hym : d = ym
    · left
      subst d
      have hgeom : nbr (pos (storeX p)
          (sourceStartY b + 1 + (i.val : Int)) 2) ym =
          pos (storeX p) (sourceStartY b + (i.val : Int)) 2 := by
        ext k
        fin_cases k <;> norm_num [nbr, Position.translate,
          Direction.step, AxisSign.coefficient, ym, pos] <;> omega
      rw [runMove_position μ p s b i, hgeom]
      exact hprev
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, runMove, changedStoreTile,
        northRunTile, tile2, hym, hyp, q, hlast, hterm]

#check delayFamily_northPath_index_fibre
#print axioms delayFamily_northPath_index_fibre
#check runMove_next_localStep
#print axioms runMove_next_localStep

end Tile.Section4.U4.DelayStructuralStoreRun
