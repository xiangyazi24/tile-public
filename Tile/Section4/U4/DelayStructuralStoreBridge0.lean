/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStoreNorth

@[expose] public section


/-! The inserted store bridge at the end of the native north run.  The
`.bridge tr 0` label is distinct from the return bridge's number `1`. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStoreBridge0

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralStoreRoute

private theorem rawStore_no_bridge0_ym (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b z : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ rawStorePiece μ p s b) :
    x.2 ym ≠ some (.north μ₀ (.bridge tr₀ 0 z)) := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterminal
  · cases p
    · simp [storeX] at hstart
      rcases hstart with rfl | rfl | rfl
      all_goals simp [startTile, bridgeStartTile, northCornerTile,
        tile2, ym, xp, xm, yp, zp, zm]
    · simp [storeX] at hstart
      rcases hstart with (rfl | rfl) | rfl | rfl
      all_goals simp [startTile, startSecondTile, bridgeStartTile,
        northCornerTile, tile2, ym, xp, xm, yp, zp, zm]
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hrun
    subst x
    simp [northRunTile, tile2, ym, yp]
  · cases p
    · change x ∈ evenTerminal μ .even s b at hterminal
      simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2, ym, xp, xm, yp, zp, zm]
    · change x ∈ oddTerminal μ .odd s b at hterminal
      simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hterminal
      rcases hterminal with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [tile2, ym, xp, xm, yp, zp, zm]

theorem nativeStore_bridge0_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.bridge tr₀ 0 false))) :
    x.2 = (storeBridge μ p s b).2 ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ := by
        simpa [storeBridge, tile2, ym, yp] using hf
      exact ⟨rfl,hkey.1,hkey.2⟩
    · simp [changedStoreTile, hbridge, ym, yp] at hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    have heq : changedStoreTile μ p s b q t ym = t ym := by
      simp [changedStoreTile, hbridge, ym, yp]
    change changedStoreTile μ p s b q t ym = _ at hf
    rw [heq] at hf
    exact False.elim (rawStore_no_bridge0_ym μ μ₀ p s b false tr₀ (q,t) hraw hf)

theorem storeBridge_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, (storeBridge μ p s b).2) ∈ nativeStorePiece μ p s b := by
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  cases p
  · let q := pos 0 y 2
    let t := tile2 ym (.north μ (.northPath tr (northRunCount b (delta s b).1)))
      xp (.north μ (.evenJog tr 0))
    refine ⟨q, List.mem_flatMap.mpr ⟨(q,t), ?_, ?_⟩⟩
    · apply List.mem_append.mpr
      right
      simp [rawStorePiece, evenTerminal, q, t, y, tr]
    · simp [q,y,t,storeBridge,storeX]

  · let q := pos (-1) y 2
    let t := tile2 ym (.north μ (.northPath tr (northRunCount b (delta s b).1)))
      zm (.north μ (.oddRepair tr 0))
    refine ⟨q, List.mem_flatMap.mpr ⟨(q,t), ?_, ?_⟩⟩
    · apply List.mem_append.mpr
      right
      simp [rawStorePiece, oddTerminal, q, t, y, tr]
    · simp [q,y,t,storeBridge,storeX]

def firstTerminalRaw (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Label :=
  let tr := transitionOf p s b
  let k := northRunCount b (delta s b).1
  match p with
  | .even => tile2 ym (.north μ (.northPath tr k)) xp (.north μ (.evenJog tr 0))
  | .odd => tile2 ym (.north μ (.northPath tr k)) zm (.north μ (.oddRepair tr 0))

def firstTerminalNative (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let y := sourceStoreY (delta s b).1
  (pos (storeX p) (y + 1) 2,
    changedStoreTile μ p s b (pos (storeX p) y 2)
      (firstTerminalRaw μ p s b))

private theorem firstTerminalRaw_mem (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (pos (storeX p) (sourceStoreY (delta s b).1) 2,
      firstTerminalRaw μ p s b) ∈ rawStorePiece μ p s b := by
  apply List.mem_append.mpr
  right
  cases p <;> simp [rawStorePiece, firstTerminalRaw,
    evenTerminal, oddTerminal, storeX]

private theorem rawStore_terminal_at_pos (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (t : PhysicalTile 3 Label)
    (ht : (pos (storeX p) (sourceStoreY (delta s b).1) 2,t) ∈
      rawStorePiece μ p s b) :
    t = firstTerminalRaw μ p s b := by
  simp only [rawStorePiece, List.mem_append] at ht
  rcases ht with (hstart | hrun) | hterminal
  · have hsmall : sourceStartY b ≤ 3 := by cases b <;> decide
    have hlarge : 16 ≤ sourceStoreY (delta s b).1 := by
      cases hw : (delta s b).1 <;> simp [sourceStoreY, hw]
    cases p <;> simp [storeX, pos] at hstart <;> omega
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hrun
    have hy : sourceStartY b + 1 + (i.val : Int) =
        sourceStoreY (delta s b).1 := by
      have h := congrArg (fun x : Position 3 × PhysicalTile 3 Label => x.1 1) heq
      simpa [pos] using h
    have hi := i.isLt
    cases hw : (delta s b).1 <;>
      simp [sourceStoreY, northRunCount, hw] at hy hi <;>
      cases b <;> simp [sourceStartY, northRunCount] at hy hi <;> omega
  · cases p <;>
      simpa [evenTerminal, oddTerminal, firstTerminalRaw,
        storeX, pos] using hterminal

theorem firstTerminalNative_mem (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    firstTerminalNative μ p s b ∈ nativeStorePiece μ p s b := by
  apply List.mem_flatMap.mpr
  refine ⟨(pos (storeX p) (sourceStoreY (delta s b).1) 2,
      firstTerminalRaw μ p s b), firstTerminalRaw_mem μ p s b, ?_⟩
  cases hw : (delta s b).1 <;>
    simp [firstTerminalNative, northShift, pos, sourceStoreY, hw]

theorem nativeStore_bridge0_true_any (μ μ₀ : Mode) (p : Parity)
    (s : DState) (b : Bool) (tr₀ : Transition)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStorePiece μ p s b)
    (hf : x.2 ym = some (.north μ₀ (.bridge tr₀ 0 true))) :
    x.2 = (firstTerminalNative μ p s b).2 ∧ μ = μ₀ ∧
      transitionOf p s b = tr₀ := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hterminal : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hterminal, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, ym, yp] at hf
    · have ht := rawStore_terminal_at_pos μ p s b t (by simpa [hterminal] using hraw)
      subst t
      have hpos : pos (storeX p) (sourceStoreY (delta s b).1) 2 ≠
          pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      have hkey : μ = μ₀ ∧ transitionOf p s b = tr₀ := by
        cases p <;>
          simpa [changedStoreTile, firstTerminalRaw, ym, hpos] using hf
      exact ⟨by simp [firstTerminalNative], hkey.1, hkey.2⟩
  · simp only [hterminal, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    have heq : changedStoreTile μ p s b q t ym = t ym := by
      simp [changedStoreTile, hterminal, ym, yp]
    change changedStoreTile μ p s b q t ym = _ at hf
    rw [heq] at hf
    exact False.elim (rawStore_no_bridge0_ym μ μ₀ p s b true tr₀ (q,t) hraw hf)

theorem delayFamily_bridge0_true_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre ym
      (some (.north μ (.bridge (transitionOf p s b) 0 true))) =
        {(firstTerminalNative μ p s b).2} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.bridge (transitionOf p s b) 0 true)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_bridge0_true_any μ' μ p' s' b'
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
      refine ⟨μ,p,s,b,(firstTerminalNative μ p s b).1,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (firstTerminalNative_mem μ p s b))))
    · have hpos : pos (storeX p) (sourceStoreY (delta s b).1) 2 ≠
          pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      simp [firstTerminalNative, changedStoreTile, firstTerminalRaw,
        ym, hpos]

theorem delayFamily_storeBridge0_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre ym
      (some (.north μ (.bridge (transitionOf p s b) 0 false))) =
        {(storeBridge μ p s b).2} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨μ',p',s',b',q,hq⟩ := store_receiver_source t ht ym
      (.north μ (.bridge (transitionOf p s b) 0 false)) rfl hf
    obtain ⟨he,hm,htr⟩ := nativeStore_bridge0_any μ' μ p' s' b'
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
      obtain ⟨q,hq⟩ := storeBridge_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · simp [storeBridge, tile2, ym]

#check nativeStore_bridge0_any
#print axioms nativeStore_bridge0_any
#check delayFamily_storeBridge0_fibre
#print axioms delayFamily_storeBridge0_fibre

theorem northRunCount_gt_one (b w : Bool) :
    1 < northRunCount b w := by
  cases b <;> cases w <;> decide

def lastNorthRunIndex (b w : Bool) : Fin (northRunCount b w) :=
  ⟨northRunCount b w - 1, by have h := northRunCount_gt_one b w; omega⟩

private theorem lastRun_y (b w : Bool) :
    sourceStartY b + 1 + (lastNorthRunIndex b w).val =
      sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

def patchedLastNorthRunTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) : PhysicalTile 3 Label :=
  changedStoreTile μ p s b
    (pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2)
    (northRunTile μ p s b (lastNorthRunIndex b (delta s b).1))

/-- The patched endpoint is an actual native store placement, rather than
only a tile with the right wire. -/
theorem patchedLastNorthRun_mem_nativeStore (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    ∃ q, (q, patchedLastNorthRunTile μ p s b) ∈
      nativeStorePiece μ p s b := by
  let w := (delta s b).1
  let y := sourceStoreY w
  let q := pos (storeX p) (y - 1) 2
  let i := lastNorthRunIndex b w
  refine ⟨northShift y q, List.mem_flatMap.mpr ?_⟩
  refine ⟨(q, northRunTile μ p s b i), ?_, ?_⟩
  · simp only [rawStorePiece, List.mem_append]
    left
    right
    apply List.mem_map.mpr
    refine ⟨i, by simp, ?_⟩
    simp [q, i, w, y, lastRun_y]
  · simp [q, y, w, i, patchedLastNorthRunTile, northShift, storeX,
      sourceStoreY, pos]

/-- The final north-run tile emits the bridge-0 wire at the inserted
store bridge. Its south input is blocked by the preceding run tile. -/
theorem lastNorthRun_storeBridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos (storeX p) (sourceStoreY (delta s b).1 - 2) 2 ∈ occupied)
    (hvacant : pos (storeX p) (sourceStoreY (delta s b).1) 2 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2,
          patchedLastNorthRunTile μ p s b), yp,
        storeBridge μ p s b⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2) yp =
      pos (storeX p) (sourceStoreY (delta s b).1) 2
    cases p <;> cases hw : (delta s b).1 <;> decide
  · have hface : patchedLastNorthRunTile μ p s b yp =
        some (.north μ (.bridge (transitionOf p s b) 0 false)) := by
      simp [patchedLastNorthRunTile, changedStoreTile, yp]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.bridge (transitionOf p s b) 0 false))) t]
    rw [hstock]
    simp only [Prod.snd]
    rw [← Family.mem_fibre, delayFamily_storeBridge0_fibre]
  · intro d hne
    by_cases hym : d = ym
    · left
      subst d
      have hgeom : nbr
          (pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2) ym =
          pos (storeX p) (sourceStoreY (delta s b).1 - 2) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      rw [hgeom]
      exact hprev
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, patchedLastNorthRunTile, changedStoreTile,
        northRunTile, tile2, hym, hyp]

/-- The inserted bridge drives the translated first terminal. Its south face
is blocked by the already placed patched final north-run tile. -/
theorem storeBridge_firstTerminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 ∈ occupied)
    (hvacant : (firstTerminalNative μ p s b).1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge μ p s b, yp, firstTerminalNative μ p s b⟩ := by
  refine ⟨?_, hvacant, ?_, ?_⟩
  · change nbr (pos (storeX p) (sourceStoreY (delta s b).1) 2) yp =
      pos (storeX p) (sourceStoreY (delta s b).1 + 1) 2
    cases p <;> cases hw : (delta s b).1 <;> decide
  · have hface : (storeBridge μ p s b).2 yp =
        some (.north μ (.bridge (transitionOf p s b) 0 true)) := by
      simp [storeBridge, tile2, yp, ym]
    have hop : yp.opposite = ym := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)
      (ym, some (.north μ (.bridge (transitionOf p s b) 0 true))) t]
    rw [hstock]
    rw [← Family.mem_fibre, delayFamily_bridge0_true_fibre]
  · intro d hne
    by_cases hym : d = ym
    · left
      subst d
      have hgeom : nbr (pos (storeX p) (sourceStoreY (delta s b).1) 2) ym =
          pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
        cases p <;> cases hw : (delta s b).1 <;> decide
      change nbr (pos (storeX p) (sourceStoreY (delta s b).1) 2) ym ∈ occupied
      rw [hgeom]
      exact hprev
    · right
      have hyp : d ≠ yp := by simpa only using hne
      simp [indexedIncoming, storeBridge, tile2, hym, hyp]

#check delayFamily_bridge0_true_fibre
#print axioms delayFamily_bridge0_true_fibre
#check storeBridge_firstTerminal_localStep
#print axioms storeBridge_firstTerminal_localStep

#check lastNorthRun_storeBridge_localStep
#print axioms lastNorthRun_storeBridge_localStep

end Tile.Section4.U4.DelayStructuralStoreBridge0
