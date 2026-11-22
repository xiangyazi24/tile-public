/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReturnFaces

@[expose] public section


/-!
# Face support of every odd Q6SER station source role

Every role of `stationPiece true s b` has at most two nonblank faces, except
the reader's EN (three faces, one per branch) and the terminal fork (three
faces: guide input, next LU launch, reset start). This is a structural
statement over the source constructors: reader roles, the shifted store with
its bridge patches, the native store and return patches, the double store, the
native return with its bridge patches, the LO singleton, marker, BACKWRITE,
the patched guide and the fork. It is the support half of the static
orientation fibre law; the receiver half is the route certificate.

Path geometry facts on fixed source polylines (return path, guide path) are
checked on those literal paths, as in `Tile.Construction.Prefix.ReturnFaces`; no stock,
catalogue or state enumeration is used.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationSupport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail
open Tile.Construction.Prefix.Guide

/-- At most two nonblank faces. -/
def TwoFace (t : PhysicalTile 3 Label) : Prop :=
  ∃ A B : Direction 3, ∀ e, t e ≠ none → e = A ∨ e = B

theorem twoFace_mono {t t' : PhysicalTile 3 Label} (h : ∀ e, t' e ≠ none → t e ≠ none)
    (ht : TwoFace t) : TwoFace t' := by
  obtain ⟨A, B, hAB⟩ := ht
  exact ⟨A, B, fun e he => hAB e (h e he)⟩

/-- Replacing one present face `R` by a face `P` keeps at most two faces. -/
theorem twoFace_replace {t t' : PhysicalTile 3 Label} {R P : Direction 3}
    (ht : TwoFace t) (hR : t R ≠ none)
    (h : ∀ e, t' e ≠ none → e = P ∨ (e ≠ R ∧ t e ≠ none)) : TwoFace t' := by
  obtain ⟨A, B, hAB⟩ := ht
  rcases hAB R hR with hRA | hRB
  · refine ⟨P, B, fun e he => ?_⟩
    rcases h e he with hp | ⟨hne, hte⟩
    · exact Or.inl hp
    · rcases hAB e hte with h1 | h1
      · exact absurd (h1.trans hRA.symm) hne
      · exact Or.inr h1
  · refine ⟨A, P, fun e he => ?_⟩
    rcases h e he with hp | ⟨hne, hte⟩
    · exact Or.inr hp
    · rcases hAB e hte with h1 | h1
      · exact Or.inl h1
      · exact absurd (h1.trans hRB.symm) hne

theorem twoFace_ite (A B : Direction 3) (g₁ g₂ : Label) (t : PhysicalTile 3 Label)
    (ht : ∀ e, t e = if e = A then some g₁ else if e = B then some g₂ else none) :
    TwoFace t := by
  refine ⟨A, B, fun e he => ?_⟩
  rw [ht e] at he
  split_ifs at he with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl he

theorem twoFace_tile2 (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label) :
    TwoFace (tile2 d₁ g₁ d₂ g₂) :=
  twoFace_ite d₁ d₂ g₁ g₂ _ (fun _ => rfl)

theorem wrapNative_ne_none (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    wrapNative s t e ≠ none ↔ t e ≠ none := by
  by_cases h : hasTail s = true
  · simp [wrapNative, h]
  · simp [wrapNative, h]

theorem twoFace_wrap (s : State) {t : PhysicalTile 3 Label} (ht : TwoFace t) :
    TwoFace (wrapNative s t) :=
  twoFace_mono (fun e he => (wrapNative_ne_none s t e).mp he) ht

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pos] using congrFun h 0
  · simpa [pos] using congrFun h 1
  · simpa [pos] using congrFun h 2

theorem storeY_bounds (w : Bool) : 16 ≤ sourceStoreY w ∧ sourceStoreY w ≤ 18 := by
  cases w <;> simp [sourceStoreY]

theorem startY_bounds (b : Bool) : -1 ≤ sourceStartY b ∧ sourceStartY b ≤ 3 := by
  cases b <;> simp [sourceStartY]

/-! ## Reader -/

def readerA (b : Bool) : Role → Direction 3
  | .lu => zm | .ln => xm | .pb => xm | .bl => zp | .en => xm
  | .branch => if b then ym else yp
  | .branchBack => xp
  | .branchLow => if b then ym else yp

def readerB (b : Bool) : Role → Direction 3
  | .lu => xp | .ln => xp | .pb => zm | .bl => xp | .en => ym
  | .branch => xm
  | .branchBack => if b then yp else ym
  | .branchLow => xm

theorem reader_raw (s : State) (b : Bool) (r : Role) (e : Direction 3)
    (h : readerTile true s b r e ≠ none) : rawTile true s b r e ≠ none := by
  intro hr
  apply h
  unfold readerTile
  simp [hr]

theorem reader_twoFace (s : State) (b : Bool) (r : Role) (hr : r ≠ .en) :
    TwoFace (readerTile true s b r) := by
  refine ⟨readerA b r, readerB b r, fun e he => ?_⟩
  have hraw := reader_raw s b r e he
  by_contra hc
  push Not at hc
  apply hraw
  cases r <;> simp_all [rawTile, readerA, readerB]

/-! ## Store -/

/-- The four store-role facts used by the patches. -/
structure StoreFacts (s : State) (b : Bool) (m : Position 3 × PhysicalTile 3 Label) : Prop where
  two : TwoFace m.2
  below : m.1 = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 → m.2 yp ≠ none
  at_ : m.1 = pos (storeX true) (sourceStoreY (step s b).1) 2 → m.2 ym ≠ none
  site : m.1 = pos 2 (sourceStoreY (step s b).1) 0 → m.2 xp ≠ none

theorem storeFacts_tile2 (s : State) (b : Bool) (x y z : ℤ) (d₁ : Direction 3) (g₁ : Label)
    (d₂ : Direction 3) (g₂ : Label)
    (h1 : pos x y z = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 → yp = d₁ ∨ yp = d₂)
    (h2 : pos x y z = pos (storeX true) (sourceStoreY (step s b).1) 2 → ym = d₁ ∨ ym = d₂)
    (h3 : pos x y z = pos 2 (sourceStoreY (step s b).1) 0 → xp = d₁ ∨ xp = d₂) :
    StoreFacts s b (pos x y z, tile2 d₁ g₁ d₂ g₂) := by
  have hface : ∀ e, (e = d₁ ∨ e = d₂) → tile2 d₁ g₁ d₂ g₂ e ≠ none := by
    rintro e (rfl | rfl)
    · simp [tile2]
    · unfold tile2; split_ifs <;> simp_all
  exact ⟨twoFace_tile2 _ _ _ _, fun hq => hface _ (h1 hq), fun hq => hface _ (h2 hq),
    fun hq => hface _ (h3 hq)⟩

theorem rawStore_facts (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece true s b, StoreFacts s b m := by
  have hy := storeY_bounds (step s b).1
  have hs := startY_bounds b
  have hx : storeX true = -1 := rfl
  simp only [rawStorePiece, if_true, oddTerminal, startTile, startSecondTile,
    bridgeStartTile, northCornerTile, northRunTile, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, List.forall_mem_singleton,
    List.not_mem_nil, forall_const, IsEmpty.forall_iff, implies_true, and_true]
  constructorm* _ ∧ _
  all_goals (try intro i)
  all_goals (try intro _)
  all_goals
    apply storeFacts_tile2 <;> intro hq <;> have hp := pos_inj hq <;>
    (try rw [hx] at hp) <;>
    first
    | (exfalso; omega)
    | (left; decide)
    | (right; decide)
/-- The translated position of a store or return role equal to a cell at
height `y + 1`, z = 0, came from height `y`. -/
theorem northShift_eq (y : ℤ) (q : Position 3) (a z : ℤ)
    (h : northShift y q = pos a (y + 1) z) : q = pos a y z := by
  unfold northShift at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [pos] at h0 h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
  funext i
  fin_cases i
  · simpa [pos] using h0
  · simp only [pos]
    split_ifs at h1 with hle
    · simp; omega
    · simp; omega
  · simpa [pos] using h2

theorem shiftedStore_facts (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedStorePiece true s b) :
    TwoFace t ∧ (q = storeSite s b → t xp ≠ none) := by
  unfold shiftedStorePiece at h
  obtain ⟨⟨q0, t0⟩, hr, hm⟩ := List.mem_flatMap.mp h
  have hf := rawStore_facts s b (q0, t0) hr
  have hy := storeY_bounds (step s b).1
  have htrans : TwoFace (shiftedStoreTile true s b q0 t0) ∧
      (northShift (sourceStoreY (step s b).1) q0 = storeSite s b →
        shiftedStoreTile true s b q0 t0 xp ≠ none) := by
    refine ⟨twoFace_mono (fun e he => ?_) hf.1, fun hq => ?_⟩
    · unfold shiftedStoreTile at he
      try dsimp only at he
      split_ifs at he with h1 h2
      · rw [h1.2]; exact hf.below h1.1
      · rw [h2.2]; exact hf.at_ h2.1
      · exact he
    · have hq0 := northShift_eq _ q0 2 0 hq
      have hxp := hf.site hq0
      have hne1 : ¬(q0 = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 ∧ xp = yp) :=
        fun h => absurd h.2 (by decide)
      have hne2 : ¬(q0 = pos (storeX true) (sourceStoreY (step s b).1) 2 ∧ xp = ym) :=
        fun h => absurd h.2 (by decide)
      simpa [shiftedStoreTile, hne1, hne2] using hxp
  try dsimp only at hm
  split_ifs at hm with hq0
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · simp only [storeBridge, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨twoFace_tile2 _ _ _ _, fun hq => ?_⟩
      exfalso
      have := pos_inj hq
      omega
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact htrans
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact htrans

theorem nativeStore_twoFace (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedStorePiece true s b) :
    TwoFace (nativeStoreTile true s b q t) := by
  have hf := shiftedStore_facts s b q t h
  by_cases hc : hasTail s = true ∧ q = storeSite s b
  · refine twoFace_replace (P := zm) (twoFace_wrap s hf.1)
      ((wrapNative_ne_none s t xp).mpr (hf.2 hc.2)) (fun e he => ?_)
    by_cases hx : e = xp
    · exfalso; apply he; simp [nativeStoreTile, hc.1, hc.2, hx]
    · by_cases hz : e = zm
      · exact Or.inl hz
      · right
        refine ⟨hx, ?_⟩
        simpa [nativeStoreTile, hc.1, hc.2, hx, hz] using he
  · refine twoFace_mono (fun e he => ?_) (twoFace_wrap s hf.1)
    have hc' : ¬(hasTail s = true ∧ q = storeSite s b) := hc
    unfold nativeStoreTile at he
    by_cases ht : hasTail s = true
    · have hq : q ≠ storeSite s b := fun hq => hc' ⟨ht, hq⟩
      simpa [ht, hq] using he
    · simpa [ht] using he

/-! ## Double store, marker, BACKWRITE -/

theorem double_twoFace (s : State) (b : Bool) (i : Fin 30) :
    TwoFace (doubleTile true s b i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

theorem marker_twoFace (next : State) (i : Fin 90) : TwoFace (markerTile true next i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

theorem backwrite_twoFace (i : Fin 534) : TwoFace (Tile.Construction.Prefix.Backwrite.backwriteTile
    i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

/-! ## Native return -/

theorem return_twoFace (s : State) (b : Bool) (i : Fin (returnPoints true (step s b).1).length) :
    TwoFace (returnTile true s b i) :=
  twoFace_ite _ _ _ _ _ (fun _ => rfl)

private theorem crossing_in' (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesIn true w i = true →
      toward (returnPoint true w i) (predecessor true w i) = yp := by
  cases w <;> decide

private theorem return_site_input (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    Tile.Construction.Prefix.ReturnPath.pathPos w i = pos 3 (sourceStoreY w + 1) 0 →
      toward (returnPoint true w i) (predecessor true w i) = xm := by
  cases w <;> decide

theorem return_face_succ (s : State) (b : Bool) (i : Fin (returnPoints true (step s b).1).length) :
    returnTile true s b i
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) ≠ none := by
  unfold returnTile
  try dsimp only
  split_ifs <;> simp_all

theorem return_face_pred (s : State) (b : Bool) (i : Fin (returnPoints true (step s b).1).length) :
    returnTile true s b i
      (toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)) ≠ none := by
  unfold returnTile
  try dsimp only
  split_ifs <;> simp_all

theorem shiftedReturn_mono (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) (e : Direction 3)
    (he : shiftedReturnTile true s b i e ≠ none) : returnTile true s b i e ≠ none := by
  unfold shiftedReturnTile at he
  try dsimp only at he
  split_ifs at he with h1 h2
  · rw [h1.2, ← Tile.Construction.Prefix.ReturnFaces.crossing_out _ i h1.1]
    exact return_face_succ s b i
  · rw [h2.2, ← crossing_in' _ i h2.1]
    exact return_face_pred s b i
  · exact he

theorem shiftedReturn_facts (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedReturnPiece true s b) :
    TwoFace t ∧ (q = returnSite s b → t xm ≠ none) := by
  unfold shiftedReturnPiece at h
  obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h
  have htrans : TwoFace (shiftedReturnTile true s b i) ∧
      (Tile.Construction.Prefix.ReturnPath.pathPos (step s b).1 i = returnSite s b →
        shiftedReturnTile true s b i xm ≠ none) := by
    refine ⟨twoFace_mono (shiftedReturn_mono s b i) (return_twoFace s b i), fun hq => ?_⟩
    have hin := return_site_input (step s b).1 i hq
    have hne1 : ¬(crossesDown true (step s b).1 i = true ∧ xm = ym) :=
      fun h => absurd h.2 (by decide)
    have hne2 : ¬(crossesIn true (step s b).1 i = true ∧ xm = yp) :=
      fun h => absurd h.2 (by decide)
    have hr := return_face_pred s b i
    rw [hin] at hr
    simpa [shiftedReturnTile, hne1, hne2] using hr
  have hy := storeY_bounds (step s b).1
  try dsimp only at hm
  split_ifs at hm with hc
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact htrans
    · simp only [returnBridge, if_true, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨twoFace_tile2 _ _ _ _, fun hq => ?_⟩
      exfalso
      have := pos_inj hq
      omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact htrans

theorem nativeReturn_twoFace (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedReturnPiece true s b) :
    TwoFace (nativeReturnTile true s b q t) := by
  have hf := shiftedReturn_facts s b q t h
  by_cases hc : hasTail s = true ∧ q = returnSite s b
  · refine twoFace_replace (P := zm) (twoFace_wrap s hf.1)
      ((wrapNative_ne_none s t xm).mpr (hf.2 hc.2)) (fun e he => ?_)
    by_cases hx : e = xm
    · exfalso; apply he; simp [nativeReturnTile, hc.1, hc.2, hx]
    · by_cases hz : e = zm
      · exact Or.inl hz
      · right
        refine ⟨hx, ?_⟩
        simpa [nativeReturnTile, hc.1, hc.2, hx, hz] using he
  · refine twoFace_mono (fun e he => ?_) (twoFace_wrap s hf.1)
    have hc' : ¬(hasTail s = true ∧ q = returnSite s b) := hc
    unfold nativeReturnTile at he
    by_cases ht : hasTail s = true
    · have hq : q ≠ returnSite s b := fun hq => hc' ⟨ht, hq⟩
      simpa [ht, hq] using he
    · simpa [ht] using he

/-! ## LO singleton -/

theorem lo_twoFace (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail true s b) :
    TwoFace (nativeLoTile true s b q t) := by
  simp only [shiftedLoTail, if_true, oddLoTail, List.map_cons, List.map_nil,
    List.mem_singleton, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hy := storeY_bounds (step s b).1
  have hq : northShift (sourceStoreY (step s b).1) (pos 7 1 0) = pos 7 1 0 := by
    unfold northShift
    have : ¬ sourceStoreY (step s b).1 ≤ (pos 7 1 0 : Position 3) 1 := by
      simp [pos]; omega
    simp only [this, if_false, add_zero]
    funext i; fin_cases i <;> rfl
  rw [hq]
  refine ⟨xm, if (hasTail s || isTrigger s b) then zm else xp, fun e he => ?_⟩
  by_contra hc
  push Not at hc
  apply he
  rcases e with ⟨a, sg⟩
  cases ht : hasTail s <;> cases hr : isTrigger s b <;>
    fin_cases a <;> cases sg <;>
    simp_all [nativeLoTile, wrapNative, tile2, xm, xp, ym, yp, zm, zp]

/-! ## Patched guide -/

private theorem guide_entry_input : ∀ i : Fin 63,
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 = pos 8 1 0 →
      toward (thisPoint i) (prevPoint i) = xm := by
  decide

theorem guide_face_prev (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i (toward (thisPoint i) (prevPoint i)) ≠ none := by
  simp [guideTile]

theorem guide_twoFace (s : State) (b : Bool) (i : Fin 63) :
    TwoFace (firstGuideTile true s b
      (pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2)
      (guideTile true (step s b).2 i)) := by
  have hg : TwoFace (guideTile true (step s b).2 i) :=
    twoFace_ite _ _ _ _ _ (fun _ => rfl)
  by_cases hc : pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 = pos 8 1 0 ∧
      (hasTail s || isTrigger s b) = true
  · have hin := guide_entry_input i hc.1
    have hR : guideTile true (step s b).2 i xm ≠ none := by
      rw [← hin]; exact guide_face_prev _ _ i
    refine twoFace_replace (P := zm) hg hR (fun e he => ?_)
    by_cases hx : e = xm
    · exfalso; apply he; simp [firstGuideTile, hc.1, hc.2, hx]
    · by_cases hz : e = zm
      · exact Or.inl hz
      · right
        refine ⟨hx, ?_⟩
        simpa [firstGuideTile, hc.1, hx, hz] using he
  · refine twoFace_mono (fun e he => ?_) hg
    unfold firstGuideTile at he
    try dsimp only at he
    by_cases hq : pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 = pos 8 1 0
    · have hb : (hasTail s || isTrigger s b) = false := by
        cases h : (hasTail s || isTrigger s b)
        · rfl
        · exact absurd ⟨hq, h⟩ hc
      have ht : hasTail s = false := by
        cases h : hasTail s <;> simp_all
      have hr : isTrigger s b = false := by
        cases h : isTrigger s b <;> simp_all
      by_cases hz : e = zm
      · simpa [hq, hz, ht, hr] using he
      · simpa [hq, hz, ht, hr] using he
    · simpa [hq] using he

/-! ## The whole station -/

theorem nativePiece_support (s : State) (b : Bool) (q : Position 3) (u : PhysicalTile 3 Label)
    (h : (q, u) ∈ nativePiece true s b) :
    (q = readerPos b .en ∧ u = readerTile true s b .en) ∨ TwoFace u := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, _, hr⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    by_cases hen : r = .en
    · subst hen; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (reader_twoFace s b r hen)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (nativeStore_twoFace s b q0 t0 hm)
  · right
    split_ifs at h
    · obtain ⟨i, _, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact double_twoFace s b i
    · simp at h
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (nativeReturn_twoFace s b q0 t0 hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (lo_twoFace s b q0 t0 hm)

/-- **Station support.** Every odd station source role is the EN role at its
reader cell, the fork at its fixed cell, or has at most two nonblank faces. -/
theorem station_support (s : State) (b : Bool) (q : Position 3) (u : PhysicalTile 3 Label)
    (h : (q, u) ∈ stationPiece true s b) :
    (q = readerPos b .en ∧ u = readerTile true s b .en) ∨
    (q = pos 31 1 0 ∧ u = forkTile true s b) ∨ TwoFace u := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · rcases nativePiece_support s b q u h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  · right; right
    split_ifs at h
    · obtain ⟨i, _, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact marker_twoFace _ i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i, _, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact backwrite_twoFace i
    · simp at h
  · right; right
    obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    obtain ⟨i, _, he0⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he he0
    obtain ⟨rfl, rfl⟩ := he0
    obtain ⟨rfl, rfl⟩ := he
    exact guide_twoFace s b i
  · right; left
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h

end Tile.Construction.Prefix.StationSupport

#check Tile.Construction.Prefix.StationSupport.station_support
#print axioms Tile.Construction.Prefix.StationSupport.station_support
