/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.TailRouteProbeDecoder

@[expose] public section


/-!
# Typed PROBE station roles: one designated input, every other face an output

For every tile `x` of the typed PROBE station stock
(`Tile.Construction.Prefix.ProbeFamily.stationFamily`, all parities, all 47 countdown states, both
read bits) this module names the designated input face `inF x` (the unique face on which the PROBE
station decoder `Tile.Construction.Probe.TailRouteProbeDecoder.D` reads `x` off its label) and
proves:

* `in_face`: `x` carries a label on `inF x`, and the decoder returns `x` there;
* `face_cases`: every other labelled face `f` of `x` is an **output**: its label `l` is
  received on the opposite face (`rface l = f.opposite`), or `l` is a reset-start port and
  `f = yp` (the decision fork's reset handoff);
* `decoded_eq`: the decoder returns `x` on no face other than `inF x`;
* `typed_contact`: if two station tiles carry one label on facing faces `e` and `e.opposite`,
  then `e` is the input of the first or `e.opposite` is the input of the second.

This strengthens `Tile.Construction.Probe.TailRouteProbeDecoder.D_ok` (which only says that a face
is decoded to the tile or not at all) by the output direction of every non-input face, following the
same normal forms (`run_eq`, `ret_eq`, `term_first_eq`, the LO tail, the guide, the fork).
Everything is symbolic in the parity, the state, the bit and the indices; the only closed checks are
the source polyline facts of `Tile.Construction.Prefix.ProbeTailRouteProbeGeom`.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.StationFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom
open Tile.Construction.Probe.TailRouteProbeDecoder
open Tile.Construction.Probe.TailRouteReset (ne_opposite)
open Tile.Construction.Prefix.ProbeState (State step)
open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition
  transition rawTile readerPiece readerPos)
open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile
  bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX
  evenTerminal oddTerminal rawStorePiece)
open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail
  oddLoTail)
open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge
  shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile
  shiftedReturnPiece shiftedLoTail)
open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)
open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile
  stationPiece nativePiece)

/-! ## 1. Output faces -/

/-- A reset-start port (received outside the station, by the reset family or nothing). -/
def IsRS : Label → Prop
  | .resetStart _ _ => True
  | _ => False

/-- **An output face**: a label received on the opposite face, or a reset-start port on `yp`. -/
def Out (f : Direction 3) (l : Label) : Prop :=
  (¬ IsRS l ∧ rface l = f.opposite) ∨ (IsRS l ∧ f = yp)

/-- One designated input face, decoded to the tile; every other labelled face an output. -/
def Spec2 (x : T3) : Prop :=
  ∃ fin : Direction 3, (∃ l, x fin = some l ∧ D fin l = some x) ∧
    ∀ f l, x f = some l → f ≠ fin → Out f l

theorem D_some {f : Direction 3} {l : Label} {x : T3} (h : D f l = some x) :
    rface l = f ∧ rcv l = some x := by
  unfold D at h
  split_ifs at h with hf
  · exact ⟨hf.symm, h⟩

theorem rs_not_decoded {f : Direction 3} {l : Label} {x : T3} (hr : IsRS l)
    (h : D f l = some x) : False := by
  cases l with
  | resetStart p k => simp [D, rcv] at h
  | north _ => exact hr
  | guide _ _ _ => exact hr

theorem spec2_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (hne : d₁ ≠ d₂)
    (hin : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁)
    (hout : Out d₂ g₂) : Spec2 (tile2 d₁ g₁ d₂ g₂) := by
  refine ⟨d₁, ⟨g₁, by simp [tile2], by simp [D, hf, hin]⟩, ?_⟩
  intro f l h h1
  simp only [tile2, h1, ↓reduceIte] at h
  by_cases h2 : f = d₂
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    exact hout
  · simp [h2] at h

theorem spec2_tile3 {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : Label} (h12 : d₁ ≠ d₂)
    (h13 : d₁ ≠ d₃)
    (hin : rcv g₁ = some (tile3 d₁ g₁ d₂ g₂ d₃ g₃)) (hf : rface g₁ = d₁)
    (hout2 : Out d₂ g₂) (hout3 : Out d₃ g₃) : Spec2 (tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  refine ⟨d₁, ⟨g₁, by simp [tile3], by simp [D, hf, hin]⟩, ?_⟩
  intro f l h h1
  simp only [tile3, h1, ↓reduceIte] at h
  by_cases h2 : f = d₂
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    exact hout2
  · by_cases h3 : f = d₃
    · subst h3
      simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hout3
    · simp [h2, h3] at h

/-! ## 2. Reader -/

section Reader
variable (p : Parity) (s : State) (b : Bool)

theorem spec2_lu : Spec2 (rawTile p s b .lu) := by
  show Spec2 (tile2 zm _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_ln : Spec2 (rawTile p s b .ln) := by
  show Spec2 (tile2 xm _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_pb : Spec2 (rawTile p s b .pb) := by
  show Spec2 (tile2 xm _ zm _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_bl : Spec2 (rawTile p s b .bl) := by
  show Spec2 (tile2 zp _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_en : Spec2 (rawTile p s b .en) := by
  show Spec2 (tile3 xm _ ym _ yp _)
  exact spec2_tile3 (by decide) (by decide) rfl rfl (Or.inl ⟨id, rfl⟩) (Or.inl ⟨id, rfl⟩)

theorem spec2_branch : Spec2 (rawTile p s b .branch) := by
  show Spec2 (tile2 (if b then ym else yp) _ xm _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_branchBack : Spec2 (rawTile p s b .branchBack) := by
  show Spec2 (tile2 xp _ (if b then yp else ym) _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, by cases b <;> rfl⟩)

theorem spec2_branchLow : Spec2 (rawTile p s b .branchLow) := by
  show Spec2 (tile2 (if b then ym else yp) _ xm _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_reader (q : Position 3) (x : T3) (h : (q, x) ∈ readerPiece p s b) : Spec2 x := by
  simp only [readerPiece, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩
  · exact spec2_lu p s b
  · exact spec2_ln p s b
  · exact spec2_pb p s b
  · exact spec2_bl p s b
  · exact spec2_en p s b
  · exact spec2_branch p s b
  · exact spec2_branchBack p s b
  · exact spec2_branchLow p s b

end Reader

/-! ## 3. Store -/

section Store
variable (p : Parity) (s : State) (b : Bool)

theorem spec2_start : Spec2 (startTile p s b) := by
  cases p
  · show Spec2 (tile2 xp _ zp _)
    exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
  · show Spec2 (tile2 xp _ xm _)
    exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_startSecond : Spec2 (startSecondTile p s b) := by
  show Spec2 (tile2 xp _ zp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_bridgeStart : Spec2 (bridgeStartTile p s b) := by
  show Spec2 (tile2 zm _ zp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_corner : Spec2 (northCornerTile p s b) := by
  show Spec2 (tile2 zm _ yp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_run (i : ℕ) (hi : i < kOf (transition p s b)) :
    Spec2 (runNF (transition p s b) i) := by
  unfold runNF
  refine spec2_tile2 (by decide) ?_ rfl ?_
  · simp only [rcv, hi, ↓reduceIte]
    rfl
  · split_ifs
    · exact Or.inl ⟨id, rfl⟩
    · exact Or.inl ⟨id, rfl⟩

theorem spec2_bridge0 : Spec2 (bridge0NF (transition p s b)) :=
  spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_term : Spec2 (termNF (transition p s b)) := by
  unfold termNF
  cases p
  · exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
  · exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

end Store

/-! ## 4. Return -/

section Return
variable (p : Parity) (s : State) (b : Bool)

theorem spec2_ret (i : ℕ) (hi : i < rlen p (step s b).1)
    (hcin : i ≠ cDown p (step s b).1 + 1) : Spec2 (retNF (transition p s b) i) := by
  have hio := ret_in_ne_out p (step s b).1 i hi
  rw [retNF_tr]
  simp only [hcin, ↓reduceIte]
  refine spec2_tile2 hio ?_ rfl ?_
  · rw [rcv_ret _ _ hi, retNF_tr]
    simp only [hcin, ↓reduceIte]
  · split_ifs with h1 h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_bridge1, h1, rout_cDown]
      rfl
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_ret]
      exact ret_in_succ p _ i h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_lo0]
      have : i = rlen p (step s b).1 - 1 := by omega
      rw [this, rout_last]
      rfl

theorem spec2_ret_in (hcin : cDown p (step s b).1 + 1 < rlen p (step s b).1) :
    Spec2 (retNF (transition p s b) (cDown p (step s b).1 + 1)) := by
  have hio := ret_in_ne_out p (step s b).1 _ hcin
  have hc : ¬ (cDown p (step s b).1 + 1 = cDown p (step s b).1) := by omega
  rw [retNF_tr]
  simp only [hc, ↓reduceIte]
  refine spec2_tile2 hio ?_ ?_ ?_
  · show some (retNF (transition p s b) (cDown p (step s b).1 + 1)) = _
    rw [retNF_tr]
    simp only [hc, ↓reduceIte]
  · rw [rface_bridge1, rin_cIn]
  · split_ifs with h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_ret]
      exact ret_in_succ p _ _ h2
    · exfalso
      have := cDown_lt p (step s b).1
      omega

theorem spec2_bridge1 : Spec2 (bridge1NF (transition p s b)) :=
  spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

end Return

/-! ## 5. LO tail, guide, fork -/

theorem spec2_lo (p : Parity) (q : State) (k : ℕ) (hk : k < 3) : Spec2 (loNF p q k) := by
  unfold loNF
  refine spec2_tile2 (by decide) ?_ ?_ ?_
  · simp [rcv, hk, loNF]
  · simp only [rface]
    have : k ≠ 3 := by omega
    simp [this]
  · split_ifs with h
    · exact Or.inl ⟨id, rfl⟩
    · refine Or.inl ⟨id, ?_⟩
      simp only [rface]
      have h3 : ¬ (k + 1 = 3) := fun h3 => h (Or.inl (by omega))
      rw [if_neg h3]
      rfl

theorem spec2_guide (p : Parity) (n : State) (i : Fin 63) : Spec2 (guideTile p n i) := by
  rw [guide_eq]
  refine spec2_tile2 (guide_in_ne_out i) ?_ ?_ ?_
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      rfl
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      have hinc : incoming i = .edge ⟨i.val - 1, by omega⟩ := by simp [incoming, h0]
      rw [hinc]
      show some (guideTile p n ⟨i.val - 1 + 1, _⟩) = _
      rw [hi, guide_eq, hinc]
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      exact gin_zero.symm
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      simp only [incoming, h0, ↓reduceIte]
      show gin ⟨i.val - 1 + 1, _⟩ = gin i
      rw [hi]
  · refine Or.inl ⟨?_, ?_⟩
    · unfold outgoing
      split_ifs <;> exact id
    · by_cases hl : i.val + 1 < 63
      · simp only [outgoing, hl, ↓reduceDIte, rface]
        exact guide_in_succ i hl
      · have : i = 62 := Fin.ext (by have := i.isLt; omega)
        subst this
        show xm = (gout 62).opposite
        rw [gout_last]
        rfl

theorem spec2_fork (p : Parity) (n : State) : Spec2 (forkT p n) :=
  spec2_tile3 (by decide) (by decide) rfl rfl (Or.inl ⟨id, rfl⟩) (Or.inr ⟨trivial, rfl⟩)

/-! ## 6. The whole station stock -/

section Station
variable (p : Parity) (s : State) (b : Bool)

theorem spec2_raw_store (q0 : Position 3) (t : T3) (hm : (q0, t) ∈ rawStorePiece p s b) :
    Spec2 (shiftedStoreTile p s b q0 t) := by
  have hlt := start_lt b (step s b).1
  cases p
  · simp only [rawStorePiece, evenTerminal, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_start false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_bridgeStart false s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec2_corner false s b
    · rw [run_eq]
      exact spec2_run false s b i i.isLt
    · rw [term_first_eq false s b _ _ 0 rfl]
      exact spec2_term false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl
        (Or.inl ⟨id, by rw [rface_ret, rin_zero]; rfl⟩)
  · simp only [rawStorePiece, oddTerminal, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_start true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_startSecond true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_bridgeStart true s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec2_corner true s b
    · rw [run_eq]
      exact spec2_run true s b i i.isLt
    · rw [term_first_eq true s b _ _ (-1) rfl]
      exact spec2_term true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl
        (Or.inl ⟨id, by rw [rface_ret, rin_zero]; rfl⟩)

theorem spec2_store (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedStorePiece p s b) :
    Spec2 x := by
  simp only [shiftedStorePiece, List.mem_flatMap] at h
  obtain ⟨⟨q0, t⟩, hm, hx⟩ := h
  have hx' : x = (storeBridge p s b).2 ∨ x = shiftedStoreTile p s b q0 t := by
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl (congrArg Prod.snd hx)
      · exact Or.inr (congrArg Prod.snd hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (congrArg Prod.snd hx)
  rcases hx' with rfl | rfl
  · exact spec2_bridge0 p s b
  · exact spec2_raw_store p s b q0 t hm

theorem spec2_return (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedReturnPiece p s b) :
    Spec2 x := by
  simp only [shiftedReturnPiece, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨i, hx⟩ := h
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  by_cases hc : crossesDown p (step s b).1 i = true
  · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hci : i.val = cDown p (step s b).1 := by
      rw [crossesDown_iff] at hc; simpa using hc
    rcases hx with hx | hx
    · rw [Prod.mk.injEq] at hx
      rw [hx.2, ret_eq]
      exact spec2_ret p s b i.val hlt (by omega)
    · rw [Prod.mk.injEq] at hx
      rw [hx.2]
      exact spec2_bridge1 p s b
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Prod.mk.injEq] at hx
    rw [hx.2, ret_eq]
    by_cases hci : i.val = cDown p (step s b).1 + 1
    · rw [hci]
      exact spec2_ret_in p s b (by omega)
    · exact spec2_ret p s b i.val hlt hci

theorem spec2_lotail (q : Position 3) (x : T3)
    (h : (q, x) ∈ (shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) :
    Spec2 x := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 5 1 0)
          (tile2 xm (.north (.lo false (step s b).2 0)) xp (.north (.lo false (step s b).2 1))) =
          loNF false (step s b).2 0 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec2_lo false _ 0 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 6 1 0)
          (tile2 xm (.north (.lo false (step s b).2 1)) xp (.north (.lo false (step s b).2 2))) =
          loNF false (step s b).2 1 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec2_lo false _ 1 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 7 1 0)
          (tile2 xm (.north (.lo false (step s b).2 2)) zp (.north (.lo false (step s b).2 3))) =
          loNF false (step s b).2 2 := by
        funext e
        by_cases h1 : e = xm
        · subst h1; simp [nativeLoTile, loNF, tile2]; decide
        · by_cases h2 : e = xp
          · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
              show (xp : Direction 3) ≠ xm by decide]
          · by_cases h3 : e = zp
            · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
                show (zp : Direction 3) ≠ xm by decide]
            · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
      rw [this]
      exact spec2_lo false _ 2 (by decide)
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨-, rfl⟩ := h
    rw [northShift_low _ _ _ _ (by omega)]
    have : nativeLoTile true s b (pos 7 1 0)
        (tile2 xm (.north (.lo true (step s b).2 0)) zp (.north (.lo true (step s b).2 3))) =
        loNF true (step s b).2 0 := by
      funext e
      by_cases h1 : e = xm
      · subst h1; simp [nativeLoTile, loNF, tile2]; decide
      · by_cases h2 : e = xp
        · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
            show (xp : Direction 3) ≠ xm by decide]
        · by_cases h3 : e = zp
          · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ xm by decide]
          · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
    rw [this]
    exact spec2_lo true _ 0 (by decide)

/-- **Every tile of a typed PROBE station has one decoded input and outputs elsewhere.** -/
theorem spec2_station (q : Position 3) (x : T3) (h : (q, x) ∈ stationPiece p s b) : Spec2 x := by
  simp only [stationPiece, nativePiece, List.mem_append, List.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact spec2_reader p s b q x h
  · exact spec2_store p s b q x h
  · exact spec2_return p s b q x h
  · exact spec2_lotail p s b q x h
  · simp only [guidePiece, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨i, -, rfl⟩ := h
    exact spec2_guide p _ i
  · rw [Prod.mk.injEq] at h
    rw [h.2]
    exact spec2_fork p (step s b).2

end Station

/-- The typed PROBE station stock. -/
abbrev TS : Finset T3 := Tile.Construction.Prefix.ProbeFamily.stationFamily.stock

theorem spec2 (x : T3) (hx : x ∈ TS) : Spec2 x := by
  obtain ⟨p, s, b, q, hm⟩ := (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff x).mp
      hx
  exact spec2_station p s b q x hm

/-! ## 7. The designated input and the face classification -/

open Classical in
/-- **The designated input face** of a typed station tile: the face decoded to the tile. -/
noncomputable def inF (x : T3) : Direction 3 :=
  if h : ∃ f, ∃ l, x f = some l ∧ D f l = some x then Classical.choose h else zm

/-- Inside `Spec2`, the decoder returns the tile only on the designated face. -/
theorem spec2_decoded {x : T3} {fin : Direction 3}
    (hout : ∀ f l, x f = some l → f ≠ fin → Out f l)
    {f : Direction 3} {l : Label} (hf : x f = some l) (hd : D f l = some x) : f = fin := by
  by_contra hne
  rcases hout f l hf hne with ⟨_, hr⟩ | ⟨hrs, _⟩
  · exact ne_opposite f ((D_some hd).1.symm.trans hr)
  · exact rs_not_decoded hrs hd

theorem inF_eq {x : T3} (hx : x ∈ TS) {fin : Direction 3}
    (hout : ∀ f l, x f = some l → f ≠ fin → Out f l)
    (hin : ∃ l, x fin = some l ∧ D fin l = some x) : inF x = fin := by
  have hex : ∃ f, ∃ l, x f = some l ∧ D f l = some x := ⟨fin, hin⟩
  unfold inF
  rw [dif_pos hex]
  obtain ⟨l, hl, hd⟩ := Classical.choose_spec hex
  exact spec2_decoded hout hl hd

/-- **The input face carries a label, decoded to the tile.** -/
theorem in_face {x : T3} (hx : x ∈ TS) : ∃ l, x (inF x) = some l ∧ D (inF x) l = some x := by
  obtain ⟨fin, hin, hout⟩ := spec2 x hx
  rw [inF_eq hx hout hin]
  exact hin

/-- **Every labelled face is the input or an output.** -/
theorem face_cases {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l) :
    (f = inF x ∧ D f l = some x) ∨ (f ≠ inF x ∧ Out f l) := by
  obtain ⟨fin, hin, hout⟩ := spec2 x hx
  rw [inF_eq hx hout hin]
  by_cases h : f = fin
  · subst h
    obtain ⟨l', hl', hd⟩ := hin
    rw [hf] at hl'
    cases hl'
    exact Or.inl ⟨rfl, hd⟩
  · exact Or.inr ⟨h, hout f l hf h⟩

/-- The decoder returns a station tile only on its designated input. -/
theorem decoded_eq {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l)
    (hd : D f l = some x) : f = inF x := by
  rcases face_cases hx hf with ⟨h, _⟩ | ⟨_, ⟨_, hr⟩ | ⟨hrs, _⟩⟩
  · exact h
  · exact absurd ((D_some hd).1.symm.trans hr) (ne_opposite f)
  · exact (rs_not_decoded hrs hd).elim

/-- A reset-start port of a station tile sits on `yp`, off the input. -/
theorem rs_face {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l)
    (hrs : IsRS l) : f = yp := by
  rcases face_cases hx hf with ⟨_, hd⟩ | ⟨_, ⟨hn, _⟩ | ⟨_, h⟩⟩
  · exact (rs_not_decoded hrs hd).elim
  · exact (hn hrs).elim
  · exact h

/-- **Typed station contact.** Two station tiles carrying one label on facing faces: the face
is the input of the first, or its opposite is the input of the second. -/
theorem typed_contact {a a' : T3} (ha : a ∈ TS) (ha' : a' ∈ TS) {e : Direction 3} {l : Label}
    (h1 : a e = some l) (h2 : a' e.opposite = some l) :
    e = inF a ∨ e.opposite = inF a' := by
  rcases face_cases ha h1 with ⟨h, _⟩ | ⟨_, hout⟩
  · exact Or.inl h
  · rcases face_cases ha' h2 with ⟨h, _⟩ | ⟨_, hout'⟩
    · exact Or.inr h
    · exfalso
      rcases hout with ⟨hn, hr⟩ | ⟨hrs, hy⟩
      · rcases hout' with ⟨_, hr'⟩ | ⟨hrs', _⟩
        · rw [Direction.opposite_opposite] at hr'
          exact ne_opposite e (hr'.symm.trans hr)
        · exact hn hrs'
      · rcases hout' with ⟨hn', _⟩ | ⟨_, hy'⟩
        · exact hn' hrs
        · rw [hy] at hy'
          exact absurd hy' (by decide)

end Tile.Construction.Probe.StationFaces

#print axioms Tile.Construction.Probe.StationFaces.spec2
#print axioms Tile.Construction.Probe.StationFaces.in_face
#print axioms Tile.Construction.Probe.StationFaces.face_cases
#print axioms Tile.Construction.Probe.StationFaces.decoded_eq
#print axioms Tile.Construction.Probe.StationFaces.typed_contact
