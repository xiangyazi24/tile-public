/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7C2
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part D: consequences for accepted inputs

* `AccGeo`: the geometric facts about an accepted input's old system extracted from
  `BoundedSimulation` (confinement, rightmost `H`, `H` in the final slab, an answer);
* for a producible `T`-state `α` of the Section 7 system: the old part lies in the rectangle,
  every `H'` lies in the rightmost old column, there is an `H'` in a terminal state, and the
  ray over the lowest-or-any `H'` is full.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

/-- Geometric facts on an accepted input's old system. -/
structure AccGeo (S : System 2 Label) (H : TTy Label) (W Ht : ℕ) (lo : ℤ) : Prop where
  rect : ∀ a : S.State, S.Producible a → a.1.support ⊆ rectangle W Ht
  rightmost : ∀ a : S.State, S.Producible a → ∀ p, a.1 p = some H →
    ∀ q ∈ a.1.support, q 0 ≤ p 0
  hlow : ∀ a : S.State, S.Producible a → ∀ p, a.1 p = some H → lo ≤ p 0
  answer : ∀ a : S.State, S.Producible a → S.Terminal a → ∃ p, a.1 p = some H

theorem exists_terminal_ext (S : System 2 Label) {a : S.State} (ha : S.Producible a) :
    ∃ b : S.State, S.Producible b ∧ S.Terminal b ∧
      Configuration.IsSubconfiguration a.1 b.1 := by
  obtain ⟨b, hab, hb⟩ := S.exists_terminalExtension a
  exact ⟨b, System.Produces.trans S ha hab, hb, System.Produces.isSubconfiguration S hab⟩

theorem accGeo_of_bounded {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ} {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) {x : BoundedTM.Input} (hx : M.Accepts x) :
    AccGeo (F.system x) H (t x.length * B x.length) (B x.length)
      (((B x.length * (t x.length - 1) : ℕ) : ℤ) + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha p hp
    obtain ⟨b, hb, hbt, hsub⟩ := exists_terminal_ext _ ha
    exact ((hsim.2.2 x).2 b hb hbt).1 (Configuration.IsSubconfiguration.support_mono hsub hp)
  · intro a ha p hp q hq
    obtain ⟨b, hb, hbt, hsub⟩ := exists_terminal_ext _ ha
    obtain ⟨_, _, hiff⟩ := (hsim.2.2 x).2 b hb hbt
    exact (hiff.mpr hx).2 p (hsub _ _ hp) q (Configuration.IsSubconfiguration.support_mono hsub hq)
  · intro a ha p hp
    obtain ⟨b, hb, hbt, hsub⟩ := exists_terminal_ext _ ha
    obtain ⟨_, ⟨q, hq, hqw⟩, hiff⟩ := (hsim.2.2 x).2 b hb hbt
    have := (hiff.mpr hx).2 p (hsub _ _ hp) q hq
    have h1 := hqw.1
    omega
  · intro a ha hat
    obtain ⟨_, _, hiff⟩ := (hsim.2.2 x).2 a ha hat
    exact (hiff.mpr hx).1

theorem box_pos {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ} {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (x : BoundedTM.Input) : 1 ≤ B x.length := by
  obtain ⟨b, hb, hbt, _⟩ := exists_terminal_ext (F.system x) (a := (F.system x).seedState)
    (Relation.ReflTransGen.refl |> fun h => Or.inl h)
  obtain ⟨_, ⟨q, _, hqw⟩, _⟩ := (hsim.2.2 x).2 b hb hbt
  have h := hqw.2.2.2
  have h2 := hqw.2.2.1
  omega

/-! ### The old part of a `T`-state -/

theorem oldPart_eq_some_iff {H : TTy Label} {w : Pos} {a : Raw (Section7Label Label)} {q : Pos}
    {σ : TTy Label} : oldPart H w a q = some σ ↔ a (w + q) = some (retagTile H σ) := by
  unfold oldPart
  constructor
  · intro h
    cases hh : a (w + q) with
    | none => rw [hh] at h; simp at h
    | some τ =>
      rw [hh] at h
      simp only [Option.bind_some] at h
      rw [retag_of_unretag h]
  · intro h
    rw [h]
    simp [unretag_retag]

theorem approx_producible {S : System 2 Label} {H : TTy Label} {w : Pos}
    {a : Raw (Section7Label Label)} (hO : OldApprox S H w a) (s : Finset Pos) :
    ∃ O : S.State, S.Producible O ∧ (∀ p σ, O.1 p = some σ → oldPart H w a p = some σ) ∧
      ∀ p ∈ s, O.1 p = oldPart H w a p := by
  obtain ⟨O, h1, h2, h3⟩ := hO s
  exact ⟨O, Or.inl h1, h2, h3⟩

section Terminal

variable {S : System 2 Label} {H : TTy Label} {W Ht : ℕ} {lo : ℤ} (hg : AccGeo S H W Ht lo)
  {w : Pos} (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)

include hg

theorem old_rect {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {q : Pos} {σ : TTy Label} (h : oldPart H w α.1 q = some σ) : q ∈ rectangle W Ht := by
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1 {q}
  have : O.1 q = some σ := by rw [h2 q (Finset.mem_singleton_self q)]; exact h
  exact hg.rect O hO (by simp [Configuration.mem_support, this])

theorem old_pair {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {q q' : Pos} {σ' : TTy Label} (h : oldPart H w α.1 q = some H)
    (h' : oldPart H w α.1 q' = some σ') : q' 0 ≤ q 0 := by
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1 {q, q'}
  have e1 : O.1 q = some H := by
    rw [h2 q (by simp)]; exact h
  have e2 : O.1 q' = some σ' := by
    rw [h2 q' (by simp)]; exact h'
  exact hg.rightmost O hO q e1 q' (by simp [Configuration.mem_support, e2])

theorem old_H_lo {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {q : Pos} (h : oldPart H w α.1 q = some H) : lo ≤ q 0 := by
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1 {q}
  have e1 : O.1 q = some H := by
    rw [h2 q (by simp)]; exact h
  exact hg.hlow O hO q e1

end Terminal

end Sec7

end MW17
