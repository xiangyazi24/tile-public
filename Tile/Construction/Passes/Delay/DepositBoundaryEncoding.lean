/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositRepairLabels
public import Tile.Construction.Passes.Delay.GateTerminal
public import Tile.Construction.Passes.Delay.FrameExclusion

@[expose] public section


/-! Target-specific String and normalized-frame decoding for the DELAY
reset and tail boundaries. This layer contains no inventory assertion. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.SpellingFields
open Tile.Construction.Passes.Delay.WestSpelling

def NoAt (s : String) : Prop := '@' ∉ s.toList

theorem noAt_append (s t : String) (hs : NoAt s) (ht : NoAt t) : NoAt (s ++ t) := by
  simpa only [NoAt,String.toList_append,List.mem_append,not_or] using And.intro hs ht

theorem noAt_nat (n : Nat) : NoAt (toString n) :=
  nat_separator_absent n '@' (by decide)

theorem noAt_append_iff (s t : String) : NoAt (s ++ t) ↔ NoAt s ∧ NoAt t := by
  simp only [NoAt,String.toList_append,List.mem_append,not_or]

theorem noAt_mode (μ : Mode) : NoAt (modeSpell μ) := by
  cases μ <;> unfold NoAt modeSpell <;> decide
theorem noAt_parity (p : Parity) : NoAt (paritySpell p) := by
  cases p <;> unfold NoAt paritySpell <;> decide
theorem noAt_bit (b : Bool) : NoAt (bitSpell b) := by
  cases b <;> unfold NoAt bitSpell <;> decide

theorem noAt_key (k : DKey) : NoAt (keySpell k) := by
  cases k with
  | idle ph =>
    simp only [keySpell,noAt_append_iff,noAt_nat,and_true]
    unfold NoAt; decide
  | dormant => unfold NoAt keySpell; decide
  | deposit ph bit first final =>
    simp only [keySpell,noAt_append_iff,noAt_nat,noAt_bit,and_true]
    cases first <;> cases final <;> unfold NoAt <;> decide

theorem noAt_resetToken (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) := by
  cases token with
  | live k => exact noAt_key k
  | dormant s =>
    cases hv : Tile.Construction.Passes.Delay.StateView.view s with
    | idle ph =>
      simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
          ↓reduceIte]
      unfold NoAt; decide
    | output ph first held seen =>
      cases seen <;> cases held <;>
        simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,
            Bool.false_eq_true,↓reduceIte]
      all_goals first
      | (unfold NoAt; decide)
      | (simp only [noAt_append_iff,noAt_nat,and_true]
         cases first <;> unfold NoAt <;> decide)

theorem noAt_reset (μ : Mode) (p : Parity) (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p token) := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_resetToken,and_true]
  unfold NoAt; decide

theorem noAt_tail (μ : Mode) (p : Parity) (k : DKey) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_key,and_true]
  unfold NoAt; decide

theorem modeSpell_injective : Function.Injective modeSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [modeSpell]

theorem paritySpell_injective : Function.Injective paritySpell := by
  intro a b h; cases a <;> cases b <;> simp_all [paritySpell]

theorem bitSpell_injective : Function.Injective bitSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [bitSpell]

theorem flags_injective (f z f' z' : Bool)
    (h : (if f then "F" else "") ++ (if z then "Z" else "") =
      (if f' then "F" else "") ++ (if z' then "Z" else "")) : f = f' ∧ z = z' := by
  cases f <;> cases z <;> cases f' <;> cases z' <;> simp_all

theorem keySpell_deposit_reflect (m n : Nat) (b c f g z w : Bool)
    (h : keySpell (.deposit m b f z) = keySpell (.deposit n c g w)) :
    m = n ∧ b = c ∧ f = g ∧ z = w := by
  have hblit : "b" = String.singleton 'b' := by decide
  have h0 : toString m ++ String.singleton 'b' ++
        (bitSpell b ++ ((if f then "F" else "") ++ (if z then "Z" else ""))) =
      toString n ++ String.singleton 'b' ++
        (bitSpell c ++ ((if g then "F" else "") ++ (if w then "Z" else ""))) := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hblit,String.append_assoc] using h
  obtain ⟨hm,ht⟩ := nat_field_inj 'b' (by decide) _ _ _ _ h0
  obtain ⟨hb,hfz⟩ := string_fixed_prefix_inj (bitSpell b) _ (bitSpell c) _
    (by cases b <;> cases c <;> decide) ht
  obtain ⟨hf,hz⟩ := flags_injective f z g w hfz
  exact ⟨hm,bitSpell_injective hb,hf,hz⟩

theorem keySpell_deposit_ne_dormant (ph : Nat) (bit first final : Bool) :
    keySpell (.deposit ph bit first final) ≠ keySpell .dormant := by
  intro h
  have hlit : "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") := by decide
  have h0 : toString ph ++ ("b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else "")) =
      String.singleton 'o' ++ "rmant" := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hlit,String.append_assoc] using h
  exact nat_start_ne ph _ "rmant" 'o' (by decide) h0

theorem keySpell_idle_ne_deposit (m n : Nat) (bit first final : Bool) :
    keySpell (.idle m) ≠ keySpell (.deposit n bit first final) := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_idle_ne_dormant (m : Nat) :
    keySpell (.idle m) ≠ keySpell .dormant := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_injective : Function.Injective keySpell := by
  intro a b h
  cases a with
  | idle m =>
    cases b with
    | idle n =>
      apply congrArg DKey.idle
      apply Nat.repr_injective
      exact (String.append_right_inj "DLYi").mp h
    | deposit n bit first final => exact False.elim (keySpell_idle_ne_deposit m n bit first final h)
    | dormant => exact False.elim (keySpell_idle_ne_dormant m h)
  | deposit m bit first final =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_deposit n m bit first final h.symm)
    | deposit n bit' first' final' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := keySpell_deposit_reflect m n bit bit' first first' final final' h
      rfl
    | dormant => exact False.elim (keySpell_deposit_ne_dormant m bit first final h)
  | dormant =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_dormant n h.symm)
    | deposit n bit first final => exact False.elim (keySpell_deposit_ne_dormant n bit first
        final h.symm)
    | dormant => rfl

/-- Every dormant-token branch has a distinct source constructor head.
Only live targets are reflected; no injectivity of arbitrary dormant
tokens is asserted. -/
theorem dormantStem_ne_live (tail : String) (k : DKey) (hk : k.live = true) :
    "DLYdormant" ++ tail ≠ keySpell k := by
  cases k with
  | dormant => simp [DKey.live] at hk
  | idle ph =>
    intro h
    have hh := congrArg (fun s : String => s.toList.take 4) h
    simp [keySpell,String.toList_append] at hh
  | deposit ph bit first final =>
    intro h
    have hlit : "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") := by decide
    have h0 : toString ph ++ ("b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else "")) =
        String.singleton 'o' ++ ("rmant" ++ tail) := by
      apply (String.append_right_inj "DLYd").mp
      simpa only [keySpell,hlit,String.append_assoc] using h.symm
    exact nat_start_ne ph _ _ 'o' (by decide) h0

theorem invalidStem_ne_key (k : DKey) : "INVALID-DORMANT-STATE" ≠ keySpell k := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 1) h
  cases k <;> simp [keySpell,String.toList_append] at hh

theorem dormantToken_ne_live (s : DState) (k : DKey) (hk : k.live = true) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) ≠ keySpell k := by
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simpa only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
        ↓reduceIte] using invalidStem_ne_key k
  | output ph first held seen =>
    cases seen <;> cases held <;>
      simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
          ↓reduceIte]
    all_goals first
    | exact invalidStem_ne_key k
    | (simpa only [String.append_assoc] using
        dormantStem_ne_live (toString ph.val ++ (if first then "F" else "")) k hk)
    | (have hlit : "DLYdormantFZ" = "DLYdormant" ++ "FZ" := by decide
       rw [hlit]
       exact dormantStem_ne_live "FZ" k hk)

theorem resetToken_eq_live (t : ResetToken) (k : DKey) (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t = keySpell k) :
        t = .live k := by
  cases t with
  | live k' => exact congrArg ResetToken.live (keySpell_injective h)
  | dormant s => exact False.elim (dormantToken_ne_live s k hk h)

theorem resetSpell_live_reflect (μ ν : Mode) (p q : Parity) (t : ResetToken) (k : DKey)
    (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t =
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell ν q (.live k)) :
    μ = ν ∧ p = q ∧ t = .live k := by
  obtain ⟨hbody,hmode⟩ := string_fixed_suffix_inj
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]~") (modeSpell μ)
    ("c43-r1-reset-start[" ++ paritySpell q ++ "," ++ keySpell k ++ "]~") (modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : paritySpell p ++ ("," ++ Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell
      t) =
      paritySpell q ++ ("," ++ keySpell k) := by
    apply (String.append_right_inj "c43-r1-reset-start[").mp
    simpa only [String.append_assoc] using (String.append_left_inj "]~").mp hbody
  obtain ⟨hpar,htok⟩ := string_fixed_prefix_inj (paritySpell p) _ (paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,
    resetToken_eq_live t k hk ((String.append_right_inj ",").mp htok)⟩

theorem tailSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey)
    (h : Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork =
      Tile.Construction.Passes.Delay.Spelling.routeSpell ν q l .tailFork) : μ = ν ∧ p = q ∧ k =
          l := by
  obtain ⟨hbody,hmode⟩ := string_fixed_suffix_inj
    ("c43-r1-reset-tail-fork[" ++ paritySpell p ++ "]" ++ "#" ++ keySpell k ++ "~") (modeSpell μ)
    ("c43-r1-reset-tail-fork[" ++ paritySpell q ++ "]" ++ "#" ++ keySpell l ++ "~") (modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : paritySpell p ++ ("]" ++ ("#" ++ keySpell k)) =
      paritySpell q ++ ("]" ++ ("#" ++ keySpell l)) := by
    apply (String.append_right_inj "c43-r1-reset-tail-fork[").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hkey⟩ := string_fixed_prefix_inj (paritySpell p) _ (paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,
    keySpell_injective ((String.append_right_inj "#").mp ((String.append_right_inj "]").mp hkey))⟩

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

#print axioms NoAt
#print axioms noAt_append
#print axioms noAt_nat
#print axioms noAt_append_iff
#print axioms noAt_mode
#print axioms noAt_parity
#print axioms noAt_bit
#print axioms noAt_key
#print axioms noAt_resetToken
#print axioms noAt_reset
#print axioms noAt_tail
#print axioms modeSpell_injective
#print axioms paritySpell_injective
#print axioms bitSpell_injective
#print axioms flags_injective
#print axioms keySpell_deposit_reflect
#print axioms keySpell_deposit_ne_dormant
#print axioms keySpell_idle_ne_deposit
#print axioms keySpell_idle_ne_dormant
#print axioms keySpell_injective
#print axioms dormantStem_ne_live
#print axioms invalidStem_ne_key
#print axioms dormantToken_ne_live
#print axioms resetToken_eq_live
#print axioms resetSpell_live_reflect
#print axioms tailSpell_reflect
#print axioms boundary_reset
#print axioms boundary_tail
end Tile.Construction.Passes.Delay.DepositBoundaryEncoding
