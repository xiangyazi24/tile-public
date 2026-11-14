/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralControlSpelling
public import Tile.Section4.U4.DelayStructuralKeySpelling
public import Tile.Section4.U4.DelayStructuralLiveKeys

@[expose] public section


/-! Reset spelling on the actual control-state image. Dormant tokens retain
state information; arbitrary ResetToken values are deliberately outside the
injectivity claim because their invalid fallback spellings may coincide. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralResetSpelling
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralNorthSpelling
open Tile.Section4.U4.DelayStructuralSpellingFields

/-- A dormant source state either holds zero, or is the unique first-pass
held-one state. This classification uses validity, not a phase lookup table. -/
theorem dormant_state_cases (s : DState) (hs : keyOf s = .dormant) :
    (∃ p f, s.val = .output p f false false) ∨
      s.val = .output 0 true true false := by
  rcases s with ⟨v,hv⟩
  cases v with
  | idle p => simp [keyOf] at hs
  | output p first held seen =>
      simp only [keyOf] at hs
      split_ifs at hs with h
      · have hb : seen = false ∧ (held = false ∨ first = true) := by simpa using h
        have hz := hb.1
        have hh := hb.2
        subst seen
        rcases hh with hh | hf
        · subst held
          exact Or.inl ⟨p,first,rfl⟩
        · subst first
          by_cases hh : held = false
          · subst held
            exact Or.inl ⟨p,true,rfl⟩
          · have hb : held = true := by cases held <;> simp_all
            subst held
            have hp : p = 0 := (show outputPhase p = true ∧ p = 0 from by
              simpa [valid] using hv).2
            subst p
            exact Or.inr rfl

private theorem numeric_flag_inj (m n : Nat) (f g : Bool)
    (h : toString m ++ (if f then "F" else "") =
      toString n ++ (if g then "F" else "")) : m = n ∧ f = g := by
  obtain ⟨hn,hf⟩ := nat_prefix_inj m n _ _
    (by cases f <;> simp) (by cases g <;> simp) h
  exact ⟨hn,by cases f <;> cases g <;> simp_all⟩

/-- Dormant spelling is injective on the valid dormant-state image. -/
theorem dormant_spelling_injective (s t : DState)
    (hs : keyOf s = .dormant) (ht : keyOf t = .dormant)
    (h : resetTokenSpell (.dormant s) = resetTokenSpell (.dormant t)) : s = t := by
  rcases dormant_state_cases s hs with ⟨p,f,hp⟩ | hp
  · rcases dormant_state_cases t ht with ⟨q,g,hq⟩ | hq
    · have hn : toString p.val ++ (if f then "F" else "") =
          toString q.val ++ (if g then "F" else "") := by
        simpa [resetTokenSpell,DelayStructuralStateView.view,hp,hq,String.append_assoc,
          show "DLYdormantFZ" = "DLYdormant" ++ "FZ" from by decide] using h
      obtain ⟨hn,hf⟩ := numeric_flag_inj p.val q.val f g hn
      apply Subtype.ext
      rw [hp,hq,Fin.ext hn,hf]
    · have hn : toString p.val ++ (if f then "F" else "") = "FZ" := by
        have hh : "DLYdormant" ++ (toString p.val ++ (if f then "F" else "")) = "DLYdormantFZ" := by
          simpa [resetTokenSpell,DelayStructuralStateView.view,hp,hq,String.append_assoc] using h
        rw [show "DLYdormantFZ" = "DLYdormant" ++ "FZ" from by decide] at hh
        exact (String.append_right_inj _).mp hh
      exact False.elim (nat_start_ne p.val _ "Z" 'F' (by decide)
        (by simpa using hn))
  · rcases dormant_state_cases t ht with ⟨q,g,hq⟩ | hq
    · have hn : toString q.val ++ (if g then "F" else "") = "FZ" := by
        have hh : "DLYdormant" ++ (toString q.val ++ (if g then "F" else "")) = "DLYdormantFZ" := by
          simpa [resetTokenSpell,DelayStructuralStateView.view,hp,hq,String.append_assoc] using h.symm
        rw [show "DLYdormantFZ" = "DLYdormant" ++ "FZ" from by decide] at hh
        exact (String.append_right_inj _).mp hh
      exact False.elim (nat_start_ne q.val _ "Z" 'F' (by decide)
        (by simpa using hn))
    · exact Subtype.ext (hp.trans hq.symm)

/-- Every actual dormant token uses the dormant prefix, including the special
first-pass name. -/
theorem dormant_spelling_form (s : DState) (hs : keyOf s = .dormant) :
    ∃ suffix : String, resetTokenSpell (.dormant s) = "DLYdormant" ++ suffix := by
  rcases dormant_state_cases s hs with ⟨p,f,hp⟩ | hp
  · refine ⟨toString p.val ++ (if f then "F" else ""),?_⟩
    simp [resetTokenSpell,DelayStructuralStateView.view,hp,String.append_assoc]
  · exact ⟨"FZ",by simp [resetTokenSpell,DelayStructuralStateView.view,hp]⟩

private theorem live_key_ne_dormant (k : DKey) (hk : k.live = true) (suffix : String) :
    DelayStructuralWestSpelling.keySpell k ≠ "DLYdormant" ++ suffix := by
  intro h
  cases k with
  | idle n =>
      have hp := congrArg (fun x : String => x.toList.take 4) h
      dsimp only [DelayStructuralWestSpelling.keySpell] at hp <;>
        simp [String.toList_append] at hp
  | deposit n bit first final =>
      have hn : toString n ++ ("b" ++ (DelayStructuralWestSpelling.bitSpell bit ++
          ((if first then "F" else "") ++ (if final then "Z" else "")))) =
          String.singleton 'o' ++ ("rmant" ++ suffix) := by
        rw [show "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") from by decide] at h
        apply (String.append_right_inj "DLYd").mp
        simpa only [DelayStructuralWestSpelling.keySpell,String.append_assoc]
          using h
      exact nat_start_ne n _ _ 'o' (by decide) hn
  | dormant => simp [DKey.live] at hk

private theorem tokenSpell_of_live (s : DState) (hs : (keyOf s).live = true) :
    resetTokenSpell (resetToken s) = DelayStructuralWestSpelling.keySpell (keyOf s) := by
  cases hk : keyOf s <;> simp_all [resetToken,resetTokenSpell,DKey.live]

private theorem tokenSpell_of_dormant (s : DState) (hs : keyOf s = .dormant) :
    resetTokenSpell (resetToken s) = resetTokenSpell (.dormant s) := by
  simp [resetToken,hs]

private theorem live_of_ne_dormant (s : DState) (hs : keyOf s ≠ .dormant) :
    (keyOf s).live = true := by
  cases hk : keyOf s <;> simp_all [DKey.live]

/-- Actual source reset-state spelling retains all 87 control states. This is
injectivity of the source image, not of arbitrary ResetToken values. -/
theorem reset_state_spelling_injective :
    Function.Injective (fun s : DState => resetTokenSpell (resetToken s)) := by
  intro s t h
  change resetTokenSpell (resetToken s) = resetTokenSpell (resetToken t) at h
  by_cases hs : keyOf s = .dormant
  · rw [tokenSpell_of_dormant s hs] at h
    by_cases ht : keyOf t = .dormant
    · rw [tokenSpell_of_dormant t ht] at h
      exact dormant_spelling_injective s t hs ht h
    · have hl := live_of_ne_dormant t ht
      rw [tokenSpell_of_live t hl] at h
      obtain ⟨suffix,he⟩ := dormant_spelling_form s hs
      exact False.elim (live_key_ne_dormant (keyOf t) hl suffix (h.symm.trans he))
  · have hl := live_of_ne_dormant s hs
    rw [tokenSpell_of_live s hl] at h
    by_cases ht : keyOf t = .dormant
    · rw [tokenSpell_of_dormant t ht] at h
      obtain ⟨suffix,he⟩ := dormant_spelling_form t ht
      exact False.elim (live_key_ne_dormant (keyOf s) hl suffix (h.trans he))
    · have hl' := live_of_ne_dormant t ht
      rw [tokenSpell_of_live t hl'] at h
      exact keyOf_injective_on_live s t hl (DelayStructuralKeySpelling.keySpell_injective h)

/-- A reset-start wire separates mode, parity and token spelling; no
injectivity of arbitrary token constructors is assumed. -/
theorem resetStart_fields (μ ν : Mode) (p q : Parity) (k l : ResetToken)
    (h : resetStartSpell μ p k = resetStartSpell ν q l) :
    μ = ν ∧ p = q ∧ resetTokenSpell k = resetTokenSpell l := by
  let stem (p : Parity) (k : ResetToken) :=
    "c43-r1-reset-start[" ++ ((DelayStructuralWestSpelling.paritySpell p ++
      ("," ++ resetTokenSpell k)) ++ "]~")
  have hh : stem p k ++ DelayStructuralWestSpelling.modeSpell μ =
      stem q l ++ DelayStructuralWestSpelling.modeSpell ν := by
    dsimp only [stem,resetStartSpell] at h ⊢
    simpa only [String.append_assoc] using h
  obtain ⟨hpre,hm⟩ := string_fixed_suffix_inj _ _ _ _
    (by cases μ <;> cases ν <;> rfl) hh
  have hm' : μ = ν := by
    cases μ <;> cases ν <;> simp_all [DelayStructuralWestSpelling.modeSpell]
  simp only [stem,String.append_right_inj,String.append_left_inj] at hpre
  obtain ⟨hp,hn⟩ := string_fixed_prefix_inj _ _ _ _
    (by cases p <;> cases q <;> rfl) hpre
  have hp' : p = q := by
    cases p <;> cases q <;> simp_all [DelayStructuralWestSpelling.paritySpell]
  exact ⟨hm',hp',(String.append_right_inj ",").mp hn⟩

/-- Reset-start spellings identify all bounded source parameters. -/
theorem resetStart_state_injective (μ ν : Mode) (p q : Parity) (s t : DState)
    (h : resetStartSpell μ p (resetToken s) = resetStartSpell ν q (resetToken t)) :
    μ = ν ∧ p = q ∧ s = t := by
  obtain ⟨hm,hp,hs⟩ := resetStart_fields μ ν p q (resetToken s) (resetToken t) h
  exact ⟨hm,hp,reset_state_spelling_injective hs⟩

/-- Spelling identifies the reset-start constructor and its outer parameters,
while retaining token equality only at the spelling level. -/
theorem resetStart_preimage (g : Label) (μ : Mode) (p : Parity) (k : ResetToken)
    (h : Tile.Section4.U4.DelayStructuralSpelling.spell g = resetStartSpell μ p k) :
    ∃ token, g = .resetStart μ p token ∧ resetTokenSpell token = resetTokenSpell k := by
  have hp := congrArg (fun x : String => x.toList.take 14) h
  cases g with
  | resetStart ν q token =>
      obtain ⟨rfl,rfl,ht⟩ := resetStart_fields ν μ q p token k h
      exact ⟨token,rfl,ht⟩
  | north ν a =>
      cases a <;> dsimp only [Tile.Section4.U4.DelayStructuralSpelling.spell, Tile.Section4.U4.DelayStructuralNorthSpelling.spell, portSpell, northBase, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | guide ν q t a =>
      cases a <;> dsimp only [Tile.Section4.U4.DelayStructuralSpelling.spell, guidePortSpell, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | excursion ν q l a =>
      dsimp only [Tile.Section4.U4.DelayStructuralSpelling.spell, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | west w =>
      rcases w with ⟨ν,q,l,a⟩
      cases a <;> dsimp only [Tile.Section4.U4.DelayStructuralSpelling.spell, Tile.Section4.U4.DelayStructuralWestSpelling.spell, Tile.Section4.U4.DelayStructuralWestSpelling.portSpell, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | route ν q l a =>
      cases a <;> dsimp only [Tile.Section4.U4.DelayStructuralSpelling.spell, Tile.Section4.U4.DelayStructuralSpelling.routeSpell, Tile.Section4.U4.DelayStructuralSpelling.routePortSpell, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp
  | gate ν =>
      dsimp only [Tile.Section4.U4.DelayStructuralSpelling.spell, Tile.Section4.U4.DelayStructuralSpelling.gateSpell, resetStartSpell] at hp <;>
        simp [String.toList_append] at hp

#print axioms resetStart_preimage
#print axioms resetStart_state_injective
#print axioms reset_state_spelling_injective
#print axioms dormant_state_cases
#print axioms dormant_spelling_injective
end Tile.Section4.U4.DelayStructuralResetSpelling
