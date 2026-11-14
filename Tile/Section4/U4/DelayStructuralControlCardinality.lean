/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralControl
public import Mathlib.Data.Fintype.Card

@[expose] public section


/-! Source control-domain cardinalities from the17-point output-phase formula.
No phase lookup table is used: strict spacing proves distinct output phases,
and the defining range supplies every output phase. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralControl

abbrev OutputPhase := {p : Fin 32 // outputPhase p = true}
abbrev IdlePhase := {p : Fin 32 // outputPhase p ≠ true}

/-- The source's17 output phases, indexed by their arithmetic construction. -/
def phaseOfIndex (m : Fin 17) : OutputPhase :=
  ⟨⟨(32*m.val+16)/17,by have hm := m.isLt; omega⟩,by
    simp only [outputPhase,List.any_eq_true]
    exact ⟨m.val,List.mem_range.mpr m.isLt,by simp⟩⟩

theorem phaseOfIndex_injective : Function.Injective phaseOfIndex := by
  intro m n h
  have he := congrArg (fun x : OutputPhase => x.val.val) h
  change (32*m.val+16)/17 = (32*n.val+16)/17 at he
  apply Fin.ext
  omega

theorem phaseOfIndex_surjective : Function.Surjective phaseOfIndex := by
  intro p
  have hp := p.property
  simp only [outputPhase,List.any_eq_true,List.mem_range,beq_iff_eq] at hp
  obtain ⟨m,hm,he⟩ := hp
  refine ⟨⟨m,hm⟩,?_⟩
  apply Subtype.ext
  apply Fin.ext
  exact he.symm

/-- Exactly17 output phases, by the source parameterization. -/
theorem outputPhase_card : Fintype.card OutputPhase = 17 := by
  rw [← Fintype.card_congr (Equiv.ofBijective phaseOfIndex
    ⟨phaseOfIndex_injective,phaseOfIndex_surjective⟩)]
  exact Fintype.card_fin 17

/-- The remaining15 phases carry idle states. -/
theorem idlePhase_card : Fintype.card IdlePhase = 15 := by
  rw [Fintype.card_subtype_compl]
  simp [outputPhase_card,Fintype.card_fin]

/-- Idle states, ordinary output states, and the extra first-output states. -/
abbrev StateCode := IdlePhase ⊕ (OutputPhase × Bool × Bool) ⊕ (Bool × Bool)

def stateOfCode : StateCode → DState
  | .inl p => ⟨.idle p.val, by
      simp only [valid]
      have hp := p.property
      cases h : outputPhase p.val <;> simp_all⟩
  | .inr (.inl (p,held,seen)) => ⟨.output p.val false held seen,by
      simpa [valid] using p.property⟩
  | .inr (.inr (held,seen)) => ⟨.output 0 true held seen,by
      simpa [valid] using (show outputPhase 0 = true by decide)⟩

def codeOfState : DState → StateCode
  | ⟨.idle p,h⟩ => .inl ⟨p,by
      simp only [valid] at h
      cases he : outputPhase p <;> simp_all⟩
  | ⟨.output p false held seen,h⟩ =>
      .inr (.inl (⟨p,by simpa [valid] using h⟩,held,seen))
  | ⟨.output _ true held seen,_⟩ => .inr (.inr (held,seen))

theorem stateOfCode_codeOfState (s : DState) : stateOfCode (codeOfState s) = s := by
  rcases s with ⟨v,h⟩
  cases v with
  | idle p => rfl
  | output p first held seen =>
      cases first with
      | false => rfl
      | true =>
          have hp : p = 0 := by
            apply Fin.ext
            have hh := h
            simp only [valid,Bool.and_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] at hh
            exact hh.2
          subst p
          rfl

theorem codeOfState_stateOfCode (c : StateCode) : codeOfState (stateOfCode c) = c := by
  rcases c with p | (⟨p,held,seen⟩ | ⟨held,seen⟩) <;> rfl

/-- The87 source states, counted compositionally rather than by unfolding
all states and flags in a generated enumeration. -/
theorem dState_card : Fintype.card DState = 87 := by
  let e : StateCode ≃ DState := ⟨stateOfCode,codeOfState,
    codeOfState_stateOfCode,stateOfCode_codeOfState⟩
  rw [← Fintype.card_congr e]
  simp [StateCode,outputPhase_card]

/-- The three ordinary live-output bit pairs; no phase data is enumerated. -/
abbrev LiveBits := {v : Bool × Bool // (v.2 || v.1) = true}
abbrev LiveCode := IdlePhase ⊕ (OutputPhase × LiveBits) ⊕ Bool
abbrev LiveControlState := {s : DState // (keyOf s).live = true}

def liveStateOfCode : LiveCode → LiveControlState
  | .inl p => ⟨stateOfCode (.inl p),rfl⟩
  | .inr (.inl (p,bits)) => ⟨stateOfCode (.inr (.inl (p,bits.val))),by
      rcases bits with ⟨⟨held,seen⟩,h⟩
      cases held <;> cases seen
      · exact False.elim (by simpa using h)
      all_goals rfl⟩
  | .inr (.inr held) => ⟨stateOfCode (.inr (.inr (held,true))),by
      cases held <;> rfl⟩

def liveCodeOfState (s : LiveControlState) : LiveCode :=
  match hview : s.val.val with
  | .idle p => .inl ⟨p,by
      have h := s.val.property
      rw [hview] at h
      simp only [valid] at h
      cases he : outputPhase p <;> simp_all⟩
  | .output p false held seen => .inr (.inl (⟨p,by
      have h := s.val.property
      simpa [hview,valid] using h⟩,⟨(held,seen),by
      have h := s.property
      have hs : s.val = ⟨.output p false held seen,by
          have h := s.val.property; simpa [hview] using h⟩ := Subtype.ext hview
      rw [hs] at h
      cases held <;> cases seen <;> simp_all [keyOf,DKey.live]⟩))
  | .output _ true held _ => .inr (.inr held)

theorem liveStateOfCode_liveCodeOfState (s : LiveControlState) :
    liveStateOfCode (liveCodeOfState s) = s := by
  rcases s with ⟨⟨v,hvalid⟩,hlive⟩
  cases v with
  | idle p => rfl
  | output p first held seen =>
      cases first with
      | false => rfl
      | true =>
          have hp : p = 0 := by
            apply Fin.ext
            simp only [valid,Bool.and_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] at hvalid
            exact hvalid.2
          have hseen : seen = true := by
            cases held <;> cases seen <;> simp_all [keyOf,DKey.live]
          subst p
          subst seen
          rfl

theorem liveCodeOfState_liveStateOfCode (c : LiveCode) :
    liveCodeOfState (liveStateOfCode c) = c := by
  rcases c with p | (⟨p,⟨⟨held,seen⟩,h⟩⟩ | held) <;> rfl

/-- Exactly68 live reset-key states:15 idle, three per ordinary output
phase, and two first-output states. -/
theorem liveControlState_card : Fintype.card LiveControlState = 68 := by
  let e : LiveCode ≃ LiveControlState := ⟨liveStateOfCode,liveCodeOfState,
    liveCodeOfState_liveStateOfCode,liveStateOfCode_liveCodeOfState⟩
  rw [← Fintype.card_congr e]
  have hb : Fintype.card LiveBits = 3 := by decide
  simp [LiveCode,outputPhase_card,hb]

#print axioms liveControlState_card

#print axioms dState_card

#print axioms outputPhase_card
#print axioms idlePhase_card
end Tile.Section4.U4.DelayStructuralControl
