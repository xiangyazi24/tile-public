/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralControlCardinality
public import Tile.Section4.U4.DelayStructuralWest

@[expose] public section


/-! Live reset keys retain their source control state. Dormant states are
excluded before taking the image, so their deliberate key collapse does not
enter the live-key count. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralControl

theorem keyOf_injective_on_live (s t : DState) (hs : (keyOf s).live = true)
    (he : keyOf s = keyOf t) : s = t := by
  rcases s with ⟨sv,sh⟩
  rcases t with ⟨tv,th⟩
  apply Subtype.ext
  cases sv with
  | idle p =>
      cases tv with
      | idle q =>
          have hp : p = q := Fin.ext (DKey.idle.inj he)
          exact congrArg StateView.idle hp
      | output q first held seen =>
          simp only [keyOf] at he
          split_ifs at he
  | output p first held seen =>
      have hn : ¬(!seen && (!held || first)) = true := by
        intro h
        simp [keyOf,h,DKey.live] at hs
      cases tv with
      | idle q => simp [keyOf,hn] at he
      | output q first' held' seen' =>
          have hn' : ¬(!seen' && (!held' || first')) = true := by
            intro h
            simp [keyOf,hn,h] at he
          simp only [keyOf,if_neg hn,if_neg hn',DKey.deposit.injEq] at he
          obtain ⟨hp,hheld,hfirst,hseen⟩ := he
          have hp' : p = q := Fin.ext hp
          have hs' : seen = seen' := by simpa using congrArg Bool.not hseen
          subst q
          subst held'
          subst first'
          subst seen'
          rfl

/-- The live source key image, with any physical role sharing accounted for. -/
def liveKeys : Finset DKey := Finset.univ.image (fun s : LiveControlState => keyOf s.val)

theorem liveKeys_card : liveKeys.card = 68 := by
  have hinj : Function.Injective (fun s : LiveControlState => keyOf s.val) := by
    intro s t h
    apply Subtype.ext
    exact keyOf_injective_on_live s.val t.val s.property h
  rw [liveKeys,Finset.card_image_of_injective _ hinj,Finset.card_univ]
  exact liveControlState_card

abbrev ContinuingState := {s : DState // DelayStructuralWest.continuing (keyOf s) = true}
abbrev ContinuingCode := IdlePhase ⊕ (OutputPhase × Bool) ⊕ Bool

def continuingStateOfCode : ContinuingCode → ContinuingState
  | .inl p => ⟨stateOfCode (.inl p),rfl⟩
  | .inr (.inl (p,held)) => ⟨stateOfCode (.inr (.inl (p,held,true))),by
      cases held <;> rfl⟩
  | .inr (.inr held) => ⟨stateOfCode (.inr (.inr (held,true))),by
      cases held <;> rfl⟩

def continuingCodeOfState (s : ContinuingState) : ContinuingCode :=
  match hview : s.val.val with
  | .idle p => .inl ⟨p,by
      have h := s.val.property
      rw [hview] at h
      simp only [valid] at h
      cases he : outputPhase p <;> simp_all⟩
  | .output p false held _ => .inr (.inl (⟨p,by
      have h := s.val.property
      simpa [hview,valid] using h⟩,held))
  | .output _ true held _ => .inr (.inr held)

theorem continuingStateOfCode_continuingCodeOfState (s : ContinuingState) :
    continuingStateOfCode (continuingCodeOfState s) = s := by
  rcases s with ⟨⟨v,hvalid⟩,hcont⟩
  cases v with
  | idle p => rfl
  | output p first held seen =>
      have hseen : seen = true := by
        cases first <;> cases held <;> cases seen <;>
          simp_all [keyOf,DelayStructuralWest.continuing]
      subst seen
      cases first with
      | false => rfl
      | true =>
          have hp : p = 0 := by
            apply Fin.ext
            simp only [valid,Bool.and_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] at hvalid
            exact hvalid.2
          subst p
          rfl

theorem continuingCodeOfState_continuingStateOfCode (c : ContinuingCode) :
    continuingCodeOfState (continuingStateOfCode c) = c := by
  rcases c with p | (⟨p,held⟩ | held) <;> rfl

/-- Exactly51 continuing reset states, counted by their source constructors. -/
theorem continuingState_card : Fintype.card ContinuingState = 51 := by
  let e : ContinuingCode ≃ ContinuingState := ⟨continuingStateOfCode,continuingCodeOfState,
    continuingCodeOfState_continuingStateOfCode,continuingStateOfCode_continuingCodeOfState⟩
  rw [← Fintype.card_congr e]
  simp [ContinuingCode,outputPhase_card]

theorem continuing_key_live (k : DKey) (h : DelayStructuralWest.continuing k = true) :
    k.live = true := by
  cases k with
  | idle ph => rfl
  | deposit ph bit first final => rfl
  | dormant => simp [DelayStructuralWest.continuing] at h

/-- Final states are exactly the live states left after removing continuing ones. -/
abbrev FinalControlState := {s : LiveControlState //
  DelayStructuralWest.continuing (keyOf s.val) ≠ true}

theorem finalControlState_card : Fintype.card FinalControlState = 17 := by
  let e : ContinuingState ≃ {s : LiveControlState //
      DelayStructuralWest.continuing (keyOf s.val) = true} :=
    { toFun := fun s => ⟨⟨s.val,continuing_key_live _ s.property⟩,s.property⟩
      invFun := fun s => ⟨s.val.val,s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcount := Fintype.card_congr e
  rw [continuingState_card] at hcount
  rw [Fintype.card_subtype_compl,liveControlState_card,← hcount]

#print axioms finalControlState_card

#print axioms continuingState_card

#print axioms keyOf_injective_on_live
#print axioms liveKeys_card
end Tile.Section4.U4.DelayStructuralControl
