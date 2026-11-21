/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Tactic

@[expose] public section


set_option autoImplicit false

/-!
# Structural TRAVEL-v2 key classes

The eleven source keys used by the patched R4/R5 TRAVEL control machine and
their receiver classes.  TDN pass indices are zero-based in Lean: the source
keys `TRVtdn0`, `TRVtdn1`, and `TRVtdn3` launch TDN passes 1, 4, and 10.
-/

namespace Tile.Construction.Travel.TrvKey

inductive Mode where
  | D | T
  deriving DecidableEq, Repr

instance : Fintype Mode :=
  Fintype.ofEquiv Bool
    { toFun := fun
        | false => .D
        | true => .T
      invFun := fun
        | .D => false
        | .T => true
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro m; cases m <;> rfl }

inductive Key where
  | contD | contT
  | nextD | nextT
  | delayD | delayT
  | tdmD | tdmT
  | tdn0 | tdn1 | tdn3
  deriving DecidableEq, Repr

/-- Enumerate the eleven structural TRAVEL-v2 source key classes. -/
def keyFinEquiv : Fin 11 ≃ Key where
  toFun i := match i.val with
    | 0 => .contD
    | 1 => .contT
    | 2 => .nextD
    | 3 => .nextT
    | 4 => .delayD
    | 5 => .delayT
    | 6 => .tdmD
    | 7 => .tdmT
    | 8 => .tdn0
    | 9 => .tdn1
    | _ => .tdn3
  invFun
    | .contD => 0
    | .contT => 1
    | .nextD => 2
    | .nextT => 3
    | .delayD => 4
    | .delayT => 5
    | .tdmD => 6
    | .tdmT => 7
    | .tdn0 => 8
    | .tdn1 => 9
    | .tdn3 => 10
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro k; cases k <;> rfl

instance : Fintype Key := Fintype.ofEquiv (Fin 11) keyFinEquiv

inductive Receiver where
  | trv (mode : Mode)
  | delay (mode : Mode)
  | tdm (mode : Mode)
  | tdn (pass : Fin 12)
  deriving DecidableEq, Repr, Fintype

def keyName : Key → String
  | .contD => "TRVcD"
  | .contT => "TRVcT"
  | .nextD => "TRVnD"
  | .nextT => "TRVnT"
  | .delayD => "TRVdlyD"
  | .delayT => "TRVdlyT"
  | .tdmD => "TRVtdmD"
  | .tdmT => "TRVtdmT"
  | .tdn0 => "TRVtdn0"
  | .tdn1 => "TRVtdn1"
  | .tdn3 => "TRVtdn3"

def receiver : Key → Receiver
  | .contD => .trv .D
  | .contT => .trv .T
  | .nextD => .trv .D
  | .nextT => .trv .T
  | .delayD => .delay .D
  | .delayT => .delay .T
  | .tdmD => .tdm .D
  | .tdmT => .tdm .T
  | .tdn0 => .tdn ⟨0, by decide⟩
  | .tdn1 => .tdn ⟨3, by decide⟩
  | .tdn3 => .tdn ⟨9, by decide⟩

theorem keyName_injective : Function.Injective keyName := by
  intro a b h
  cases a <;> cases b <;> simp [keyName] at h ⊢

@[simp] theorem receiver_tdn0 :
    receiver .tdn0 = .tdn ⟨0, by decide⟩ := rfl

@[simp] theorem receiver_tdn1 :
    receiver .tdn1 = .tdn ⟨3, by decide⟩ := rfl

@[simp] theorem receiver_tdn3 :
    receiver .tdn3 = .tdn ⟨9, by decide⟩ := rfl

#print axioms keyName_injective
#print axioms receiver_tdn0
#print axioms receiver_tdn1
#print axioms receiver_tdn3

end Tile.Construction.Travel.TrvKey
