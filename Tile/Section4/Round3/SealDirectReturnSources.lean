/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact retained odd-seal direct-return receiver, from production constructors.
   Verification scope of Q6StructuralSealLN is recorded by the selected-prefix
   dependency receipt; omitted LN theorems are not used or certified here. -/
module
public import Tile.Section4.Round3.Q6StructuralSealLN

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Q6StructuralSealLN
open Tile.Checker.TreeStock (xp zp)

/-- Small geometry guard only: the retained cap suffix has a first source role. -/
def capRetainedNonempty : Bool := decide (0 < (points .cap).length - 14)

theorem capRetainedNonempty_true : capRetainedNonempty = true := by decide

theorem cap_retained_nonempty : 0 < (points .cap).length - 14 :=
  of_decide_eq_true capRetainedNonempty_true

def capZero : Fin ((points .cap).length - 14) := ⟨0, cap_retained_nonempty⟩

theorem cap_zero_original_index : (capIndex capZero).val = 14 := rfl

/-- The serial constructor cannot manufacture the replay-only direct port. -/
theorem serial_ne_directReturn (p : Phase) (i : Fin (points p).length)
    (d : Direction 3) : serialTile p i d ≠ some .directReturn := by
  intro h
  unfold serialTile at h
  split_ifs at h
  all_goals first
    | cases h
    | cases p <;> simp_all [firstPort, finalPort]

/-- Exact patched retained-cap source: unique role and unique physical face. -/
theorem typed_directReturn_source (r : Role) (d : Direction 3)
    (h : typedFaces r d = some .directReturn) :
    r = .cap capZero ∧ d = xp := by
  cases r with
  | cap i =>
      change capTile i d = _ at h
      unfold capTile at h
      by_cases hz : i.val = 0 ∧ d = zp
      · rw [if_pos hz] at h
        cases h
      · rw [if_neg hz] at h
        by_cases hx : i.val = 0 ∧ d = xp
        · have hi : i = capZero := Fin.ext hx.1
          exact ⟨congrArg Role.cap hi, hx.2⟩
        · rw [if_neg hx] at h
          exact False.elim (serial_ne_directReturn .cap (capIndex i) d h)
  | west i => exact False.elim (serial_ne_directReturn .west i d h)
  | head i => exact False.elim (serial_ne_directReturn .head i d h)
  | fork =>
      simp only [typedFaces, forkTile] at h
      split_ifs at h <;> cases h

theorem cap_zero_receives : typedFaces (.cap capZero) xp = some .directReturn := by
  simp only [typedFaces, capTile, capZero]
  decide

theorem typed_directReturn_iff (r : Role) (d : Direction 3) :
    typedFaces r d = some .directReturn ↔ r = .cap capZero ∧ d = xp := by
  constructor
  · exact typed_directReturn_source r d
  · rintro ⟨rfl, rfl⟩
    exact cap_zero_receives

end Tile.Section4.Round3.SealDirectReturn

#print axioms Tile.Section4.Round3.SealDirectReturn.cap_retained_nonempty
#print axioms Tile.Section4.Round3.SealDirectReturn.serial_ne_directReturn
#print axioms Tile.Section4.Round3.SealDirectReturn.typed_directReturn_source
#print axioms Tile.Section4.Round3.SealDirectReturn.typed_directReturn_iff

#print axioms Tile.Section4.Round3.SealDirectReturn.cap_zero_original_index
