/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.SpellFaithful2

/-!
# The four station codebooks of the TRAVEL and LIFT_1 controllers

`Tile.Construction.Passes.Delay.SpellFaithful2` carries four table facts as hypotheses of its
spelling-injectivity theorems (`trv_spellG_inj`, `spellG_inj`):

* `TrvNameCodebook`, `LiftNameCodebook`: the controller state names are distinct
  (column `name` of `Tile.Construction.Travel.TrvControl.rows`,
  `Tile.Construction.Passes.Lift.Lft1Control.rows`);
* `TrvFinalCodebook`, `LiftFinalCodebook`: a final key is carried by one state only
  (column `finalKey`).

Both are proved here from the installed rows by one linear pass each:

* a state name is coded by a structurally injective number (`trvCode`, `liftCode`); the
  checker `maskCheck` walks the list of codes once with a bit mask of the codes seen so far and
  fails on a repeated code.  Its soundness (`maskCheck_nodup`) is proved once, for every list;
* the final-key column is checked against the name column in one pass (`finalNameCheck`):
  a state with final key `k` has the name `final k`.  The final codebook then follows from the
  name codebook.

The two kernel runs are `trvMask_true`, `liftMask_true` (649 and 161 rows) and
`trvFinal_true`, `liftFinal_true`.  No stock, catalog or generated table is enumerated; no
witness data.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-! ## The bit-mask checker and its soundness -/

/-- One pass over a list of codes with a bit mask of the codes already seen. -/
def maskCheck : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: cs, m => !(m.testBit c) && maskCheck cs (m ||| 2 ^ c)

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

/-! ## TRAVEL -/

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)
open Tile.Construction.Travel.TrvKey (Key Mode)

/-- The index of a TRAVEL route key. -/
def keyIdx : Key → ℕ
  | .contD => 0 | .contT => 1 | .nextD => 2 | .nextT => 3 | .delayD => 4 | .delayT => 5
  | .tdmD => 6 | .tdmT => 7 | .tdn0 => 8 | .tdn1 => 9 | .tdn3 => 10

theorem keyIdx_injective : Function.Injective keyIdx := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [keyIdx] at h)

/-- The code of a TRAVEL state name (structurally injective). -/
def trvCode : StateName → ℕ
  | .final (.live k) => keyIdx k
  | .final .dormantBad => 11
  | .header .D => 12
  | .header .T => 13
  | .q n => n + 14

theorem keyIdx_lt (k : Key) : keyIdx k < 11 := by cases k <;> decide

theorem trvCode_injective : Function.Injective trvCode := by
  intro a b h
  rcases a with n | (_ | _) | (k | _) <;> rcases b with n' | (_ | _) | (k' | _) <;>
    simp only [trvCode] at h <;>
    first
    | rfl
    | (have := keyIdx_lt k; omega)
    | (have := keyIdx_lt k'; omega)
    | (have := keyIdx_lt k; have := keyIdx_lt k'; rw [keyIdx_injective h])
    | (congr 1; omega)
    | omega

/-- The linear TRAVEL name checker. -/
def trvMask : Bool :=
  maskCheck ((List.finRange 649).map (fun x => trvCode (stateName x))) 0

/-- The one kernel run of the TRAVEL name checker. -/
theorem trvMask_true : trvMask = true := by decide +kernel

/-- **`TrvNameCodebook`**: the 649 TRAVEL state names are distinct. -/
theorem trvName : Tile.Construction.Passes.Delay.SpellFaithful2.TrvNameCodebook :=
  injective_of_nodup stateName trvCode trvCode_injective (maskCheck_nodup trvMask_true)

/-- The linear TRAVEL final-key checker: a state with final key `k` is named `final k`. -/
def trvFinalCheck : Bool :=
  (List.finRange 649).all fun x =>
    match finalKey x with
    | some k => stateName x == .final k
    | none => true

/-- The one kernel run of the TRAVEL final-key checker. -/
theorem trvFinal_true : trvFinalCheck = true := by decide +kernel

theorem trv_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp trvFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`TrvFinalCodebook`**: a TRAVEL final key is carried by one state only. -/
theorem trvFinal : Tile.Construction.Passes.Delay.SpellFaithful2.TrvFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply trvName
  rw [trv_final_name x k hk, trv_final_name x' k (h ▸ hk)]

end Trv

/-! ## LIFT_1 -/

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

/-- The code of a LIFT_1 state name (structurally injective). -/
def liftCode : StateName → ℕ
  | .final .D => 0
  | .final .T => 1
  | .final .dormantBad => 2
  | .header => 3
  | .q n => n + 4

theorem liftCode_injective : Function.Injective liftCode := by
  intro a b h
  rcases a with n | _ | (_ | _ | _) <;> rcases b with n' | _ | (_ | _ | _) <;>
    simp only [liftCode] at h <;>
    first
    | rfl
    | (congr 1; omega)
    | omega

/-- The linear LIFT_1 name checker. -/
def liftMask : Bool :=
  maskCheck ((List.finRange 161).map (fun x => liftCode (stateName x))) 0

/-- The one kernel run of the LIFT_1 name checker. -/
theorem liftMask_true : liftMask = true := by decide +kernel

/-- **`LiftNameCodebook`**: the 161 LIFT_1 state names are distinct. -/
theorem liftName : Tile.Construction.Passes.Delay.SpellFaithful2.LiftNameCodebook :=
  injective_of_nodup stateName liftCode liftCode_injective (maskCheck_nodup liftMask_true)

/-- The linear LIFT_1 final-key checker: a state with final key `k` is named `final k`. -/
def liftFinalCheck : Bool :=
  (List.finRange 161).all fun x =>
    match finalKey x with
    | some k => stateName x == .final k
    | none => true

/-- The one kernel run of the LIFT_1 final-key checker. -/
theorem liftFinal_true : liftFinalCheck = true := by decide +kernel

theorem lift_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp liftFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`LiftFinalCodebook`**: a LIFT_1 final key is carried by one state only. -/
theorem liftFinal : Tile.Construction.Passes.Delay.SpellFaithful2.LiftFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply liftName
  rw [lift_final_name x k hk, lift_final_name x' k (h ▸ hk)]

end Lift

end Tile.Construction.Family.FStationCodebook

#print axioms Tile.Construction.Family.FStationCodebook.maskCheck_sound
#print axioms Tile.Construction.Family.FStationCodebook.trvName
#print axioms Tile.Construction.Family.FStationCodebook.trvFinal
#print axioms Tile.Construction.Family.FStationCodebook.liftName
#print axioms Tile.Construction.Family.FStationCodebook.liftFinal
