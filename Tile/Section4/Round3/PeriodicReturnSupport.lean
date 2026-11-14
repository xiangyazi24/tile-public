/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Small production-constructor support facts for the actual Return family.
These discharge the source half of the aggregate-repair key comparison.
-/
module
public import Tile.Section4.Round3.PeriodicReturnSpelling
public import Mathlib.Tactic.SplitIfs

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralReturn

def TwoSupported {Label : Type} (t : PhysicalTile 3 Label) : Prop :=
  ∃ a b : Direction 3, ∀ e, e ≠ a → e ≠ b → t e = none

theorem tile2_twoSupported (a b : Direction 3) (ga gb : Port) :
    TwoSupported (tile2 a ga b gb) := by
  refine ⟨a, b, ?_⟩
  intro e ha hb
  simp only [tile2, if_neg ha, if_neg hb]

/-- Symbolic source-role cases, with no enumeration of the finite phase index. -/
theorem serial_twoSupported (r : Role) (hr : r ≠ .fork) : TwoSupported (typedFaces r) := by
  cases r with
  | entrance i =>
      simp only [typedFaces, entranceTile]
      split_ifs <;> exact tile2_twoSupported _ _ _ _
  | fork => exact (hr rfl).elim
  | middle i =>
      simp only [typedFaces, middleTile]
      split_ifs <;> exact tile2_twoSupported _ _ _ _
  | terminal i =>
      simp only [typedFaces, terminalTile]
      split_ifs <;> exact tile2_twoSupported _ _ _ _

theorem twoSupported_map {A B : Type} (t : PhysicalTile 3 A)
    (f : A → B) (σ : Direction 3 ≃ Direction 3) (ht : TwoSupported t) :
    TwoSupported (fun e => (t (σ e)).map f) := by
  obtain ⟨a, b, h⟩ := ht
  refine ⟨σ.symm a, σ.symm b, ?_⟩
  intro e ha hb
  have ha' : σ e ≠ a := by
    intro he
    apply ha
    simpa only [Equiv.symm_apply_apply] using congrArg σ.symm he
  have hb' : σ e ≠ b := by
    intro he
    apply hb
    simpa only [Equiv.symm_apply_apply] using congrArg σ.symm he
  change (t (σ e)).map f = none
  rw [h _ ha' hb']
  rfl

theorem even_serial_twoSupported (r : Role) (hr : r ≠ .fork) :
    TwoSupported (evenFaces r) :=
  twoSupported_map _ spellEven (Equiv.refl _) (serial_twoSupported r hr)

theorem odd_serial_twoSupported (r : Role) (hr : r ≠ .fork) :
    TwoSupported (faces r) :=
  twoSupported_map _ spell (Equiv.refl _) (serial_twoSupported r hr)

/-- The genuine three-face periodic fork is separated from old deletion keys
by its downward port, not by the serial two-face bound. -/
theorem even_fork_zm : evenFaces .fork zm = some (spellEven .forkIn) := rfl

theorem odd_fork_zm : faces .fork zm = some (spell .forkIn) := rfl

theorem twoSupported_ne_three {Label : Type} (t u : PhysicalTile 3 Label)
    (ht : TwoSupported t) (x y z : Direction 3)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : u x ≠ none) (hy : u y ≠ none) (hz : u z ≠ none) : t ≠ u := by
  intro heq
  subst u
  obtain ⟨a, b, h⟩ := ht
  have hmem : ∀ e, t e ≠ none → e = a ∨ e = b := by
    intro e he
    by_cases ha : e = a
    · exact Or.inl ha
    · right
      by_contra hb
      exact he (h e ha hb)
  rcases hmem x hx with hxa | hxb <;>
    rcases hmem y hy with hya | hyb <;>
    rcases hmem z hz with hza | hzb <;> simp_all

end Tile.Section4.Round3.PeriodicReturnFibres

#print axioms Tile.Section4.Round3.PeriodicReturnFibres.serial_twoSupported
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.twoSupported_map
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.even_serial_twoSupported
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.even_fork_zm
#print axioms Tile.Section4.Round3.PeriodicReturnFibres.twoSupported_ne_three
