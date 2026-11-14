/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationSelectOccurrence
public import Tile.Section4.Round3.R5SelectBondGraph

@[expose] public section


/-!
# Native input of every actual even SELECT station occurrence

The pre-existing fixed-shape path theorem is reused, not rerun. All new
list/direction reasoning is structural. No stock or option table is unfolded.
Head extras, odd stations and keyed supplements are outside this carrier.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect R5NativeSelectClassifier R5SelExhaustion
open R5SelectBondGraph R5StarOrientationSelectOccurrence

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
private theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

/-- Extract a consecutive pair from the pre-existing symbolic path fact. -/
theorem path_pair : ∀ l : List Slot, PathOK l = true →
    ∀ (j : Nat) (x y : Slot), l[j]? = some x → l[j + 1]? = some y →
      ∃ e : Direction 3, bonded x y e = true := by
  intro l
  induction l with
  | nil => intro _ j x y hx _; cases hx
  | cons a rest ih =>
      intro hp j x y hx hy
      cases rest with
      | nil =>
          cases j with
          | zero => simp at hy
          | succ j => simp at hx
      | cons b rest =>
          change ((dirs.any fun e => bonded a b e) && PathOK (b :: rest)) = true at hp
          simp only [Bool.and_eq_true] at hp
          cases j with
          | zero =>
              have hax : a = x := Option.some.inj hx
              have hby : b = y := Option.some.inj hy
              subst a
              subst b
              obtain ⟨e, _, he⟩ := List.any_eq_true.mp hp.1
              exact ⟨e, he⟩
          | succ j =>
              exact ih hp.2 j x y
                (by simpa using hx) (by simpa using hy)

/-- A bonded consecutive receiver has a nonblank face in the exact reverse
routeDirection, including aliases between symbolic source classes. -/
theorem bonded_receiver_input (x y : Slot) (e : Direction 3)
    (hb : bonded x y e = true) :
    y.2.1.face (routeDirection x.1 y.1).opposite ≠ none := by
  simp only [bonded, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hpos, hx⟩, hclass⟩ := hb
  have hd : routeDirection x.1 y.1 = e := by
    rw [hpos]
    exact routeDirection_nbr x.1 e
  rw [hd]
  intro hy
  cases hface : x.2.1.face e with
  | none => simp [hface] at hx
  | some ca => simp [hface, hy] at hclass

/-- The reverse source step returns to the preceding cell. -/
theorem bonded_receiver_position (x y : Slot) (e : Direction 3)
    (hb : bonded x y e = true) :
    nbr y.1 (routeDirection x.1 y.1).opposite = x.1 := by
  simp only [bonded, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hpos : y.1 = nbr x.1 e := hb.1.1
  rw [routeDirection_eq_of_nbr x.1 y.1 e hpos.symm, hpos]
  exact nbr_nbr_opposite x.1 e

/-- Four data constructors, without reducing any option list or source stock. -/
theorem tab_installed (k : Fin 4) :
    (tab k).base.data = installedData k false := by
  fin_cases k <;> rfl

/-- Every actual first occurrence receives the source launch label. -/
theorem source_input_zero {k : Fin 4} (o : EvenOccurrence k) (hj : o.index = 0) :
    o.sourceTile o.sourcePred = some (5, [o.row.s]) := by
  have h0 : ((tab k).base.data.slots o.row.b o.row.bp)[0]? = some o.slot := by
    simpa only [hj] using o.slot_at
  have hh := first_launch k o.row.b o.row.bp
  rw [← tab_installed k, h0] at hh
  have hface : o.slot.2.1.fzm = some (5, [Sel.s]) :=
    congrArg Prod.snd (Option.some.inj hh)
  rw [o.sourcePred_zero hj]
  change o.slot.2.1.fzm.map (fun f =>
    (f.1, f.2.map (evalSel (tab k).base.data.keyOf o.row))) = some (5, [o.row.s])
  rw [hface] <;> rfl

/-- Every positive-index actual occurrence has its preceding shape bond. -/
theorem preceding_bond {k : Fin 4} (o : EvenOccurrence k) (hj : o.index ≠ 0) :
    ∃ e : Direction 3, bonded o.previous o.slot e = true := by
  have hp := shape_path k o.row.b o.row.bp
  rw [← tab_installed k] at hp
  have hnext : ((tab k).base.data.slots o.row.b o.row.bp)[o.index - 1 + 1]? =
      some o.slot := by
    have hi : o.index - 1 + 1 = o.index := by omega
    simpa only [hi] using o.slot_at
  exact path_pair _ hp (o.index - 1) o.previous o.slot (o.previous_at hj) hnext

/-- The designated input neighbour of every noninitial actual occurrence
is exactly its preceding source cell. -/
theorem sourcePred_neighbour {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index ≠ 0) : nbr o.slot.1 o.sourcePred = o.previous.1 := by
  obtain ⟨e, he⟩ := preceding_bond o hj
  simpa only [Occurrence.sourcePred, if_neg hj] using
    bonded_receiver_position o.previous o.slot e he

/-- Every actual station occurrence has a nonblank designated native input.
The actual source row is arbitrary; only its indexed shape is used. -/
theorem source_input_nonblank {k : Fin 4} (o : EvenOccurrence k) :
    o.sourceTile o.sourcePred ≠ none := by
  by_cases hj : o.index = 0
  · rw [source_input_zero o hj]
    intro h
    cases h
  · obtain ⟨e, he⟩ := preceding_bond o hj
    have hkind := bonded_receiver_input o.previous o.slot e he
    have hpred : o.sourcePred = (routeDirection o.previous.1 o.slot.1).opposite := by
      simp only [Occurrence.sourcePred, if_neg hj]
    rw [← hpred] at hkind
    obtain ⟨ca, hca⟩ := Option.ne_none_iff_exists'.mp hkind
    change (o.slot.2.1.face o.sourcePred).map _ ≠ none
    rw [hca]
    intro h
    cases h

theorem source_input_exists {k : Fin 4} (o : EvenOccurrence k) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l :=
  Option.ne_none_iff_exists'.mp (source_input_nonblank o)

/-- Installed physical native input, with the existing renderer's exact label. -/
theorem input_exists {k : Fin 4} (o : EvenOccurrence k) :
    ∃ l : String, o.tile o.pred = some l := by
  obtain ⟨l, hl⟩ := source_input_exists o
  exact ⟨_, o.input_of_source l hl⟩

theorem input_nonblank {k : Fin 4} (o : EvenOccurrence k) :
    o.tile o.pred ≠ none := by
  obtain ⟨l, hl⟩ := input_exists o
  rw [hl]
  intro h
  cases h

end Tile.Section4.Round3.R5StarOrientationSelectInput

#print axioms Tile.Section4.Round3.R5StarOrientationSelectInput.source_input_nonblank
#print axioms Tile.Section4.Round3.R5StarOrientationSelectInput.input_exists
