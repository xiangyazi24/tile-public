/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.CurveKit
import Tile.MW17.Lemmas.GrowsProduced
import Tile.MW17.Lemmas.SeedBelow
import Tile.MW17.Lemmas.Z3Zone
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F9: `PU` is finite (ANSWER-d8 §9.1 (H2), statement S16)

Every tile of an h-successful path is at height at most `h`: the first tile is adjacent to a
seed cell below `h`, heights change by at most one along the path, and only the last tile is
at height `h`.  So the tiles of such a path lie in a finite set, and a path has no repeated
tile, which leaves finitely many lists.
-/

namespace MW17.F9

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.Curve

universe u v

variable {Label : Type v} [DecidableEq Label]

/-- Heights along an h-successful path are at most `h`. -/
theorem height_le (S : System 2 Label) (m : ℕ+)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (hP : HSuccessful S m P) :
    ∀ i, i < P.length → ps P i 1 ≤ hHeight m := by
  obtain ⟨⟨hpath, -, -, ⟨q, t, hq, hint⟩, -⟩, hlast⟩ := hP
  intro i
  induction i with
  | zero =>
    intro _
    have hq' : S.seed q ≠ none := by
      intro h
      have h' : S.seedState.1 q = none := h
      rw [h'] at hq
      cases hq
    have h1 := hbelow q hq'
    have hn := (nbr_iff _ _).1 (nbr_of_interacts hint)
    have h2 : ps P 0 1 = (tl P 0).1 1 := rfl
    simp only at hn
    omega
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : ps P i 1 ≠ hHeight m := fun e => by
      have := (hlast i (by omega)).1 e
      omega
    have hn := (nbr_iff _ _).1 (nbr_of_isPath hpath hi)
    omega

/-- Lists without repetition over a finite set are finitely many. -/
theorem finite_nodup_lists {α : Type*} (F : Finset α) :
    {l : List α | l.Nodup ∧ ∀ a ∈ l, a ∈ F}.Finite := by
  classical
  have h : {l : List F | l.length ≤ F.card}.Finite := List.finite_length_le F F.card
  refine (h.image (List.map Subtype.val)).subset ?_
  rintro l ⟨hnd, hmem⟩
  refine ⟨l.attachWith (· ∈ F) hmem, ?_, ?_⟩
  · have hsub : l.toFinset ⊆ F := fun a ha => hmem a (List.mem_toFinset.1 ha)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hc
    simpa using hc
  · simp

/-- **S16.** `PU` is finite when every path growing from the seed stays in a set with finitely
many cells of height at most `h`. -/
theorem pu_finite (S : System 2 Label) (m : ℕ+) (Z : Set MW17.Pos)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfinZ : (Z ∩ {p | p 1 ≤ hHeight m}).Finite)
    (hZ : ∀ P : List (PTile Label), GrowsFrom S S.seedState P → ∀ a ∈ P, a.1 ∈ Z) :
    {P : List (PTile Label) | HSuccessful S m P}.Finite := by
  classical
  refine (finite_nodup_lists (hfinZ.toFinset ×ˢ S.tileSet)).subset ?_
  intro P hP
  have hP' : HSuccessful S m P := hP
  have hG := hP'.1
  refine ⟨?_, ?_⟩
  · refine List.pairwise_iff_getElem.2 ?_
    intro i j hi hj hij e
    have hi' : tl P i = P[i] := by simp [tl, hi]
    have hj' : tl P j = P[j] := by simp [tl, hj]
    have := hG.1.2 i j hi hj (by simp only [ps, hi', hj', e])
    omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have hi' : tl P i = P[i] := by simp [tl, hi]
    have hh := height_le S m hbelow hP' i hi
    simp only [ps, hi'] at hh
    simp only [Finset.mem_product, Set.Finite.mem_toFinset]
    exact ⟨⟨hZ P hG _ ha, hh⟩, hG.2.2.2.2 _ ha⟩

/-- The simulation zone has finitely many cells of height at most `h`. -/
theorem finite_zone (m : ℕ+) (N : ℕ) :
    (simulationZone m N ∩ {p | p 1 ≤ hHeight m}).Finite := by
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  have hbox := (Set.finite_Icc (-(m : ℤ)) (((N : ℤ) + 3) * m)).prod
    (Set.finite_Icc (-(m : ℤ)) (10 * (m : ℤ)))
  have hinj : Set.InjOn (fun p : MW17.Pos => (p 0, p 1))
      ((fun p : MW17.Pos => (p 0, p 1)) ⁻¹'
        (Set.Icc (-(m : ℤ)) (((N : ℤ) + 3) * m) ×ˢ Set.Icc (-(m : ℤ)) (10 * (m : ℤ)))) := by
    intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact pos_ext e.1 e.2
  refine (hbox.preimage hinj).subset ?_
  rintro p ⟨hz, hh⟩
  have h2 : ((N : ℤ) + 2) * m ≤ ((N : ℤ) + 3) * m := by nlinarith
  have h3 : (0 : ℤ) ≤ (N : ℤ) * m := by positivity
  have h4 : ((N : ℤ) + 3) * m = (N : ℤ) * m + 3 * m := by ring
  simp only [hHeight, Set.mem_setOf_eq] at hh
  simp only [simulationZone, Set.mem_setOf_eq] at hz
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  rcases hz with h | h | h <;> omega

/-- Finiteness of successful paths uses the shape facts, independently of the width threshold. -/
theorem pu_finite_instance_without_threshold (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    {P : List (PTile Label) | HSuccessful S m P}.Finite := by
  refine pu_finite S m (simulationZone m N) (MW17.SeedBelow.seed_lt_hHeight S N m hEP)
    (finite_zone m N) ?_
  intro P hP a ha
  obtain ⟨β, hβ, hβP⟩ := GrowsProduced.growsFrom_seed_producible S htemp hP
  apply hEP.zone_mem β hβ
  show β.1 a.1 ≠ none
  rw [hβP a ha]
  exact Option.some_ne_none _

/-- **S16 in the instance** (node F9, the `hfin` input of the combination theorem). -/
theorem pu_finite_instance (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    {P : List (PTile Label) | HSuccessful S m P}.Finite := by
  exact pu_finite_instance_without_threshold S htemp N m hEP

end MW17.F9
