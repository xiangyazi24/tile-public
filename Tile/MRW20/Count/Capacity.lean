/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# MRW20 counting: capacity interfaces

MRW20 PLAN v10 §5.11.1 rows **B13–B17** (module A5 `MRW20/Count/Capacity`), frozen texts
P6-1 rows M4.1–M4.5 (`plans/mrw20/rounds/r06-pro-P6-1.md` §5, proofs §5.2), signed by P
(P10-1:118–122) and D (r10-dot:132–134).  These are statements about supplied finite data;
the geometric producers (class assignments, height injectivity, zero-width orientation,
exceptional-column budget) belong to later MRW20 modules and are not assumed here.

* **B13** (`card_orientedClasses_le`): `#L ≤ t`, `A ⊆ Bool × L` ⇒ `#A ≤ 2t`.
* **B14** (`card_le_sum_heightCapacity`): `x ↦ (cls x, height x)` injective and
  `height x ≤ H (cls x)` ⇒ `#X ≤ ∑ c, (H c + 1)` (height zero has capacity one).
* **B15** (`card_signature`, `signature_collision`): the signature type
  `{(ℓ, o, w) : L × Bool × ℕ // w ≤ W ∧ (w = 0 → o = o₀)}` has exactly `#L·(2W+1) ≤ t(2W+1)`
  members, and a map from a larger finite type identifies two distinct members.  The
  equality is P's optional strengthening (§5.11.1 B15); the upper bound and the collision
  are the signed contract.
* **B16** (`inclusive_hole_bound`): `a ≤ b`, `E ⊆ Icc a b`, `#E ≤ s`, an injection of
  `Icc a b \ E` into `{(c, n) : n ≤ H c}` ⇒ `b + 1 ≤ a + s + ∑ c, (H c + 1)`.
* **B17** (`halfOpen_firstOccurrence_bound`): the same with `Ico a x` and `H : Fin c → ℕ`,
  concluding `x ≤ a + s + ∑ d, (H d + 1)`; `x = a` and `c = 0` included.  The interval is
  half-open (`Icc a (x-1)` would differ at `a = x = 0`).
-/

namespace Tile
namespace MRW20

open Finset

/-- The dependent height-capacity target `{(c, n) : n ≤ H c}` over a finite class type. -/
abbrev HeightSlot {C : Type*} (H : C → ℕ) := Σ c : C, Fin (H c + 1)

theorem card_heightSlot {C : Type*} [Fintype C] (H : C → ℕ) :
    Fintype.card (HeightSlot H) = ∑ c, (H c + 1) := by
  simp [HeightSlot, Fintype.card_sigma]

/-- **B13.** A set of oriented classes over at most `t` labels has at most `2t` members. -/
theorem card_orientedClasses_le {L : Type*} [Fintype L] [DecidableEq L] (t : ℕ)
    (hL : Fintype.card L ≤ t) (A : Finset (Bool × L)) : A.card ≤ 2 * t := by
  calc A.card ≤ (univ : Finset (Bool × L)).card := card_le_univ A
    _ = 2 * Fintype.card L := by simp [Fintype.card_prod]
    _ ≤ 2 * t := by omega

/-- **B14.** Height capacity: if `x ↦ (cls x, height x)` is injective and every height is
at most its class bound, then `#X ≤ ∑ c, (H c + 1)`. -/
theorem card_le_sum_heightCapacity {X C : Type*} [Fintype X] [Fintype C]
    (cls : X → C) (height : X → ℕ) (H : C → ℕ)
    (hinj : Function.Injective fun x => (cls x, height x))
    (hle : ∀ x, height x ≤ H (cls x)) :
    Fintype.card X ≤ ∑ c, (H c + 1) := by
  rw [← card_heightSlot H]
  refine Fintype.card_le_of_injective (fun x => ⟨cls x, ⟨height x, by have := hle x; omega⟩⟩) ?_
  intro x y hxy
  apply hinj
  have h1 := congrArg Sigma.fst hxy
  have h2 := congrArg (fun z : HeightSlot H => (z.2 : ℕ)) hxy
  exact Prod.ext h1 h2

/-- The width/orientation signature type of B15: label, orientation, width `≤ W`, with the
designated orientation `o₀` forced at width zero. -/
def Signature (L : Type*) (W : ℕ) (o₀ : Bool) :=
  {p : L × Bool × ℕ // p.2.2 ≤ W ∧ (p.2.2 = 0 → p.2.1 = o₀)}

/-- Per label: the pairs `(o, w)` with `w ≤ W` and `w = 0 → o = o₀`, as a finset. -/
def orientWidth (W : ℕ) (o₀ : Bool) : Finset (Bool × ℕ) :=
  ((univ : Finset Bool) ×ˢ range (W + 1)).filter fun p => p.2 = 0 → p.1 = o₀

theorem mem_orientWidth {W : ℕ} {o₀ : Bool} {p : Bool × ℕ} :
    p ∈ orientWidth W o₀ ↔ p.2 ≤ W ∧ (p.2 = 0 → p.1 = o₀) := by
  simp [orientWidth, Nat.lt_succ_iff]

theorem orientWidth_eq (W : ℕ) (o₀ : Bool) :
    orientWidth W o₀ = insert (o₀, 0) ((univ : Finset Bool) ×ˢ Icc 1 W) := by
  ext ⟨o, w⟩
  rw [mem_orientWidth, mem_insert, mem_product, mem_Icc]
  simp only [mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hw, ho⟩
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · exact Or.inl ⟨ho rfl, rfl⟩
    · exact Or.inr ⟨hpos, hw⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
    · exact ⟨Nat.zero_le _, fun _ => rfl⟩
    · exact ⟨h2, fun h => by omega⟩

theorem card_orientWidth (W : ℕ) (o₀ : Bool) : (orientWidth W o₀).card = 2 * W + 1 := by
  rw [orientWidth_eq, card_insert_of_notMem, card_product, Nat.card_Icc]
  · simp
  · simp

/-- The signature type is a label together with a member of `orientWidth`. -/
def signatureEquiv (L : Type*) (W : ℕ) (o₀ : Bool) :
    Signature L W o₀ ≃ L × {q : Bool × ℕ // q ∈ orientWidth W o₀} where
  toFun p := (p.1.1, ⟨p.1.2, mem_orientWidth.2 p.2⟩)
  invFun q := ⟨(q.1, q.2.1), mem_orientWidth.1 q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (L : Type*) [Fintype L] (W : ℕ) (o₀ : Bool) :
    Fintype (Signature L W o₀) :=
  Fintype.ofEquiv _ (signatureEquiv L W o₀).symm

/-- **B15** (count).  `#Σ = #L·(2W+1) ≤ t(2W+1)`. -/
theorem card_signature {L : Type*} [Fintype L] (t W : ℕ) (hL : Fintype.card L ≤ t)
    (o₀ : Bool) :
    Fintype.card (Signature L W o₀) = Fintype.card L * (2 * W + 1) ∧
      Fintype.card (Signature L W o₀) ≤ t * (2 * W + 1) := by
  have hc : Fintype.card (Signature L W o₀) = Fintype.card L * (2 * W + 1) := by
    rw [Fintype.card_congr (signatureEquiv L W o₀), Fintype.card_prod, Fintype.card_coe,
      card_orientWidth]
  exact ⟨hc, hc ▸ Nat.mul_le_mul_right _ hL⟩

/-- **B15** (collision).  A map from a finite type with more than `t(2W+1)` members into
the signature type identifies two distinct members. -/
theorem signature_collision {L X : Type*} [Fintype L] [Fintype X] (t W : ℕ)
    (hL : Fintype.card L ≤ t) (o₀ : Bool) (f : X → Signature L W o₀)
    (hX : t * (2 * W + 1) < Fintype.card X) : ∃ x y, x ≠ y ∧ f x = f y := by
  have h := (card_signature t W hL o₀).2
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by omega)
  exact ⟨x, y, hne, hxy⟩

/-- **B16** (inclusive hole accounting). -/
theorem inclusive_hole_bound {C : Type*} [Fintype C] (a b s : ℕ) (hab : a ≤ b)
    (E : Finset ℕ) (hE : E ⊆ Icc a b) (hs : E.card ≤ s) (H : C → ℕ)
    (f : ↥(Icc a b \ E) → HeightSlot H) (hf : Function.Injective f) :
    b + 1 ≤ a + s + ∑ c, (H c + 1) := by
  have h1 : (Icc a b \ E).card ≤ ∑ c, (H c + 1) := by
    rw [← card_heightSlot H, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective f hf
  have h2 := card_sdiff_add_card_eq_card hE
  rw [Nat.card_Icc] at h2
  omega

/-- **B17** (half-open first-occurrence accounting), including `x = a` and `c = 0`. -/
theorem halfOpen_firstOccurrence_bound (a x c s : ℕ) (hax : a ≤ x)
    (E : Finset ℕ) (hE : E ⊆ Ico a x) (hs : E.card ≤ s) (H : Fin c → ℕ)
    (f : ↥(Ico a x \ E) → HeightSlot H) (hf : Function.Injective f) :
    x ≤ a + s + ∑ d, (H d + 1) := by
  have h1 : (Ico a x \ E).card ≤ ∑ d, (H d + 1) := by
    rw [← card_heightSlot H, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective f hf
  have h2 := card_sdiff_add_card_eq_card hE
  rw [Nat.card_Ico] at h2
  omega

/-! ## Non-vacuity -/

/-- B13 at `L = Bool`, `t = 2`, `A = univ`: the bound `4` is attained. -/
example : (univ : Finset (Bool × Bool)).card ≤ 2 * 2 :=
  card_orientedClasses_le 2 (by simp) univ

/-- B14 with three points in two classes of heights `{0,1}` and `{0}`: capacity `2 + 1`. -/
example : Fintype.card (Fin 3) ≤ ∑ c : Bool, ((fun c : Bool => if c then 1 else 0) c + 1) :=
  card_le_sum_heightCapacity (fun i : Fin 3 => decide (i.val < 2)) (fun i : Fin 3 => i.val % 2)
    (fun c : Bool => if c then 1 else 0) (by decide) (by decide)

/-- B15 at `W = 0`: one signature per label (the designated orientation only). -/
example : Fintype.card (Signature Bool 0 true) = 2 := by
  simpa using (card_signature (L := Bool) 2 0 (by simp) true).1

/-- B15 collision: five widths-≤-1 signatures over one label cannot be distinct (`1·3 < 4`). -/
example (f : Fin 4 → Signature Unit 1 false) : ∃ x y, x ≠ y ∧ f x = f y :=
  signature_collision 1 1 (by simp) false f (by simp)

/-- The map used by the B16 example: `{0, 2} → {(★, 0), (★, 1)}`, `u ↦ u / 2`. -/
def holeMap (u : ↥(Icc 0 2 \ ({1} : Finset ℕ))) : HeightSlot (fun _ : Unit => 1) :=
  ⟨(), ⟨u.1 / 2, by
    have hu := u.2; simp only [mem_sdiff, mem_Icc, mem_singleton] at hu; show u.1 / 2 < 2; omega⟩⟩

theorem holeMap_injective : Function.Injective holeMap := by
  intro u v h
  have h2 := congrArg (fun z : HeightSlot (fun _ : Unit => 1) => (z.2 : ℕ)) h
  simp only [holeMap] at h2
  have hu := u.2; have hv := v.2
  simp only [mem_sdiff, mem_Icc, mem_singleton] at hu hv
  apply Subtype.ext
  omega

/-- B16 with one exceptional column: `Icc 0 2 = {0, 1, 2}`, `E = {1}`, one class of
capacity two; the bound `3 ≤ 0 + 1 + 2` is attained. -/
example : 2 + 1 ≤ 0 + 1 + ∑ _c : Unit, ((fun _ : Unit => 1) _c + 1) :=
  inclusive_hole_bound 0 2 1 (by norm_num) {1} (by decide) (by simp) _ holeMap
    holeMap_injective

/-- B17 at the empty boundary `a = x = 0`, `c = 0`. -/
example (f : ↥(Ico 0 0 \ (∅ : Finset ℕ)) → HeightSlot (fun d : Fin 0 => d.val)) :
    0 ≤ 0 + 0 + ∑ d : Fin 0, ((fun d : Fin 0 => d.val) d + 1) :=
  halfOpen_firstOccurrence_bound 0 0 0 0 le_rfl ∅ (by simp) (by simp) _ f
    (by intro u; exact absurd u.2 (by simp))

end MRW20
end Tile
