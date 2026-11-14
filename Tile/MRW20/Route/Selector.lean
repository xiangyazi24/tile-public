/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.PositionPriority
import Mathlib.Data.Set.Finite.Basic

/-!
# Height-first route selector (MRW20 group W: X28-c)

PLAN v10 §5.11.2 row X28-c (second wave; signed by P and D).  Frozen text: F6-1 §1.5 and §2.3
(`≻_H`, the lexicographic product of terminal height with `ExtensionPriority`), P7-1 §4.

* `height a` — the second coordinate of the last position of `a` (`0` for the empty word, which
  no `PositionDomain` contains).
* `succH a b := height a < height b ∨ (height a = height b ∧ ExtensionPriority .positive a b)`.
* `succH_strictTotal` — irreflexive and transitive on all words, trichotomous on every
  `PositionDomain`.
* `exists_unique_succH_greatest` — every **finite nonempty** `PositionDomain` has a unique
  `succH`-greatest element.

The domain facts are inputs; no `nonPrefix` property of the family is assumed, and nothing is
claimed about candidate production or containment.

## Exported declarations

* `Tile.MRW20.Route.height`, `succH`, `IsSuccHGreatest`, `height_vertices`.
* `Tile.MRW20.Route.succH_irrefl`, `succH_trans`, `succH_trichotomous`, `succH_strictTotal`.
* `Tile.MRW20.Route.exists_unique_succH_greatest` — **X28-c**.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry ATAM.Paths

/-- **X28-c (height).**  The second coordinate of the last position of `a` (`0` if `a` is empty). -/
def height (a : List (Position 2)) : ℤ :=
  (a.getLast?.map fun p => p 1).getD 0

/-- `height` of the vertex list of a lattice path is the second coordinate of `P.last`. -/
theorem height_vertices (P : LatticePath 2) : height P.vertices = P.last 1 := by
  unfold height LatticePath.last
  rw [List.getLast?_eq_getLast_of_ne_nil P.ne_nil]
  rfl

/-- **X28-c (height-first order).**  `b` is higher than `a`, or at equal height `b` beats `a` in
`ExtensionPriority .positive`. -/
def succH (a b : List (Position 2)) : Prop :=
  height a < height b ∨ (height a = height b ∧ ExtensionPriority .positive a b)

/-- `succH` is irreflexive on all words. -/
theorem succH_irrefl (a : List (Position 2)) : ¬succH a a := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact extensionPriority_irrefl .positive a h

/-- `succH` is transitive on all words. -/
theorem succH_trans {a b c : List (Position 2)} (h1 : succH a b) (h2 : succH b c) :
    succH a c := by
  rcases h1 with h1 | ⟨e1, p1⟩ <;> rcases h2 with h2 | ⟨e2, p2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, extensionPriority_trans p1 p2⟩

/-- `succH` is trichotomous on every `PositionDomain`. -/
theorem succH_trichotomous {F : Set (List (Position 2))} (hF : PositionDomain F)
    {a b : List (Position 2)} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    succH a b ∨ succH b a := by
  rcases lt_trichotomy (height a) (height b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases extensionPriority_trichotomous .positive hF ha hb hab with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- **X28-c (strict total).**  `succH` is irreflexive and transitive on all words and
trichotomous on every `PositionDomain`. -/
theorem succH_strictTotal {F : Set (List (Position 2))} (hF : PositionDomain F) :
    (∀ a, ¬succH a a) ∧ (∀ a b c, succH a b → succH b c → succH a c) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → succH a b ∨ succH b a) :=
  ⟨succH_irrefl, fun _ _ _ => succH_trans, fun _ ha _ hb hab => succH_trichotomous hF ha hb hab⟩

/-- `q` is the `succH`-greatest element of `F`. -/
def IsSuccHGreatest (F : Set (List (Position 2))) (q : List (Position 2)) : Prop :=
  q ∈ F ∧ ∀ b ∈ F, b ≠ q → succH b q

/-- Existence of a greatest element of a finite nonempty set under a transitive relation that
is total on the set. -/
private theorem exists_greatest_finset {α : Type*} (r : α → α → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c) (s : Finset α)
    (htot : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a) :
    s.Nonempty → ∃ q ∈ s, ∀ b ∈ s, b ≠ q → r b q := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h (by simp)
  | insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨q, hq, hmax⟩ := ih (fun x hx y hy => htot x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy)) hs
      have haq : a ≠ q := fun h => ha (h ▸ hq)
      rcases htot a (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq) haq with h | h
      · refine ⟨q, Finset.mem_insert_of_mem hq, fun b hb hbq => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact h
        · exact hmax b hb hbq
      · refine ⟨a, Finset.mem_insert_self _ _, fun b hb hba => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact absurd rfl hba
        · by_cases hbq : b = q
          · exact hbq ▸ h
          · exact htrans _ _ _ (hmax b hb hbq) h
    · refine ⟨a, Finset.mem_insert_self _ _, fun b hb hba => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact absurd rfl hba
      · exact absurd ⟨b, hb⟩ hs

/-- **X28-c (unique maximum).**  A finite nonempty `PositionDomain` has a unique
`succH`-greatest element `q*`. -/
theorem exists_unique_succH_greatest {F : Set (List (Position 2))} (hF : PositionDomain F)
    (hfin : F.Finite) (hne : F.Nonempty) : ∃! q, IsSuccHGreatest F q := by
  classical
  obtain ⟨q, hq, hmax⟩ := exists_greatest_finset succH (fun _ _ _ => succH_trans) hfin.toFinset
    (fun a ha b hb hab => succH_trichotomous hF (hfin.mem_toFinset.mp ha)
      (hfin.mem_toFinset.mp hb) hab)
    (by obtain ⟨x, hx⟩ := hne; exact ⟨x, hfin.mem_toFinset.mpr hx⟩)
  refine ⟨q, ⟨hfin.mem_toFinset.mp hq, fun b hb hbq =>
    hmax b (hfin.mem_toFinset.mpr hb) hbq⟩, ?_⟩
  rintro q' ⟨hq', hmax'⟩
  by_contra hne'
  have h1 : succH q' q := hmax q' (hfin.mem_toFinset.mpr hq') hne'
  have h2 : succH q q' := hmax' q (hfin.mem_toFinset.mp hq) (Ne.symm hne')
  exact succH_irrefl _ (succH_trans h1 h2)

end Route
end MRW20
end Tile
