/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Priority
import Tile.Geometry.LatticePath

/-!
# Positional, prefix-inclusive priority (MRW20 group W: X28-a, X28-b)

PLAN v10 §5.11.2 rows X28-a and X28-b (second wave; signed by P and D).  Frozen text: F6-1
§1.5 and §2 (proof G2 / X28), P7-1 (second-party audit).

* **X28-a.**  `toTyped` embeds a list of positions into `TypedWord 2 Unit`; `unitRank` is the
  rank on the one-element tile type (inventory `univ`, rank `0`);
  `PositionPriority ε a b := TypedPriority ε unitRank (toTyped a) (toTyped b)`.  The rank
  clause of `NodeBeats` reads `0 < 0` and never fires, so `PositionPriority` is exactly the turn
  comparison at the first difference (`positionPriority_iff`).
* **X28-b.**  `ExtensionPriority ε a b := PositionPriority ε a b ∨ (a <+: b ∧ a ≠ b)`: a strict
  extension beats its strict prefix.  `PositionDomain F` collects the facts a family of
  position words needs for trichotomy.  `ExtensionPriority` is irreflexive and transitive on
  **all** words and trichotomous on every `PositionDomain`
  (`extensionPriority_strictTotal`); `PositionDomain.of_latticePaths` is the adapter from
  `LatticePath 2` (it keeps the length-`≥ 2` premise: equal `take 2` alone does not give it).

No second priority order is built: everything is transferred from `Priority.lean` through the
embedding (`map_take`, `getElem?_map`, injectivity of `p ↦ (p, ())`).  `Priority.lean` is not
changed.

## Exported declarations

* `Tile.ATAM.Paths.toTyped`, `unitRank`, `PositionPriority` — X28-a.
* `Tile.ATAM.Paths.positionPriority_iff` — **X28-a**, the first-difference characterization.
* `Tile.ATAM.Paths.positionPriority_irrefl`, `positionPriority_trans`,
  `positionPriority_take_locality`, `PositionPriority.not_isPrefix`,
  `positionPriority_total` — facts T1–T4 of F6-1 §2.3 on position words.
* `Tile.ATAM.Paths.ExtensionPriority`, `PositionDomain`, `PositionDomain.of_latticePaths`.
* `Tile.ATAM.Paths.extensionPriority_irrefl`, `extensionPriority_trans`,
  `extensionPriority_trichotomous`, `extensionPriority_strictTotal` — **X28-b**.
* Non-vacuity: `Tile.ATAM.Paths.PositionPriorityExample.example_positionPriority` (X28-a),
  `example_extensionPriority` (X28-b).
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry Geometry.Planar

/-! ### X28-a: the unit embedding -/

/-- **X28-a (unit embedding).**  A list of positions as a typed word over the one-element port
state `Unit`: every position carries the unique tile type `fun _ => ()`. -/
def toTyped (a : List (Position 2)) : TypedWord 2 Unit :=
  a.map (fun p => (p, fun _ => ()))

/-- **X28-a (unit rank).**  The rank on `TileType 2 Unit` (a one-element type): inventory
`univ`, rank `0`. -/
def unitRank : TileRank Unit where
  inventory := Set.univ
  rank _ := 0
  injOn := by
    intro s _ t _ _
    funext e
    rfl

/-- **X28-a (position priority).**  `b` has strictly more `ε`-priority than `a`, as the unit-typed
embedding of the typed priority of `Paths/Priority`. -/
def PositionPriority (ε : AxisSign) (a b : List (Position 2)) : Prop :=
  TypedPriority ε unitRank (toTyped a) (toTyped b)

theorem toTyped_injective : Function.Injective toTyped := by
  apply List.map_injective_iff.mpr
  intro p q h
  exact congrArg Prod.fst h

@[simp] theorem toTyped_length (a : List (Position 2)) : (toTyped a).length = a.length := by
  simp [toTyped]

theorem toTyped_take (a : List (Position 2)) (k : ℕ) :
    (toTyped a).take k = toTyped (a.take k) := by
  simp [toTyped, List.map_take]

theorem toTyped_getElem? (a : List (Position 2)) (k : ℕ) :
    (toTyped a)[k]? = (a[k]?).map (fun p => (p, fun _ => ())) := by
  simp [toTyped]

theorem toTyped_take_eq_iff {a b : List (Position 2)} {k : ℕ} :
    (toTyped a).take k = (toTyped b).take k ↔ a.take k = b.take k := by
  rw [toTyped_take, toTyped_take]
  exact toTyped_injective.eq_iff

theorem toTyped_getElem?_ne {a b : List (Position 2)} {k : ℕ} (h : a[k]? ≠ b[k]?) :
    (toTyped a)[k]? ≠ (toTyped b)[k]? := by
  rw [toTyped_getElem?, toTyped_getElem?]
  intro h'
  apply h
  have hinj : Function.Injective (fun p : Position 2 => (p, fun _ : Direction 2 => ())) := by
    intro p q hpq
    exact congrArg Prod.fst hpq
  exact Option.map_injective hinj h'

/-- **X28-a (first-difference characterization).**  `PositionPriority ε a b` holds iff for some
`k ≥ 2` the words agree before `k`, both have a position at `k`, and after the common incoming
edge `a[k-2] → a[k-1]` the continuation to `b[k]` beats the one to `a[k]` (`TurnBeats`).  No
tile-type tie-break exists on the unit embedding. -/
theorem positionPriority_iff (ε : AxisSign) (a b : List (Position 2)) :
    PositionPriority ε a b ↔
      ∃ k, 2 ≤ k ∧ a.take k = b.take k ∧ ∃ u x p q,
        a[k - 2]? = some u ∧ a[k - 1]? = some x ∧ a[k]? = some p ∧ b[k]? = some q ∧
          TurnBeats ε u x p q := by
  constructor
  · rintro ⟨k, htake, A, B, hA, hB, hnb⟩
    rw [toTyped_getElem?] at hA hB
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hA
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hB
    rcases hnb with ⟨u', x', he, hturn⟩ | ⟨-, hr⟩
    · have hk : 2 ≤ k := by
        by_contra hk
        simp [incomingEdge, hk] at he
      simp only [incomingEdge, if_pos hk, toTyped_getElem?] at he
      cases h1 : a[k - 2]? with
      | none => simp [h1] at he
      | some u0 =>
        cases h2 : a[k - 1]? with
        | none => simp [h1, h2] at he
        | some x0 =>
          simp [h1, h2] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨k, hk, toTyped_take_eq_iff.mp htake, u0, x0, p, q, h1, h2, hp, hq, hturn⟩
    · exact absurd hr (by simp [unitRank])
  · rintro ⟨k, hk, htake, u, x, p, q, hu, hx, hp, hq, hturn⟩
    refine ⟨k, toTyped_take_eq_iff.mpr htake, (p, fun _ => ()), (q, fun _ => ()),
      by simp [toTyped_getElem?, hp], by simp [toTyped_getElem?, hq], Or.inl ⟨u, x, ?_, hturn⟩⟩
    simp [incomingEdge, hk, toTyped_getElem?, hu, hx]

/-- At a first difference of a position priority the two positions are defined and distinct. -/
theorem PositionPriority.exists_firstDiff {ε : AxisSign} {a b : List (Position 2)}
    (h : PositionPriority ε a b) :
    ∃ k, a.take k = b.take k ∧ ∃ p q, a[k]? = some p ∧ b[k]? = some q ∧ p ≠ q := by
  obtain ⟨k, -, htake, u, x, p, q, -, -, hp, hq, hturn⟩ := (positionPriority_iff ε a b).mp h
  exact ⟨k, htake, p, q, hp, hq, hturn.ne⟩

/-! ### T1–T4 on position words -/

/-- **T1.**  Irreflexive on all words. -/
theorem positionPriority_irrefl (ε : AxisSign) (a : List (Position 2)) :
    ¬PositionPriority ε a a :=
  fun ⟨k, h⟩ => PriorityAt.irrefl k _ h

/-- **T1.**  Transitive on all words. -/
theorem positionPriority_trans {ε : AxisSign} {a b c : List (Position 2)}
    (h1 : PositionPriority ε a b) (h2 : PositionPriority ε b c) : PositionPriority ε a c :=
  typedPriority_trans h1 h2

/-- **T3 (locality).**  If `a, b` first differ at `k` and `a', b'` agree with them through
index `k`, the comparisons agree. -/
theorem positionPriority_take_locality {ε : AxisSign} {k : ℕ} {a a' b b' : List (Position 2)}
    (htake : a.take k = b.take k) (hdiff : a[k]? ≠ b[k]?)
    (ha : a.take (k + 1) = a'.take (k + 1)) (hb : b.take (k + 1) = b'.take (k + 1)) :
    PositionPriority ε a b ↔ PositionPriority ε a' b' := by
  refine typedPriority_take_locality (toTyped_take_eq_iff.mpr htake) (toTyped_getElem?_ne hdiff)
    (toTyped_take_eq_iff.mpr ha) (toTyped_take_eq_iff.mpr hb)

/-- **T2.**  A position priority excludes a prefix relation in either direction. -/
theorem PositionPriority.not_isPrefix {ε : AxisSign} {a b : List (Position 2)}
    (h : PositionPriority ε a b) : ¬a <+: b ∧ ¬b <+: a := by
  obtain ⟨k, -, p, q, hp, hq, hne⟩ := h.exists_firstDiff
  constructor
  · intro hab
    obtain ⟨t, rfl⟩ := hab
    have hk : k < a.length := (List.getElem?_eq_some_iff.mp hp).1
    rw [List.getElem?_append_left hk, hp] at hq
    exact hne (Option.some.inj hq)
  · intro hba
    obtain ⟨t, rfl⟩ := hba
    have hk : k < b.length := (List.getElem?_eq_some_iff.mp hq).1
    rw [List.getElem?_append_left hk, hq] at hp
    exact hne (Option.some.inj hp).symm

/-- **X28-b.**  The structural facts a family of position words needs for trichotomy: every word
has length `≥ 2`, distinct positions and grid-adjacent consecutive positions, and all words share
their first two positions.  No `nonPrefix` and no finiteness. -/
structure PositionDomain (F : Set (List (Position 2))) : Prop where
  two_le : ∀ a ∈ F, 2 ≤ a.length
  nodup : ∀ a ∈ F, a.Nodup
  chain : ∀ a ∈ F, a.IsChain Adjacent
  firstTwo : ∀ a ∈ F, ∀ b ∈ F, a.take 2 = b.take 2

/-- **T4.**  Two members of a `PositionDomain`, neither a prefix of the other, are comparable
by `PositionPriority` (the auxiliary two-element family is an ORD1 `PriorityDomain`). -/
theorem positionPriority_total (ε : AxisSign) {F : Set (List (Position 2))}
    (hF : PositionDomain F) {a b : List (Position 2)} (ha : a ∈ F) (hb : b ∈ F)
    (hab : ¬a <+: b) (hba : ¬b <+: a) :
    PositionPriority ε a b ∨ PositionPriority ε b a := by
  have hmap : ∀ c : List (Position 2), (toTyped c).map Prod.fst = c := by
    intro c
    simp [toTyped, Function.comp_def]
  have hdom : PriorityDomain unitRank ({toTyped a, toTyped b} : Set (TypedWord 2 Unit)) := by
    have mem : ∀ A ∈ ({toTyped a, toTyped b} : Set (TypedWord 2 Unit)),
        ∃ c ∈ F, A = toTyped c := by
      intro A hA
      rcases hA with rfl | hA
      · exact ⟨a, ha, rfl⟩
      · rw [Set.mem_singleton_iff] at hA
        exact ⟨b, hb, hA⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := mem A hA
      simpa using hF.two_le c hc
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := mem A hA
      rw [hmap]
      exact hF.nodup c hc
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := mem A hA
      unfold toTyped
      rw [List.isChain_map]
      exact hF.chain c hc
    · intro A _ n _
      exact Set.mem_univ _
    · intro A hA B hB
      obtain ⟨c, hc, rfl⟩ := mem A hA
      obtain ⟨d, hd, rfl⟩ := mem B hB
      rw [hmap, hmap]
      exact hF.firstTwo c hc d hd
    · intro A hA B hB hAB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · rfl
      · exfalso
        rw [Set.mem_singleton_iff] at hB
        subst hB
        have := hAB.map Prod.fst
        rw [hmap, hmap] at this
        exact hab this
      · exfalso
        rw [Set.mem_singleton_iff] at hA
        subst hA
        have := hAB.map Prod.fst
        rw [hmap, hmap] at this
        exact hba this
      · rw [Set.mem_singleton_iff] at hA hB
        rw [hA, hB]
  have := (typedPriority_strictTotal ε unitRank hdom).2.2 (toTyped a) (Or.inl rfl) (toTyped b)
    (Or.inr rfl)
  by_cases hne : a = b
  · subst hne
    exact absurd (List.prefix_refl a) hab
  · exact this (fun h => hne (toTyped_injective h))

/-! ### X28-b: the extension priority -/

/-- **X28-b (extension priority).**  `b` beats `a` if `b` beats `a` at a first difference, or `a`
is a strict prefix of `b` (a strict extension beats its strict prefix). -/
def ExtensionPriority (ε : AxisSign) (a b : List (Position 2)) : Prop :=
  PositionPriority ε a b ∨ (a <+: b ∧ a ≠ b)

private theorem take_eq_of_isPrefix {b c : List (Position 2)} (h : b <+: c) {n : ℕ}
    (hn : n ≤ b.length) : b.take n = c.take n := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hn]

private theorem lt_length_of_properPrefix {a b : List (Position 2)} (h : a <+: b) (hne : a ≠ b) :
    a.length < b.length :=
  lt_of_le_of_ne h.length_le (fun hl => hne (h.eq_of_length hl))

/-- **X28-b.**  `ExtensionPriority` is irreflexive on all words. -/
theorem extensionPriority_irrefl (ε : AxisSign) (a : List (Position 2)) :
    ¬ExtensionPriority ε a a := by
  rintro (h | ⟨-, h⟩)
  · exact positionPriority_irrefl ε a h
  · exact h rfl

/-- **X28-b.**  `ExtensionPriority` is transitive on all words (the four cases of F6-1 §2.3). -/
theorem extensionPriority_trans {ε : AxisSign} {a b c : List (Position 2)}
    (h1 : ExtensionPriority ε a b) (h2 : ExtensionPriority ε b c) :
    ExtensionPriority ε a c := by
  rcases h1 with h1 | ⟨hab, hne1⟩ <;> rcases h2 with h2 | ⟨hbc, hne2⟩
  · -- turn, turn
    exact Or.inl (positionPriority_trans h1 h2)
  · -- turn, extension: the first difference lies strictly inside `b`
    left
    obtain ⟨k, htake, p, q, hp, hq, hpq⟩ := h1.exists_firstDiff
    have hk : k < b.length := (List.getElem?_eq_some_iff.mp hq).1
    have hbc' : b.take (k + 1) = c.take (k + 1) := take_eq_of_isPrefix hbc (by omega)
    exact (positionPriority_take_locality (a' := a) (b' := c) htake
      (by rw [hp, hq]; simpa using hpq) rfl hbc').mp h1
  · -- extension, turn
    obtain ⟨k, htake, p, q, hp, hq, hpq⟩ := h2.exists_firstDiff
    have hlen : a.length < b.length := lt_length_of_properPrefix hab hne1
    have hkc : k < c.length := (List.getElem?_eq_some_iff.mp hq).1
    by_cases hm : a.length ≤ k
    · -- `a` is a proper prefix of `c`
      right
      have hac : a = c.take a.length := by
        calc a = b.take a.length := by
              obtain ⟨t, rfl⟩ := hab
              simp
          _ = (b.take k).take a.length := by rw [List.take_take, Nat.min_eq_left hm]
          _ = (c.take k).take a.length := by rw [htake]
          _ = c.take a.length := by rw [List.take_take, Nat.min_eq_left hm]
      refine ⟨by rw [hac]; exact List.take_prefix _ _, fun h => ?_⟩
      subst h
      omega
    · -- `a` covers the first difference
      left
      have hak : b.take (k + 1) = a.take (k + 1) :=
        (take_eq_of_isPrefix hab (by omega)).symm
      exact (positionPriority_take_locality (a' := a) (b' := c) htake
        (by rw [hp, hq]; simpa using hpq) hak rfl).mp h2
  · -- extension, extension
    right
    refine ⟨hab.trans hbc, fun h => ?_⟩
    have h1 := lt_length_of_properPrefix hab hne1
    have h2 := lt_length_of_properPrefix hbc hne2
    subst h
    omega

/-- **X28-b.**  `ExtensionPriority` is trichotomous on every `PositionDomain`: two distinct
members are comparable one way or the other. -/
theorem extensionPriority_trichotomous (ε : AxisSign) {F : Set (List (Position 2))}
    (hF : PositionDomain F) {a b : List (Position 2)} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    ExtensionPriority ε a b ∨ ExtensionPriority ε b a := by
  by_cases h1 : a <+: b
  · exact Or.inl (Or.inr ⟨h1, hab⟩)
  by_cases h2 : b <+: a
  · exact Or.inr (Or.inr ⟨h2, hab.symm⟩)
  rcases positionPriority_total ε hF ha hb h1 h2 with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- **X28-b (strict total order).**  `ExtensionPriority ε` is irreflexive and transitive on all
words and trichotomous on every `PositionDomain`. -/
theorem extensionPriority_strictTotal (ε : AxisSign) {F : Set (List (Position 2))}
    (hF : PositionDomain F) :
    (∀ a, ¬ExtensionPriority ε a a) ∧
      (∀ a b c, ExtensionPriority ε a b → ExtensionPriority ε b c → ExtensionPriority ε a c) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ExtensionPriority ε a b ∨ ExtensionPriority ε b a) :=
  ⟨extensionPriority_irrefl ε, fun _ _ _ => extensionPriority_trans,
    fun _ ha _ hb hab => extensionPriority_trichotomous ε hF ha hb hab⟩

/-! ### Adapter from lattice paths -/

/-- **X28-b (adapter).**  A set of `LatticePath 2` with length-`≥ 2` vertex lists and common first
two vertices gives a `PositionDomain` of vertex lists.  The length premise is kept: equal
`take 2` alone does not supply it. -/
theorem PositionDomain.of_latticePaths (F : Set (LatticePath 2))
    (two_le : ∀ P ∈ F, 2 ≤ P.vertices.length)
    (firstTwo : ∀ P ∈ F, ∀ Q ∈ F, P.vertices.take 2 = Q.vertices.take 2) :
    PositionDomain (LatticePath.vertices '' F) where
  two_le := by rintro _ ⟨P, hP, rfl⟩; exact two_le P hP
  nodup := by rintro _ ⟨P, hP, rfl⟩; exact P.nodup
  chain := by rintro _ ⟨P, hP, rfl⟩; exact P.chain
  firstTwo := by rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; exact firstTwo P hP Q hQ

/-! ### Non-vacuity -/

namespace PositionPriorityExample

open PriorityExample

/-- `(0,0), (1,0), (1,1)`: a left turn after the east edge. -/
def wL : List (Position 2) := [pos2 0 0, pos2 1 0, pos2 1 1]
/-- `(0,0), (1,0), (2,0)`: straight on. -/
def wS : List (Position 2) := [pos2 0 0, pos2 1 0, pos2 2 0]
/-- `(0,0), (1,0)`: the common first edge, a proper prefix of both. -/
def wE : List (Position 2) := [pos2 0 0, pos2 1 0]

/-- After the east edge `(0,0) → (1,0)`, straight on to `(2,0)` beats the left turn to `(1,1)`. -/
theorem turn_left_straight :
    TurnBeats .positive (pos2 0 0) (pos2 1 0) (pos2 1 1) (pos2 2 0) := by
  have h01 : UnitStep ((0 : ℤ), (0 : ℤ)) (1, 0) := by simp [UnitStep]
  have h11 : UnitStep ((1 : ℤ), (0 : ℤ)) (1, 1) := by simp [UnitStep]
  have h20 : UnitStep ((1 : ℤ), (0 : ℤ)) (2, 0) := by simp [UnitStep]
  have eE := heading_pos2 h01 east (by rw [stepVector_east]; norm_num)
  have eN := heading_pos2 h11 north (by rw [stepVector_north]; norm_num)
  have eS := heading_pos2 h20 east (by rw [stepVector_east]; norm_num)
  exact ⟨adj_pos2 h01, adj_pos2 h11, adj_pos2 h20, by
    unfold outgoingTurnOrder; rw [eE, eN, eS]; decide⟩

/-- **Non-vacuity of X28-a.**  The two words `wL` and `wS` agree before index `2`, and the
comparison is decided by the turn after the east edge `(0,0) → (1,0)`: straight beats left.  The
characterization is used in both directions. -/
theorem example_positionPriority :
    PositionPriority .positive wL wS ∧
      ∃ k, 2 ≤ k ∧ wL.take k = wS.take k ∧ ∃ u x p q,
        wL[k - 2]? = some u ∧ wL[k - 1]? = some x ∧ wL[k]? = some p ∧ wS[k]? = some q ∧
          TurnBeats .positive u x p q := by
  have h : ∃ k, 2 ≤ k ∧ wL.take k = wS.take k ∧ ∃ u x p q,
      wL[k - 2]? = some u ∧ wL[k - 1]? = some x ∧ wL[k]? = some p ∧ wS[k]? = some q ∧
        TurnBeats .positive u x p q :=
    ⟨2, le_rfl, rfl, pos2 0 0, pos2 1 0, pos2 1 1, pos2 2 0, rfl, rfl, rfl, rfl, turn_left_straight⟩
  exact ⟨(positionPriority_iff .positive wL wS).mpr h, h⟩

/-- The three-word family. -/
def exampleFamily : Set (List (Position 2)) := {wE, wL, wS}

theorem exampleFamily_domain : PositionDomain exampleFamily where
  two_le := by
    intro A hA
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> simp [wE, wL, wS]
  nodup := by
    intro A hA
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> simp [wE, wL, wS]
  chain := by
    intro A hA
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep])) (List.isChain_singleton _)
    · exact List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep]))
        (List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep])) (List.isChain_singleton _))
    · exact List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep]))
        (List.IsChain.cons_cons (adj_pos2 (by simp [UnitStep])) (List.isChain_singleton _))
  firstTwo := by
    intro A hA B hB
    simp only [exampleFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> simp [wE, wL, wS]

/-- **Non-vacuity of X28-b.**  In one `PositionDomain`, the proper-prefix pair `(wE, wL)` and the
turn pair `(wL, wS)` are each comparable by trichotomy; the winners are the strict extension and
the straight continuation, and the opposite directions are excluded by irreflexivity and
transitivity. -/
theorem example_extensionPriority :
    PositionDomain exampleFamily ∧
      (ExtensionPriority .positive wE wL ∨ ExtensionPriority .positive wL wE) ∧
      (ExtensionPriority .positive wL wS ∨ ExtensionPriority .positive wS wL) ∧
      ExtensionPriority .positive wE wL ∧ ¬ExtensionPriority .positive wL wE ∧
      ExtensionPriority .positive wL wS ∧ ¬ExtensionPriority .positive wS wL ∧
      ExtensionPriority .positive wE wS := by
  have hdom := exampleFamily_domain
  obtain ⟨hirr, htrans, htri⟩ := extensionPriority_strictTotal .positive hdom
  have hE : wE ∈ exampleFamily := by simp [exampleFamily]
  have hL : wL ∈ exampleFamily := by simp [exampleFamily]
  have hS : wS ∈ exampleFamily := by simp [exampleFamily]
  have hEL : wE ≠ wL := fun h => by simpa [wE, wL] using congrArg List.length h
  have hLS : wL ≠ wS := fun h => by
    have := congrArg (fun l : List (Position 2) => l[2]?) h
    simp [wL, wS, pos2] at this
  have p1 : ExtensionPriority .positive wE wL := Or.inr ⟨⟨[pos2 1 1], rfl⟩, hEL⟩
  have p2 : ExtensionPriority .positive wL wS :=
    Or.inl ((positionPriority_iff .positive wL wS).mpr example_positionPriority.2)
  exact ⟨hdom, htri wE hE wL hL hEL, htri wL hL wS hS hLS, p1,
    fun h => hirr _ (htrans _ _ _ p1 h), p2, fun h => hirr _ (htrans _ _ _ p2 h),
    htrans _ _ _ p1 p2⟩

end PositionPriorityExample

end Paths
end ATAM
end Tile
