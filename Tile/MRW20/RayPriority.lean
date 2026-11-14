/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang

MRW20 Definition 3 for finite and infinite paths, and Section 2.2 path/ray concatenation.
compiled by the controller with small fixes.
-/

import Tile.ATAM.Paths.PositionPriority
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic

/-!
# MRW20 Definition 3 on finite paths and rays, and finite/ray concatenation

Priority retains the project's convention: the second argument wins.
The positive sign gives right priority and the negative sign gives left priority,
with the same smaller-tile-rank tie-break in both cases.

The relation uses the first differing node and excludes proper-prefix pairs.
A finite nonempty prefix-free family has a unique winner even when its members
are infinite. The concrete examples below show why nonemptiness, prefix-freeness,
and the distinction between finite and infinite families matter.

Concatenation is ordinary sequence concatenation: a nonempty finite path,
followed by every node of an infinite ray, without identifying seam endpoints.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

/-! ## Finite and infinite typed sequences -/

section TypedSequences

variable {PortState : Type*}

/-- Option indexing accommodates both finite words and one-way infinite rays. -/
abbrev NodeSequence (PortState : Type*) :=
  ℕ → Option (Node 2 PortState)

/-- A finite word, undefined precisely beyond its last index. -/
def finiteNodeSequence (A : TypedWord 2 PortState) : NodeSequence PortState :=
  fun i => A[i]?

/-- A one-way infinite node sequence, defined at every natural index. -/
def rayNodeSequence (f : ℕ → Node 2 PortState) : NodeSequence PortState :=
  fun i => some (f i)

/-- Prefix inclusion compares every node that is defined in the first sequence. -/
def SequencePrefix (A B : NodeSequence PortState) : Prop :=
  ∀ i a, A i = some a → B i = some a

/-- Defined indices form an initial segment. -/
def SequenceHasNoGaps (A : NodeSequence PortState) : Prop :=
  ∀ i j a, i ≤ j → A j = some a → ∃ b, A i = some b

theorem finiteNodeSequence_injective :
    Function.Injective (finiteNodeSequence (PortState := PortState)) := by
  intro A B h
  apply List.ext_getElem?
  intro i
  exact congrFun h i

theorem rayNodeSequence_injective :
    Function.Injective (rayNodeSequence (PortState := PortState)) := by
  intro f g h
  funext i
  exact Option.some.inj (congrFun h i)

theorem sequencePrefix_finite_iff (A B : TypedWord 2 PortState) :
    SequencePrefix (finiteNodeSequence A) (finiteNodeSequence B) ↔ A <+: B := by
  constructor
  · intro h
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    exact h i A[i] (List.getElem?_eq_getElem hi)
  · intro h i a ha
    change A[i]? = some a at ha
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    exact (List.prefix_iff_getElem?.mp h) i hi


/-- A finite word prefixes a ray exactly when all its entries agree with the ray. -/
theorem sequencePrefix_finite_ray_iff
    (A : TypedWord 2 PortState) (f : ℕ → Node 2 PortState) :
    SequencePrefix (finiteNodeSequence A) (rayNodeSequence f) ↔
      ∀ i (hi : i < A.length), A[i]'hi = f i := by
  constructor
  · intro h i hi
    exact (Option.some.inj (h i A[i] (List.getElem?_eq_getElem hi))).symm
  · intro h i a ha
    change A[i]? = some a at ha
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    change some (f i) = some A[i]
    exact congrArg some (h i hi).symm

theorem sequencePrefix_ray_iff (f g : ℕ → Node 2 PortState) :
    SequencePrefix (rayNodeSequence f) (rayNodeSequence g) ↔ f = g := by
  constructor
  · intro h
    funext i
    exact (Option.some.inj (h i (f i) rfl)).symm
  · intro h
    subst g
    intro i a ha
    exact ha

theorem not_sequencePrefix_ray_finite
    (f : ℕ → Node 2 PortState) (A : TypedWord 2 PortState) :
    ¬SequencePrefix (rayNodeSequence f) (finiteNodeSequence A) := by
  intro h
  have hbad := h A.length (f A.length) rfl
  change A[A.length]? = some (f A.length) at hbad
  rw [List.getElem?_eq_none (le_refl _)] at hbad
  cases hbad

theorem finiteNodeSequence_noGaps (A : TypedWord 2 PortState) :
    SequenceHasNoGaps (finiteNodeSequence A) := by
  intro i j a hij hja
  change A[j]? = some a at hja
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hja
  have hi : i < A.length := lt_of_le_of_lt hij hj
  exact ⟨A[i], List.getElem?_eq_getElem hi⟩

theorem rayNodeSequence_noGaps (f : ℕ → Node 2 PortState) :
    SequenceHasNoGaps (rayNodeSequence f) := by
  intro i j a hij hja
  exact ⟨f i, rfl⟩

theorem finiteNodeSequence_two_nodes
    (A : TypedWord 2 PortState) (h : 2 ≤ A.length) :
    ∃ a, finiteNodeSequence A 1 = some a := by
  have hi : 1 < A.length := by omega
  exact ⟨A[1], List.getElem?_eq_getElem hi⟩

theorem rayNodeSequence_two_nodes (f : ℕ → Node 2 PortState) :
    ∃ a, rayNodeSequence f 1 = some a :=
  ⟨f 1, rfl⟩

theorem finiteNodeSequence_simple {A : TypedWord 2 PortState}
    (h : (A.map Prod.fst).Nodup) :
    ∀ i j (a b : Node 2 PortState),
      finiteNodeSequence A i = some a →
      finiteNodeSequence A j = some b →
      a.1 = b.1 → i = j := by
  intro i j a b ha hb hab
  change A[i]? = some a at ha
  change A[j]? = some b at hb
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact h.getElem_inj_iff.mp
    (show (A.map Prod.fst)[i]'(by simpa using hi) =
      (A.map Prod.fst)[j]'(by simpa using hj) by simpa using hab)

theorem finiteNodeSequence_adjacent {A : TypedWord 2 PortState}
    (h : A.IsChain (fun a b => Adjacent a.1 b.1)) :
    ∀ i (a b : Node 2 PortState),
      finiteNodeSequence A i = some a →
      finiteNodeSequence A (i + 1) = some b →
      Adjacent a.1 b.1 := by
  intro i a b ha hb
  change A[i]? = some a at ha
  change A[i + 1]? = some b at hb
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact h.getElem i hj

theorem rayNodeSequence_simple {f : ℕ → Node 2 PortState}
    (h : Function.Injective fun i => (f i).1) :
    ∀ i j (a b : Node 2 PortState),
      rayNodeSequence f i = some a →
      rayNodeSequence f j = some b →
      a.1 = b.1 → i = j := by
  intro i j a b ha hb hab
  have ea : f i = a := Option.some.inj ha
  have eb : f j = b := Option.some.inj hb
  apply h
  simpa only [ea, eb] using hab

theorem rayNodeSequence_adjacent {f : ℕ → Node 2 PortState}
    (h : ∀ i, Adjacent (f i).1 (f (i + 1)).1) :
    ∀ i (a b : Node 2 PortState),
      rayNodeSequence f i = some a →
      rayNodeSequence f (i + 1) = some b →
      Adjacent a.1 b.1 := by
  intro i a b ha hb
  have ea : f i = a := Option.some.inj ha
  have eb : f (i + 1) = b := Option.some.inj hb
  simpa only [ea, eb] using h i

/-- The incoming edge at a possible first difference. -/
def sequenceIncomingEdge (A : NodeSequence PortState) (k : ℕ) :
    Option (Position 2 × Position 2) :=
  if 2 ≤ k then
    (A (k - 2)).bind fun u =>
      (A (k - 1)).map fun x => (u.1, x.1)
  else none

@[simp] theorem sequenceIncomingEdge_finite
    (A : TypedWord 2 PortState) (k : ℕ) :
    sequenceIncomingEdge (finiteNodeSequence A) k = incomingEdge A k := rfl

theorem sequenceIncomingEdge_congr
    {A B : NodeSequence PortState} {k : ℕ}
    (h : ∀ i, i < k → A i = B i) :
    sequenceIncomingEdge A k = sequenceIncomingEdge B k := by
  unfold sequenceIncomingEdge
  split_ifs with hk
  · rw [h (k - 2) (by omega), h (k - 1) (by omega)]
  · rfl

/-- At the first differing index, the node of B beats the node of A. -/
def SequencePriorityAt (ε : AxisSign) (R : TileRank PortState)
    (k : ℕ) (A B : NodeSequence PortState) : Prop :=
  (∀ i, i < k → A i = B i) ∧
    ∃ a b, A k = some a ∧ B k = some b ∧
      NodeBeats ε R (sequenceIncomingEdge A k) a b

/-- B has strictly more signed priority than A. Prefix pairs are not compared. -/
def SequencePriority (ε : AxisSign) (R : TileRank PortState)
    (A B : NodeSequence PortState) : Prop :=
  ∃ k, SequencePriorityAt ε R k A B

private theorem take_eq_iff_before {α : Type*} (A B : List α) (k : ℕ) :
    A.take k = B.take k ↔ ∀ i, i < k → A[i]? = B[i]? := by
  constructor
  · intro h i hi
    exact getElem?_eq_of_take_eq h hi
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · simpa [List.getElem?_take, hi] using h i hi
    · simp [List.getElem?_take, hi]

theorem sequencePriorityAt_finite_iff
    (ε : AxisSign) (R : TileRank PortState) (k : ℕ)
    (A B : TypedWord 2 PortState) :
    SequencePriorityAt ε R k (finiteNodeSequence A) (finiteNodeSequence B) ↔
      PriorityAt ε R k A B := by
  constructor
  · rintro ⟨hbefore, a, b, ha, hb, hbeat⟩
    exact ⟨(take_eq_iff_before A B k).mpr hbefore, a, b, ha, hb, hbeat⟩
  · rintro ⟨htake, a, b, ha, hb, hbeat⟩
    exact ⟨(take_eq_iff_before A B k).mp htake, a, b, ha, hb, hbeat⟩

theorem sequencePriority_finite_iff
    (ε : AxisSign) (R : TileRank PortState)
    (A B : TypedWord 2 PortState) :
    SequencePriority ε R (finiteNodeSequence A) (finiteNodeSequence B) ↔
      TypedPriority ε R A B := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (sequencePriorityAt_finite_iff ε R k A B).mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (sequencePriorityAt_finite_iff ε R k A B).mpr hk⟩

theorem sequencePriorityAt_irrefl
    (ε : AxisSign) (R : TileRank PortState)
    (k : ℕ) (A : NodeSequence PortState) :
    ¬SequencePriorityAt ε R k A A := by
  rintro ⟨_, a, b, ha, hb, hbeat⟩
  rw [ha] at hb
  cases hb
  exact NodeBeats.irrefl _ _ hbeat

theorem sequencePriorityAt_ne
    {ε : AxisSign} {R : TileRank PortState}
    {k : ℕ} {A B : NodeSequence PortState}
    (h : SequencePriorityAt ε R k A B) :
    A k ≠ B k := by
  obtain ⟨_, a, b, ha, hb, hbeat⟩ := h
  rw [ha, hb]
  intro hab
  cases hab
  exact NodeBeats.irrefl _ _ hbeat

theorem sequencePriority_irrefl
    (ε : AxisSign) (R : TileRank PortState) (A : NodeSequence PortState) :
    ¬SequencePriority ε R A A := by
  rintro ⟨k, hk⟩
  exact sequencePriorityAt_irrefl ε R k A hk

/-- Composition is decided at the earlier of the two first differences. -/
theorem sequencePriority_compose
    {ε : AxisSign} {R : TileRank PortState}
    {T B V : NodeSequence PortState} {α β : ℕ}
    (hTB : SequencePriorityAt ε R β T B)
    (hBV : SequencePriorityAt ε R α B V) :
    SequencePriorityAt ε R (min α β) T V := by
  obtain ⟨hTBbefore, t, b, ht, hb, hTBbeat⟩ := hTB
  obtain ⟨hBVbefore, b', v, hb', hv, hBVbeat⟩ := hBV
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]
    have hbefore : ∀ i, i < α → T i = B i :=
      fun i hi => hTBbefore i (hi.trans hlt)
    refine ⟨fun i hi => (hbefore i hi).trans (hBVbefore i hi),
      b', v, ?_, hv, ?_⟩
    · rw [hTBbefore α hlt]
      exact hb'
    · rw [sequenceIncomingEdge_congr hbefore]
      exact hBVbeat
  · rw [min_self]
    rw [hb] at hb'
    cases hb'
    refine ⟨fun i hi => (hTBbefore i hi).trans (hBVbefore i hi),
      t, v, ht, hv, ?_⟩
    rw [sequenceIncomingEdge_congr hTBbefore] at hTBbeat ⊢
    exact NodeBeats.trans hTBbeat hBVbeat
  · rw [min_eq_right hgt.le]
    have hbefore : ∀ i, i < β → B i = V i :=
      fun i hi => hBVbefore i (hi.trans hgt)
    refine ⟨fun i hi => (hTBbefore i hi).trans (hbefore i hi),
      t, b, ht, ?_, hTBbeat⟩
    rw [← hBVbefore β hgt]
    exact hb

theorem sequencePriority_trans
    {ε : AxisSign} {R : TileRank PortState}
    {A B C : NodeSequence PortState}
    (hAB : SequencePriority ε R A B)
    (hBC : SequencePriority ε R B C) :
    SequencePriority ε R A C := by
  obtain ⟨β, hAB⟩ := hAB
  obtain ⟨α, hBC⟩ := hBC
  exact ⟨min α β, sequencePriority_compose hAB hBC⟩

theorem sequencePriority_asymm
    {ε : AxisSign} {R : TileRank PortState}
    {A B : NodeSequence PortState}
    (hAB : SequencePriority ε R A B) :
    ¬SequencePriority ε R B A := by
  intro hBA
  exact sequencePriority_irrefl ε R A (sequencePriority_trans hAB hBA)

theorem sequencePriority_ne
    {ε : AxisSign} {R : TileRank PortState}
    {A B : NodeSequence PortState}
    (hAB : SequencePriority ε R A B) : A ≠ B := by
  rintro rfl
  exact sequencePriority_irrefl ε R A hAB

theorem sequencePriority_not_prefix
    {ε : AxisSign} {R : TileRank PortState}
    {A B : NodeSequence PortState}
    (h : SequencePriority ε R A B) :
    ¬SequencePrefix A B ∧ ¬SequencePrefix B A := by
  obtain ⟨k, hk⟩ := h
  have hne := sequencePriorityAt_ne hk
  obtain ⟨_, a, b, ha, hb, _⟩ := hk
  constructor
  · intro hprefix
    exact hne (ha.trans (hprefix k a ha).symm)
  · intro hprefix
    exact hne ((hprefix k b hb).trans hb.symm)

/-- Concrete geometric and inventory conditions for the comparison domain. -/
structure SequencePriorityDomain
    (R : TileRank PortState) (F : Set (NodeSequence PortState)) : Prop where
  noGaps : ∀ A ∈ F, SequenceHasNoGaps A
  two_nodes : ∀ A ∈ F, ∃ a, A 1 = some a
  simple : ∀ A ∈ F, ∀ i j (a b : Node 2 PortState),
    A i = some a → A j = some b → a.1 = b.1 → i = j
  adjacent : ∀ A ∈ F, ∀ i (a b : Node 2 PortState),
    A i = some a → A (i + 1) = some b → Adjacent a.1 b.1
  inventory : ∀ A ∈ F, ∀ i a, A i = some a → a.2 ∈ R.inventory
  firstTwo : ∀ A ∈ F, ∀ B ∈ F, ∀ i, i < 2 →
    (A i).map Prod.fst = (B i).map Prod.fst
  nonPrefix : ∀ A ∈ F, ∀ B ∈ F, SequencePrefix A B → A = B

/-- Non-prefix sequences with no gaps differ at a first index defined in both. -/
theorem sequence_exists_firstDiff
    {A B : NodeSequence PortState}
    (hA : SequenceHasNoGaps A) (hB : SequenceHasNoGaps B)
    (hAB : ¬SequencePrefix A B) (hBA : ¬SequencePrefix B A) :
    ∃ k, (∀ i, i < k → A i = B i) ∧
      ∃ a b, A k = some a ∧ B k = some b ∧ a ≠ b := by
  classical
  have hwA : ∃ i a, A i = some a ∧ B i ≠ some a := by
    by_contra h
    apply hAB
    intro i a ha
    by_contra hb
    exact h ⟨i, a, ha, hb⟩
  have hwB : ∃ j b, B j = some b ∧ A j ≠ some b := by
    by_contra h
    apply hBA
    intro j b hb
    by_contra ha
    exact h ⟨j, b, hb, ha⟩
  have hex : ∃ k, ∃ a b, A k = some a ∧ B k = some b ∧ a ≠ b := by
    obtain ⟨i, a, ha, hna⟩ := hwA
    obtain ⟨j, b, hb, hnb⟩ := hwB
    by_cases hij : i ≤ j
    · obtain ⟨b', hb'⟩ := hB i j b hij hb
      refine ⟨i, a, b', ha, hb', ?_⟩
      intro heq
      apply hna
      simpa only [heq] using hb'
    · obtain ⟨a', ha'⟩ := hA j i a (by omega) ha
      refine ⟨j, a', b, ha', hb, ?_⟩
      intro heq
      apply hnb
      simpa only [heq] using ha'
  obtain ⟨a, b, ha, hb, hne⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, a, b, ha, hb, hne⟩
  intro i hi
  obtain ⟨a', ha'⟩ := hA i (Nat.find hex) a hi.le ha
  obtain ⟨b', hb'⟩ := hB i (Nat.find hex) b hi.le hb
  by_cases heq : a' = b'
  · calc
      A i = some a' := ha'
      _ = some b' := congrArg some heq
      _ = B i := hb'.symm
  · exact False.elim ((Nat.find_min hex hi) ⟨a', b', ha', hb', heq⟩)

/-- Literal priority is total on distinct non-prefix members of the domain. -/
theorem sequencePriority_total
    (ε : AxisSign) (R : TileRank PortState)
    {F : Set (NodeSequence PortState)} (hF : SequencePriorityDomain R F)
    {A B : NodeSequence PortState}
    (hA : A ∈ F) (hB : B ∈ F) (hneAB : A ≠ B) :
    SequencePriority ε R A B ∨ SequencePriority ε R B A := by
  obtain ⟨k, hbefore, a, b, ha, hb, hne⟩ :=
    sequence_exists_firstDiff (hF.noGaps A hA) (hF.noGaps B hB)
      (fun h => hneAB (hF.nonPrefix A hA B hB h))
      (fun h => hneAB (hF.nonPrefix B hB A hA h).symm)
  by_cases hpos : a.1 = b.1
  · have htype : a.2 ≠ b.2 := fun h => hne (Prod.ext hpos h)
    have hrank : R.rank a.2 ≠ R.rank b.2 := by
      intro h
      exact htype (R.injOn (hF.inventory A hA k a ha)
        (hF.inventory B hB k b hb) h)
    rcases lt_or_gt_of_ne hrank with hlt | hgt
    · exact Or.inr ⟨k, (fun i hi => (hbefore i hi).symm),
        b, a, hb, ha, Or.inr ⟨hpos.symm, hlt⟩⟩
    · exact Or.inl ⟨k, hbefore,
        a, b, ha, hb, Or.inr ⟨hpos, hgt⟩⟩
  · have hk : 2 ≤ k := by
      by_contra h
      have heq := hF.firstTwo A hA B hB k (by omega)
      apply hpos
      simpa [ha, hb] using heq
    obtain ⟨u, hu⟩ := hF.noGaps A hA (k - 2) k a (by omega) ha
    obtain ⟨x, hx⟩ := hF.noGaps A hA (k - 1) k a (by omega) ha
    have huB : B (k - 2) = some u :=
      (hbefore (k - 2) (by omega)).symm.trans hu
    have hxB : B (k - 1) = some x :=
      (hbefore (k - 1) (by omega)).symm.trans hx
    have hux : Adjacent u.1 x.1 :=
      hF.adjacent A hA (k - 2) u x hu
        (by simpa only [show k - 2 + 1 = k - 1 by omega] using hx)
    have hxa : Adjacent x.1 a.1 :=
      hF.adjacent A hA (k - 1) x a hx
        (by simpa only [show k - 1 + 1 = k by omega] using ha)
    have hxb : Adjacent x.1 b.1 :=
      hF.adjacent B hB (k - 1) x b hxB
        (by simpa only [show k - 1 + 1 = k by omega] using hb)
    have hau : a.1 ≠ u.1 := by
      intro heq
      have := hF.simple A hA k (k - 2) a u ha hu heq
      omega
    have hbu : b.1 ≠ u.1 := by
      intro heq
      have := hF.simple B hB k (k - 2) b u hb huB heq
      omega
    have hedge : sequenceIncomingEdge A k = some (u.1, x.1) := by
      simp [sequenceIncomingEdge, hk, hu, hx]
    rcases TurnBeats.trichotomous ε hux hxa hxb hau hbu hpos with hturn | hturn
    · exact Or.inl ⟨k, hbefore, a, b, ha, hb,
        Or.inl ⟨u.1, x.1, hedge, hturn⟩⟩
    · exact Or.inr ⟨k, (fun i hi => (hbefore i hi).symm),
        b, a, hb, ha,
        Or.inl ⟨u.1, x.1,
          (sequenceIncomingEdge_congr hbefore).symm.trans hedge, hturn⟩⟩

theorem sequencePriority_strictTotal
    (ε : AxisSign) (R : TileRank PortState)
    {F : Set (NodeSequence PortState)} (hF : SequencePriorityDomain R F) :
    (∀ A, ¬SequencePriority ε R A A) ∧
      (∀ A B C, SequencePriority ε R A B →
        SequencePriority ε R B C → SequencePriority ε R A C) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        SequencePriority ε R A B ∨ SequencePriority ε R B A) :=
  ⟨sequencePriority_irrefl ε R,
    fun _ _ _ => sequencePriority_trans,
    fun _ hA _ hB hne => sequencePriority_total ε R hF hA hB hne⟩

end TypedSequences


/-! ## First-difference locality -/

/-- The comparison at an index only reads the nodes through that index. -/
theorem sequencePriorityAt_locality
    {PortState : Type*} {ε : AxisSign} {R : TileRank PortState}
    {k : ℕ} {A A' B B' : NodeSequence PortState}
    (hA : ∀ i, i ≤ k → A i = A' i)
    (hB : ∀ i, i ≤ k → B i = B' i) :
    SequencePriorityAt ε R k A B ↔ SequencePriorityAt ε R k A' B' := by
  have hApre : ∀ i, i < k → A i = A' i := fun i hi => hA i hi.le
  have hBpre : ∀ i, i < k → B i = B' i := fun i hi => hB i hi.le
  have hedge := sequenceIncomingEdge_congr hApre
  constructor
  · rintro ⟨hbefore, a, b, ha, hb, hbeats⟩
    refine ⟨?_, a, b, (hA k le_rfl).symm.trans ha,
      (hB k le_rfl).symm.trans hb, ?_⟩
    · intro i hi
      exact (hApre i hi).symm.trans ((hbefore i hi).trans (hBpre i hi))
    · simpa only [hedge] using hbeats
  · rintro ⟨hbefore, a, b, ha, hb, hbeats⟩
    refine ⟨?_, a, b, (hA k le_rfl).trans ha,
      (hB k le_rfl).trans hb, ?_⟩
    · intro i hi
      exact (hApre i hi).trans ((hbefore i hi).trans (hBpre i hi).symm)
    · simpa only [hedge] using hbeats

/-- An already identified first difference is the only possible deciding index. -/
theorem sequencePriority_iff_priorityAt
    {PortState : Type*} {ε : AxisSign} {R : TileRank PortState}
    {k : ℕ} {A B : NodeSequence PortState}
    (hbefore : ∀ i, i < k → A i = B i) (hdiff : A k ≠ B k) :
    SequencePriority ε R A B ↔ SequencePriorityAt ε R k A B := by
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨k, h⟩⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact False.elim (sequencePriorityAt_ne hj (hbefore j hlt))
  · exact hj
  · exact False.elim (hdiff (hj.1 k hgt))

/-- Changing either tail after the first difference does not change priority. -/
theorem sequencePriority_locality
    {PortState : Type*} {ε : AxisSign} {R : TileRank PortState}
    {k : ℕ} {A A' B B' : NodeSequence PortState}
    (hbefore : ∀ i, i < k → A i = B i) (hdiff : A k ≠ B k)
    (hA : ∀ i, i ≤ k → A i = A' i)
    (hB : ∀ i, i ≤ k → B i = B' i) :
    SequencePriority ε R A B ↔ SequencePriority ε R A' B' := by
  have hbefore' : ∀ i, i < k → A' i = B' i := by
    intro i hi
    exact (hA i hi.le).symm.trans ((hbefore i hi).trans (hB i hi.le))
  have hdiff' : A' k ≠ B' k := by
    intro h
    exact hdiff ((hA k le_rfl).trans (h.trans (hB k le_rfl).symm))
  rw [sequencePriority_iff_priorityAt hbefore hdiff,
    sequencePriority_iff_priorityAt hbefore' hdiff']
  exact sequencePriorityAt_locality hA hB


/-! ## Positional and binding-path priority -/

/-- A finite or infinite sequence of positions, represented by optional entries. -/
abbrev PositionSequence := ℕ → Option (Position 2)

/-- The optional-entry representation of a finite position word. -/
def finitePositionSequence (a : List (Position 2)) : PositionSequence :=
  fun i => a[i]?

/-- The optional-entry representation of an infinite position sequence. -/
def rayPositionSequence (a : ℕ → Position 2) : PositionSequence :=
  fun i => some (a i)

/-- Give every position the unique tile type over Unit ports. -/
def positionNodeSequence (A : PositionSequence) : NodeSequence Unit :=
  fun i => (A i).map (fun p => (p, fun _ => ()))

@[simp]
theorem positionNodeSequence_positions (A : PositionSequence) (i : ℕ) :
    (positionNodeSequence A i).map Prod.fst = A i := by
  cases h : A i <;> simp [positionNodeSequence, h]

theorem positionNodeSequence_eq_iff (A B : PositionSequence) (i : ℕ) :
    positionNodeSequence A i = positionNodeSequence B i ↔ A i = B i := by
  constructor
  · intro h
    have hpos := congrArg (Option.map Prod.fst) h
    simpa only [positionNodeSequence_positions] using hpos
  · intro h
    simp only [positionNodeSequence, h]

@[simp]
theorem positionNodeSequence_some_iff
    (A : PositionSequence) (i : ℕ) (p : Position 2) :
    positionNodeSequence A i = some (p, fun _ : Direction 2 => ()) ↔
      A i = some p := by
  cases h : A i <;> simp [positionNodeSequence, h]

theorem positionNodeSequence_injective : Function.Injective positionNodeSequence := by
  intro A B h
  funext i
  exact (positionNodeSequence_eq_iff A B i).mp (congrFun h i)

@[simp]
theorem positionNodeSequence_finite (a : List (Position 2)) :
    positionNodeSequence (finitePositionSequence a) =
      finiteNodeSequence (toTyped a) := by
  funext i
  change (a[i]?).map (fun p => (p, fun _ => ())) = (toTyped a)[i]?
  exact (toTyped_getElem? a i).symm

@[simp]
theorem positionNodeSequence_ray (a : ℕ → Position 2) :
    positionNodeSequence (rayPositionSequence a) =
      rayNodeSequence (fun i => (a i, fun _ => ())) := by
  funext i
  rfl

/-- Literal Definition 3 positional priority: B beats A at their first difference. -/
def SequencePositionPriority (ε : AxisSign) (A B : PositionSequence) : Prop :=
  SequencePriority ε unitRank (positionNodeSequence A) (positionNodeSequence B)

/-- The new relation restricts exactly to the existing finite relation. -/
theorem sequencePositionPriority_finite_iff
    (ε : AxisSign) (a b : List (Position 2)) :
    SequencePositionPriority ε (finitePositionSequence a) (finitePositionSequence b) ↔
      PositionPriority ε a b := by
  change
    SequencePriority ε unitRank
        (positionNodeSequence (finitePositionSequence a))
        (positionNodeSequence (finitePositionSequence b)) ↔
      TypedPriority ε unitRank (toTyped a) (toTyped b)
  rw [positionNodeSequence_finite, positionNodeSequence_finite,
    sequencePriority_finite_iff]

/-- Pure geometric first-difference characterization.
The unit tile rank contributes no comparison. -/
theorem sequencePositionPriority_iff
    (ε : AxisSign) (A B : PositionSequence) :
    SequencePositionPriority ε A B ↔
      ∃ k, 2 ≤ k ∧ (∀ i, i < k → A i = B i) ∧ ∃ u x p q,
        A (k - 2) = some u ∧ A (k - 1) = some x ∧
          A k = some p ∧ B k = some q ∧ TurnBeats ε u x p q := by
  constructor
  · rintro ⟨k, hbefore, a, b, ha, hb, hbeats⟩
    change (A k).map (fun p => (p, fun _ => ())) = some a at ha
    change (B k).map (fun p => (p, fun _ => ())) = some b at hb
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hsame : ∀ i, i < k → A i = B i := by
      intro i hi
      exact (positionNodeSequence_eq_iff A B i).mp (hbefore i hi)
    rcases hbeats with ⟨u', x', he, hturn⟩ | ⟨_, hrank⟩
    · have hk : 2 ≤ k := by
        by_contra hk
        simp [sequenceIncomingEdge, hk] at he
      simp only [sequenceIncomingEdge, if_pos hk, positionNodeSequence] at he
      cases hu : A (k - 2) with
      | none =>
          simp [hu] at he
      | some u =>
          cases hx : A (k - 1) with
          | none =>
              simp [hu, hx] at he
          | some x =>
              simp [hu, hx] at he
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨k, hk, hsame, u, x, p, q, hu, hx, hp, hq, hturn⟩
    · exact absurd hrank (by simp [unitRank])
  · rintro ⟨k, hk, hbefore, u, x, p, q, hu, hx, hp, hq, hturn⟩
    refine ⟨k, ?_, (p, fun _ => ()), (q, fun _ => ()), ?_, ?_,
      Or.inl ⟨u, x, ?_, hturn⟩⟩
    · intro i hi
      exact (positionNodeSequence_eq_iff A B i).mpr (hbefore i hi)
    · simp [positionNodeSequence, hp]
    · simp [positionNodeSequence, hq]
    · simp [sequenceIncomingEdge, hk, positionNodeSequence, hu, hx]

theorem sequencePositionPriority_irrefl (ε : AxisSign) (A : PositionSequence) :
    ¬SequencePositionPriority ε A A :=
  sequencePriority_irrefl ε unitRank (positionNodeSequence A)

theorem sequencePositionPriority_trans
    {ε : AxisSign} {A B C : PositionSequence}
    (hAB : SequencePositionPriority ε A B)
    (hBC : SequencePositionPriority ε B C) :
    SequencePositionPriority ε A C :=
  sequencePriority_trans hAB hBC

theorem sequencePositionPriority_asymm
    {ε : AxisSign} {A B : PositionSequence}
    (hAB : SequencePositionPriority ε A B) :
    ¬SequencePositionPriority ε B A := by
  intro hBA
  exact sequencePositionPriority_irrefl ε A
    (sequencePositionPriority_trans hAB hBA)

/-- Every defined entry of A occurs unchanged at the same index of B. -/
def PositionSequencePrefix (A B : PositionSequence) : Prop :=
  ∀ i p, A i = some p → B i = some p

theorem positionNodeSequence_prefix_iff (A B : PositionSequence) :
    SequencePrefix (positionNodeSequence A) (positionNodeSequence B) ↔
      PositionSequencePrefix A B := by
  constructor
  · intro h i p hp
    apply (positionNodeSequence_some_iff B i p).mp
    exact h i (p, fun _ => ())
      ((positionNodeSequence_some_iff A i p).mpr hp)
  · intro h i a ha
    change (A i).map (fun p => (p, fun _ => ())) = some a at ha
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact (positionNodeSequence_some_iff B i p).mpr (h i p hp)

/-- As in the finite relation, a strict comparison excludes both prefix directions. -/
theorem sequencePositionPriority_not_prefix
    {ε : AxisSign} {A B : PositionSequence}
    (h : SequencePositionPriority ε A B) :
    ¬PositionSequencePrefix A B ∧ ¬PositionSequencePrefix B A := by
  obtain ⟨k, _, _, u, x, p, q, _, _, hp, hq, hturn⟩ :=
    (sequencePositionPriority_iff ε A B).mp h
  constructor
  · intro hprefix
    have heq : some p = some q := (hprefix k p hp).symm.trans hq
    exact hturn.ne (Option.some.inj heq)
  · intro hprefix
    have heq : some p = some q := hp.symm.trans (hprefix k q hq)
    exact hturn.ne (Option.some.inj heq)

/-- Structural domain for literal Definition 3 on optional position sequences.
It permits both finite words and infinite rays, but excludes distinct prefix pairs. -/
structure SequencePositionDomain (F : Set PositionSequence) : Prop where
  noGaps : ∀ A ∈ F, ∀ i j p, i ≤ j → A j = some p → ∃ q, A i = some q
  two_nodes : ∀ A ∈ F, ∃ p, A 1 = some p
  simple : ∀ A ∈ F, ∀ i j p q,
    A i = some p → A j = some q → p = q → i = j
  adjacent : ∀ A ∈ F, ∀ i p q,
    A i = some p → A (i + 1) = some q → Adjacent p q
  firstTwo : ∀ A ∈ F, ∀ B ∈ F, ∀ i, i < 2 → A i = B i
  nonPrefix : ∀ A ∈ F, ∀ B ∈ F, PositionSequencePrefix A B → A = B

/-- Unit typing transports the geometric domain to the generic typed domain. -/
theorem SequencePositionDomain.toNodeDomain
    {F : Set PositionSequence} (hF : SequencePositionDomain F) :
    SequencePriorityDomain unitRank (positionNodeSequence '' F) where
  noGaps := by
    rintro _ ⟨A, hA, rfl⟩ i j a hij ha
    change (A j).map (fun p => (p, fun _ => ())) = some a at ha
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨q, hq⟩ := hF.noGaps A hA i j p hij hp
    exact ⟨(q, fun _ => ()), (positionNodeSequence_some_iff A i q).mpr hq⟩
  two_nodes := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨p, hp⟩ := hF.two_nodes A hA
    exact ⟨(p, fun _ => ()), (positionNodeSequence_some_iff A 1 p).mpr hp⟩
  simple := by
    rintro _ ⟨A, hA, rfl⟩ i j a b ha hb heq
    change (A i).map (fun p => (p, fun _ => ())) = some a at ha
    change (A j).map (fun p => (p, fun _ => ())) = some b at hb
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact hF.simple A hA i j p q hp hq heq
  adjacent := by
    rintro _ ⟨A, hA, rfl⟩ i a b ha hb
    change (A i).map (fun p => (p, fun _ => ())) = some a at ha
    change (A (i + 1)).map (fun p => (p, fun _ => ())) = some b at hb
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact hF.adjacent A hA i p q hp hq
  inventory := by
    intro A hA i a ha
    exact Set.mem_univ _
  firstTwo := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ i hi
    simpa only [positionNodeSequence_positions] using hF.firstTwo A hA B hB i hi
  nonPrefix := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hprefix
    exact congrArg positionNodeSequence
      (hF.nonPrefix A hA B hB ((positionNodeSequence_prefix_iff A B).mp hprefix))

/-- Totality on a prefix-free geometric domain, whether its members are finite or infinite. -/
theorem sequencePositionPriority_total
    (ε : AxisSign) {F : Set PositionSequence}
    (hF : SequencePositionDomain F) {A B : PositionSequence}
    (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) :
    SequencePositionPriority ε A B ∨ SequencePositionPriority ε B A := by
  exact sequencePriority_total ε unitRank hF.toNodeDomain
    ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    (fun h => hne (positionNodeSequence_injective h))

/-- Positional ray-ray priority. -/
def RayPositionPriority (ε : AxisSign) (a b : ℕ → Position 2) : Prop :=
  SequencePositionPriority ε (rayPositionSequence a) (rayPositionSequence b)

/-- Positional finite-ray priority: the ray beats the finite path. -/
def FiniteRayPositionPriority
    (ε : AxisSign) (a : List (Position 2)) (b : ℕ → Position 2) : Prop :=
  SequencePositionPriority ε (finitePositionSequence a) (rayPositionSequence b)

/-- Positional ray-finite priority: the finite path beats the ray. -/
def RayFinitePositionPriority
    (ε : AxisSign) (a : ℕ → Position 2) (b : List (Position 2)) : Prop :=
  SequencePositionPriority ε (rayPositionSequence a) (finitePositionSequence b)

/-- The ray-ray comparison is exactly the geometric turn at the first difference. -/
theorem rayPositionPriority_iff
    (ε : AxisSign) (a b : ℕ → Position 2) :
    RayPositionPriority ε a b ↔
      ∃ k, 2 ≤ k ∧ (∀ i, i < k → a i = b i) ∧
        TurnBeats ε (a (k - 2)) (a (k - 1)) (a k) (b k) := by
  simp [RayPositionPriority, sequencePositionPriority_iff, rayPositionSequence]


/-! ## Selecting from families of finite paths and rays -/

section PrioritySelection

variable {PortState : Type*}

/-- The second argument of SequencePriority is the preferred one. -/
def IsSequencePriorityGreatest
    (ε : AxisSign) (R : TileRank PortState)
    (F : Set (NodeSequence PortState)) (q : NodeSequence PortState) : Prop :=
  q ∈ F ∧ ∀ b ∈ F, b ≠ q → SequencePriority ε R b q

/-- Uniqueness does not require the family to be finite. -/
theorem sequencePriorityGreatest_unique
    {ε : AxisSign} {R : TileRank PortState}
    {F : Set (NodeSequence PortState)} {p q : NodeSequence PortState}
    (hp : IsSequencePriorityGreatest ε R F p)
    (hq : IsSequencePriorityGreatest ε R F q) : p = q := by
  classical
  by_contra hpq
  exact sequencePriority_asymm (hq.2 p hp.1 hpq)
    (hp.2 q hq.1 (Ne.symm hpq))

/-- An empty family has no selected member. -/
theorem no_sequencePriorityGreatest_empty
    (ε : AxisSign) (R : TileRank PortState) :
    ¬∃ q, IsSequencePriorityGreatest ε R
      (∅ : Set (NodeSequence PortState)) q := by
  rintro ⟨q, hq, _⟩
  exact hq

/-- The finite strict-order argument applies equally to finite and infinite
objects used as its elements. -/
private theorem priority_exists_greatest_finset
    {α : Type*} (r : α → α → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c) (s : Finset α)
    (htot : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a) :
    s.Nonempty → ∃ q ∈ s, ∀ b ∈ s, b ≠ q → r b q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro h
      exact absurd h (by simp)
  | insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨q, hq, hmax⟩ :=
          ih
            (fun x hx y hy =>
              htot x (Finset.mem_insert_of_mem hx)
                y (Finset.mem_insert_of_mem hy))
            hs
        have haq : a ≠ q := by
          intro h
          apply ha
          simpa only [h] using hq
        rcases htot a (Finset.mem_insert_self _ _)
            q (Finset.mem_insert_of_mem hq) haq with h | h
        · refine ⟨q, Finset.mem_insert_of_mem hq, fun b hb hbq => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact h
          · exact hmax b hb hbq
        · refine ⟨a, Finset.mem_insert_self _ _, fun b hb hba => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact absurd rfl hba
          · by_cases hbq : b = q
            · simpa only [hbq] using h
            · exact htrans _ _ _ (hmax b hb hbq) h
      · refine ⟨a, Finset.mem_insert_self _ _, fun b hb hba => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact absurd rfl hba
        · exact absurd ⟨b, hb⟩ hs

/-- A finite nonempty comparison domain has a unique priority-greatest member.
Its members may be finite paths or infinite rays. -/
theorem exists_unique_sequencePriority_greatest
    (ε : AxisSign) (R : TileRank PortState)
    {F : Set (NodeSequence PortState)}
    (hF : SequencePriorityDomain R F)
    (hfin : F.Finite) (hne : F.Nonempty) :
    ∃! q, IsSequencePriorityGreatest ε R F q := by
  classical
  obtain ⟨q, hq, hmax⟩ :=
    priority_exists_greatest_finset (SequencePriority ε R)
      (fun _ _ _ => sequencePriority_trans) hfin.toFinset
      (fun a ha b hb hab =>
        sequencePriority_total ε R hF
          (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) hab)
      (by
        obtain ⟨a, ha⟩ := hne
        exact ⟨a, hfin.mem_toFinset.mpr ha⟩)
  have hgreat : IsSequencePriorityGreatest ε R F q :=
    ⟨hfin.mem_toFinset.mp hq,
      fun b hb hbq => hmax b (hfin.mem_toFinset.mpr hb) hbq⟩
  refine ⟨q, hgreat, ?_⟩
  intro q' hq'
  exact sequencePriorityGreatest_unique hq' hgreat

/-- Selection from any family for which existence is supplied. -/
noncomputable def selectSequencePriority
    (ε : AxisSign) (R : TileRank PortState)
    (F : Set (NodeSequence PortState))
    (hex : ∃ q, IsSequencePriorityGreatest ε R F q) :
    NodeSequence PortState :=
  Classical.choose hex

theorem selectSequencePriority_spec
    (ε : AxisSign) (R : TileRank PortState)
    (F : Set (NodeSequence PortState))
    (hex : ∃ q, IsSequencePriorityGreatest ε R F q) :
    IsSequencePriorityGreatest ε R F
      (selectSequencePriority ε R F hex) :=
  Classical.choose_spec hex

/-- Noncomputable selection on a finite nonempty comparison domain. -/
noncomputable def selectFiniteSequencePriority
    (ε : AxisSign) (R : TileRank PortState)
    {F : Set (NodeSequence PortState)}
    (hF : SequencePriorityDomain R F)
    (hfin : F.Finite) (hne : F.Nonempty) :
    NodeSequence PortState :=
  selectSequencePriority ε R F
    (exists_unique_sequencePriority_greatest ε R hF hfin hne).exists

theorem selectFiniteSequencePriority_spec
    (ε : AxisSign) (R : TileRank PortState)
    {F : Set (NodeSequence PortState)}
    (hF : SequencePriorityDomain R F)
    (hfin : F.Finite) (hne : F.Nonempty) :
    IsSequencePriorityGreatest ε R F
      (selectFiniteSequencePriority ε R hF hfin hne) :=
  selectSequencePriority_spec ε R F
    (exists_unique_sequencePriority_greatest ε R hF hfin hne).exists

end PrioritySelection


/-! ## Positional locality and finite-family selection -/

/-- Positional priority depends only on the common prefix and the first differing entry. -/
theorem sequencePositionPriority_locality
    {ε : AxisSign} {k : ℕ} {A A' B B' : PositionSequence}
    (hbefore : ∀ i, i < k → A i = B i)
    (hdiff : A k ≠ B k)
    (hA : ∀ i, i ≤ k → A i = A' i)
    (hB : ∀ i, i ≤ k → B i = B' i) :
    SequencePositionPriority ε A B ↔ SequencePositionPriority ε A' B' := by
  change
    SequencePriority ε unitRank (positionNodeSequence A) (positionNodeSequence B) ↔
      SequencePriority ε unitRank (positionNodeSequence A') (positionNodeSequence B')
  refine sequencePriority_locality (k := k) ?_ ?_ ?_ ?_
  · intro i hi
    exact (positionNodeSequence_eq_iff A B i).mpr (hbefore i hi)
  · intro h
    exact hdiff ((positionNodeSequence_eq_iff A B k).mp h)
  · intro i hi
    exact (positionNodeSequence_eq_iff A A' i).mpr (hA i hi)
  · intro i hi
    exact (positionNodeSequence_eq_iff B B' i).mpr (hB i hi)

/-- The selected sequence belongs to the family and beats every other member. -/
def IsSequencePositionPriorityGreatest
    (ε : AxisSign) (F : Set PositionSequence) (q : PositionSequence) : Prop :=
  q ∈ F ∧ ∀ p ∈ F, p ≠ q → SequencePositionPriority ε p q

/-- Unit typing preserves and reflects being the greatest member of a family. -/
theorem isSequencePositionPriorityGreatest_iff
    (ε : AxisSign) (F : Set PositionSequence) (q : PositionSequence) :
    IsSequencePositionPriorityGreatest ε F q ↔
      IsSequencePriorityGreatest ε unitRank
        (positionNodeSequence '' F) (positionNodeSequence q) := by
  constructor
  · rintro ⟨hq, hgreatest⟩
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hne
    exact hgreatest p hp
      (fun hpq => hne (congrArg positionNodeSequence hpq))
  · rintro ⟨hq, hgreatest⟩
    have hqF : q ∈ F := by
      obtain ⟨p, hp, hpq⟩ := hq
      have heq : p = q := positionNodeSequence_injective hpq
      simpa only [heq] using hp
    refine ⟨hqF, ?_⟩
    intro p hp hne
    exact hgreatest (positionNodeSequence p) ⟨p, hp, rfl⟩
      (fun hpq => hne (positionNodeSequence_injective hpq))

/-- Greatest members are unique, without any finiteness assumption on the family. -/
theorem isSequencePositionPriorityGreatest_unique
    {ε : AxisSign} {F : Set PositionSequence} {p q : PositionSequence}
    (hp : IsSequencePositionPriorityGreatest ε F p)
    (hq : IsSequencePositionPriorityGreatest ε F q) :
    p = q := by
  by_contra hne
  exact sequencePositionPriority_asymm
    (hp.2 q hq.1 (Ne.symm hne)) (hq.2 p hp.1 hne)

/-- A finite nonempty prefix-free geometric family has a unique priority winner,
even when some or all of its members are infinite rays. -/
theorem exists_unique_sequencePositionPriority_greatest
    (ε : AxisSign) {F : Set PositionSequence}
    (hF : SequencePositionDomain F)
    (hfin : F.Finite) (hne : F.Nonempty) :
    ∃! q, IsSequencePositionPriorityGreatest ε F q := by
  have hfinImage : (positionNodeSequence '' F).Finite :=
    hfin.image positionNodeSequence
  have hneImage : (positionNodeSequence '' F).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨positionNodeSequence q, q, hq, rfl⟩
  obtain ⟨q, hq, hqunique⟩ :=
    exists_unique_sequencePriority_greatest ε unitRank
      hF.toNodeDomain hfinImage hneImage
  rcases hq.1 with ⟨p, hp, rfl⟩
  refine ⟨p, (isSequencePositionPriorityGreatest_iff ε F p).mpr hq, ?_⟩
  intro r hr
  exact positionNodeSequence_injective
    (hqunique (positionNodeSequence r)
      ((isSequencePositionPriorityGreatest_iff ε F r).mp hr))

/-- Select from a finite family; the member selected may itself be an infinite ray. -/
noncomputable def selectFinitePositionPriority
    (ε : AxisSign) {F : Set PositionSequence}
    (hF : SequencePositionDomain F)
    (hfin : F.Finite) (hne : F.Nonempty) : PositionSequence :=
  Classical.choose (exists_unique_sequencePositionPriority_greatest ε hF hfin hne)

/-- The selector returns an original family member and beats every other member. -/
theorem selectFinitePositionPriority_spec
    (ε : AxisSign) {F : Set PositionSequence}
    (hF : SequencePositionDomain F)
    (hfin : F.Finite) (hne : F.Nonempty) :
    IsSequencePositionPriorityGreatest ε F
      (selectFinitePositionPriority ε hF hfin hne) :=
  (Classical.choose_spec
    (exists_unique_sequencePositionPriority_greatest ε hF hfin hne)).1


/-! ## Families of actual finite paths and rays -/

section MixedPaths

variable {PortState : Type*}

/-- The two kinds of path allowed by MRW20 Definition 1. -/
inductive PathOrRay (law : Model.InteractionLaw PortState) where
  | finite (path : TypedPath 2 law)
  | ray (path : TypedRay 2 law)

namespace PathOrRay

variable {law : Model.InteractionLaw PortState}

def sequence : PathOrRay law → NodeSequence PortState
  | .finite P => finiteNodeSequence P.nodes
  | .ray R => rayNodeSequence R.node

/-- The initial edge required by Definition 3 exists. -/
def HasTwoNodes : PathOrRay law → Prop
  | .finite P => 2 ≤ P.nodes.length
  | .ray _ => True

@[simp] theorem sequence_finite (P : TypedPath 2 law) :
    (PathOrRay.finite P).sequence = finiteNodeSequence P.nodes := rfl

@[simp] theorem sequence_ray (R : TypedRay 2 law) :
    (PathOrRay.ray R).sequence = rayNodeSequence R.node := rfl

theorem sequence_injective :
    Function.Injective (sequence (law := law)) := by
  intro A B h
  cases A with
  | finite P =>
      cases B with
      | finite Q =>
          have hn : P.nodes = Q.nodes := finiteNodeSequence_injective h
          have hpq : P = Q := by
            cases P
            cases Q
            cases hn
            rfl
          exact congrArg PathOrRay.finite hpq
      | ray Q =>
          have he := congrFun h P.nodes.length
          change P.nodes[P.nodes.length]? = some (Q.node P.nodes.length) at he
          simp at he
  | ray P =>
      cases B with
      | finite Q =>
          have he := congrFun h Q.nodes.length
          change some (P.node Q.nodes.length) = Q.nodes[Q.nodes.length]? at he
          simp at he
      | ray Q =>
          have hn : P.node = Q.node := rayNodeSequence_injective h
          have hpq : P = Q := by
            cases P
            cases Q
            cases hn
            rfl
          exact congrArg PathOrRay.ray hpq

theorem sequence_noGaps (P : PathOrRay law) :
    SequenceHasNoGaps P.sequence := by
  cases P with
  | finite P => exact finiteNodeSequence_noGaps P.nodes
  | ray R => exact rayNodeSequence_noGaps R.node

theorem sequence_two_nodes (P : PathOrRay law) (h : P.HasTwoNodes) :
    ∃ a, P.sequence 1 = some a := by
  cases P with
  | finite P => exact finiteNodeSequence_two_nodes P.nodes h
  | ray R => exact rayNodeSequence_two_nodes R.node

theorem sequence_simple (P : PathOrRay law) :
    ∀ i j a b, P.sequence i = some a → P.sequence j = some b →
      a.1 = b.1 → i = j := by
  cases P with
  | finite P => exact finiteNodeSequence_simple P.nodup
  | ray R => exact rayNodeSequence_simple R.injective

theorem sequence_adjacent (P : PathOrRay law) :
    ∀ i a b, P.sequence i = some a → P.sequence (i + 1) = some b →
      Adjacent a.1 b.1 := by
  cases P with
  | finite P => exact finiteNodeSequence_adjacent P.adjacent_chain
  | ray R =>
      apply rayNodeSequence_adjacent
      intro i
      rcases R.step i with ⟨e, he, _⟩
      exact Adjacent.symm ⟨e, he.symm⟩

/-- Literal priority, with the second argument the preferred path. -/
def Priority (ε : AxisSign) (R : TileRank PortState)
    (A B : PathOrRay law) : Prop :=
  SequencePriority ε R A.sequence B.sequence

@[simp] theorem priority_finite_iff (ε : AxisSign) (R : TileRank PortState)
    (P Q : TypedPath 2 law) :
    Priority ε R (.finite P) (.finite Q) ↔ TypedPriority ε R P.nodes Q.nodes :=
  sequencePriority_finite_iff ε R P.nodes Q.nodes

@[simp] theorem priority_ray_iff (ε : AxisSign) (R : TileRank PortState)
    (P Q : TypedRay 2 law) :
    Priority ε R (.ray P) (.ray Q) ↔
      SequencePriority ε R (rayNodeSequence P.node) (rayNodeSequence Q.node) :=
  Iff.rfl

@[simp] theorem priority_finite_ray_iff (ε : AxisSign) (R : TileRank PortState)
    (P : TypedPath 2 law) (Q : TypedRay 2 law) :
    Priority ε R (.finite P) (.ray Q) ↔
      SequencePriority ε R (finiteNodeSequence P.nodes) (rayNodeSequence Q.node) :=
  Iff.rfl

@[simp] theorem priority_ray_finite_iff (ε : AxisSign) (R : TileRank PortState)
    (P : TypedRay 2 law) (Q : TypedPath 2 law) :
    Priority ε R (.ray P) (.finite Q) ↔
      SequencePriority ε R (rayNodeSequence P.node) (finiteNodeSequence Q.nodes) :=
  Iff.rfl

/-- Valid paths supply all geometric fields of the comparison domain. -/
theorem priorityDomain (R : TileRank PortState) (F : Set (PathOrRay law))
    (htwo : ∀ P ∈ F, P.HasTwoNodes)
    (hinventory : ∀ P ∈ F, ∀ i a, P.sequence i = some a → a.2 ∈ R.inventory)
    (hfirst : ∀ P ∈ F, ∀ Q ∈ F, ∀ i, i < 2 →
      (P.sequence i).map Prod.fst = (Q.sequence i).map Prod.fst)
    (hprefix : ∀ P ∈ F, ∀ Q ∈ F, SequencePrefix P.sequence Q.sequence → P = Q) :
    SequencePriorityDomain R (sequence '' F) where
  noGaps := by
    rintro _ ⟨P, hP, rfl⟩
    exact P.sequence_noGaps
  two_nodes := by
    rintro _ ⟨P, hP, rfl⟩
    exact P.sequence_two_nodes (htwo P hP)
  simple := by
    rintro _ ⟨P, hP, rfl⟩
    exact P.sequence_simple
  adjacent := by
    rintro _ ⟨P, hP, rfl⟩
    exact P.sequence_adjacent
  inventory := by
    rintro _ ⟨P, hP, rfl⟩
    exact hinventory P hP
  firstTwo := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact hfirst P hP Q hQ
  nonPrefix := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hPQ
    exact congrArg sequence (hprefix P hP Q hQ hPQ)

def IsPriorityGreatest (ε : AxisSign) (R : TileRank PortState)
    (F : Set (PathOrRay law)) (q : PathOrRay law) : Prop :=
  q ∈ F ∧ ∀ p ∈ F, p ≠ q → Priority ε R p q

/-- A finite family may contain any mixture of finite paths and infinite rays. -/
theorem exists_unique_priority_greatest (ε : AxisSign) (R : TileRank PortState)
    {F : Set (PathOrRay law)}
    (hF : SequencePriorityDomain R (sequence '' F))
    (hfin : F.Finite) (hne : F.Nonempty) :
    ∃! q, IsPriorityGreatest ε R F q := by
  obtain ⟨s, hs, _⟩ := exists_unique_sequencePriority_greatest ε R hF
    (hfin.image sequence) (hne.image sequence)
  obtain ⟨Q, hQ, rfl⟩ := hs.1
  have hgreat : IsPriorityGreatest ε R F Q := by
    refine ⟨hQ, ?_⟩
    intro P hP hPQ
    exact hs.2 P.sequence ⟨P, hP, rfl⟩
      (fun h => hPQ (sequence_injective h))
  refine ⟨Q, hgreat, ?_⟩
  intro P hP
  by_contra hPQ
  have hforward := hgreat.2 P hP.1 hPQ
  have hbackward := hP.2 Q hgreat.1 (Ne.symm hPQ)
  exact sequencePriority_asymm hforward hbackward

noncomputable def selectFinitePriority (ε : AxisSign) (R : TileRank PortState)
    {F : Set (PathOrRay law)}
    (hF : SequencePriorityDomain R (sequence '' F))
    (hfin : F.Finite) (hne : F.Nonempty) : PathOrRay law :=
  Classical.choose (exists_unique_priority_greatest ε R hF hfin hne)

theorem selectFinitePriority_spec (ε : AxisSign) (R : TileRank PortState)
    {F : Set (PathOrRay law)}
    (hF : SequencePriorityDomain R (sequence '' F))
    (hfin : F.Finite) (hne : F.Nonempty) :
    IsPriorityGreatest ε R F (selectFinitePriority ε R hF hfin hne) :=
  (Classical.choose_spec (exists_unique_priority_greatest ε R hF hfin hne)).1

end PathOrRay
end MixedPaths


/-! ## Finite-path/ray concatenation -/

section PathRayConcatenation

variable {d : ℕ} {PortState : Type*}
variable {law : Model.InteractionLaw PortState}

/-- The ordinary sequence concatenation of a finite path and an infinite ray.
No node is identified or omitted at the seam. -/
def pathRayNode (P : TypedPath d law) (R : TypedRay d law)
    (n : ℕ) : Node d PortState :=
  if hn : n < P.nodes.length then P.nodes[n]'hn
  else R.node (n - P.nodes.length)

/-- The finite and infinite position sets are disjoint. -/
def PathRayDisjoint (P : TypedPath d law) (R : TypedRay d law) : Prop :=
  ∀ x ∈ P.nodes.positions, ∀ n : ℕ, x ≠ (R.node n).1

theorem pathRayNode_of_lt (P : TypedPath d law) (R : TypedRay d law)
    {n : ℕ} (hn : n < P.nodes.length) :
    pathRayNode P R n = P.nodes[n]'hn := by
  simp only [pathRayNode, dif_pos hn]

theorem pathRayNode_of_ge (P : TypedPath d law) (R : TypedRay d law)
    {n : ℕ} (hn : P.nodes.length ≤ n) :
    pathRayNode P R n = R.node (n - P.nodes.length) := by
  simp only [pathRayNode, dif_neg (not_lt.mpr hn)]

@[simp]
theorem pathRayNode_tail (P : TypedPath d law) (R : TypedRay d law)
    (n : ℕ) :
    pathRayNode P R (P.nodes.length + n) = R.node n := by
  rw [pathRayNode_of_ge P R (by omega)]
  exact congrArg R.node (by omega)

@[simp]
theorem pathRayNode_head (P : TypedPath d law) (R : TypedRay d law) :
    pathRayNode P R 0 = P.head := by
  rw [pathRayNode_of_lt P R P.nodes_length_pos]
  exact (TypedPath.head_eq_getElem P).symm

theorem pathRayNode_last (P : TypedPath d law) (R : TypedRay d law) :
    pathRayNode P R (P.nodes.length - 1) = P.last := by
  have hlast : P.nodes.length - 1 < P.nodes.length := by
    have hpos := P.nodes_length_pos
    omega
  rw [pathRayNode_of_lt P R hlast]
  exact (List.getLast_eq_getElem P.ne_nil).symm

/-- Disjointness is sufficient for injective positions of the concatenation. -/
theorem pathRayNode_positions_injective
    (P : TypedPath d law) (R : TypedRay d law)
    (hdisj : PathRayDisjoint P R) :
    Function.Injective (fun n => (pathRayNode P R n).1) := by
  intro i j hij
  dsimp only at hij
  by_cases hi : i < P.nodes.length
  · by_cases hj : j < P.nodes.length
    · rw [pathRayNode_of_lt P R hi, pathRayNode_of_lt P R hj] at hij
      have hpositions :
          (P.nodes.map Prod.fst)[i]'(by simpa only [List.length_map] using hi) =
            (P.nodes.map Prod.fst)[j]'(by simpa only [List.length_map] using hj) := by
        simpa only [List.getElem_map] using hij
      exact (P.nodup.getElem_inj_iff).mp hpositions
    · rw [pathRayNode_of_lt P R hi,
        pathRayNode_of_ge P R (n := j) (by omega)] at hij
      exact False.elim
        (hdisj _ (TypedWord.mem_positions.mpr
          ⟨P.nodes[i]'hi, List.getElem_mem hi, rfl⟩) _ hij)
  · by_cases hj : j < P.nodes.length
    · rw [pathRayNode_of_ge P R (n := i) (by omega),
        pathRayNode_of_lt P R hj] at hij
      exact False.elim
        (hdisj _ (TypedWord.mem_positions.mpr
          ⟨P.nodes[j]'hj, List.getElem_mem hj, rfl⟩) _ hij.symm)
    · rw [pathRayNode_of_ge P R (n := i) (by omega),
        pathRayNode_of_ge P R (n := j) (by omega)] at hij
      have hsub := R.injective hij
      omega

/-- The input paths supply all consecutive positive bonds except the new seam. -/
theorem pathRayNode_step
    (P : TypedPath d law) (R : TypedRay d law)
    (hseam : PositiveRouteStep law P.last (R.node 0))
    (n : ℕ) :
    PositiveRouteStep law (pathRayNode P R n) (pathRayNode P R (n + 1)) := by
  by_cases hnext : n + 1 < P.nodes.length
  · rw [pathRayNode_of_lt P R (n := n) (by omega),
      pathRayNode_of_lt P R hnext]
    exact P.chain.getElem n hnext
  · by_cases hcur : n < P.nodes.length
    · have hn : n = P.nodes.length - 1 := by omega
      have hsucc : n + 1 = P.nodes.length := by omega
      have hlast : pathRayNode P R n = P.last := by
        rw [hn, pathRayNode_last]
      have hfirst : pathRayNode P R (n + 1) = R.node 0 := by
        rw [hsucc, pathRayNode_of_ge P R le_rfl, Nat.sub_self]
      rw [hlast, hfirst]
      exact hseam
    · rw [pathRayNode_of_ge P R (n := n) (by omega),
        pathRayNode_of_ge P R (n := n + 1) (by omega)]
      have hshift :
          n + 1 - P.nodes.length = (n - P.nodes.length) + 1 := by
        omega
      rw [hshift]
      exact R.step _

/-- General finite-path/ray concatenation. -/
def concatPathRay (P : TypedPath d law) (R : TypedRay d law)
    (hdisj : PathRayDisjoint P R)
    (hseam : PositiveRouteStep law P.last (R.node 0)) :
    TypedRay d law where
  node := pathRayNode P R
  injective := pathRayNode_positions_injective P R hdisj
  step := pathRayNode_step P R hseam

@[simp]
theorem concatPathRay_node (P : TypedPath d law) (R : TypedRay d law)
    (hdisj : PathRayDisjoint P R)
    (hseam : PositiveRouteStep law P.last (R.node 0)) (n : ℕ) :
    (concatPathRay P R hdisj hseam).node n = pathRayNode P R n := rfl

theorem concatPathRay_node_prefix
    (P : TypedPath d law) (R : TypedRay d law)
    (hdisj : PathRayDisjoint P R)
    (hseam : PositiveRouteStep law P.last (R.node 0))
    {n : ℕ} (hn : n < P.nodes.length) :
    (concatPathRay P R hdisj hseam).node n = P.nodes[n]'hn :=
  pathRayNode_of_lt P R hn

theorem concatPathRay_node_tail
    (P : TypedPath d law) (R : TypedRay d law)
    (hdisj : PathRayDisjoint P R)
    (hseam : PositiveRouteStep law P.last (R.node 0)) (n : ℕ) :
    (concatPathRay P R hdisj hseam).node (P.nodes.length + n) = R.node n :=
  pathRayNode_tail P R n

/-- Section 2.2's exact finite/infinite concatenation criterion:
the prescribed concatenated sequence is a ray iff the inputs are disjoint
and the last finite node has a positive bond to the first infinite node. -/
theorem concatPathRay_criterion (P : TypedPath d law) (R : TypedRay d law) :
    (∃ Q : TypedRay d law, Q.node = pathRayNode P R) ↔
      PathRayDisjoint P R ∧ PositiveRouteStep law P.last (R.node 0) := by
  constructor
  · rintro ⟨Q, hQ⟩
    constructor
    · intro x hx n hxn
      rcases TypedWord.mem_positions.mp hx with ⟨a, ha, hax⟩
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
      have hcollision : (Q.node i).1 = (Q.node (P.nodes.length + n)).1 := by
        rw [hQ, pathRayNode_of_lt P R hi, pathRayNode_tail P R n, hia, hax]
        exact hxn
      have hindex := Q.injective hcollision
      omega
    · have hstep := Q.step (P.nodes.length - 1)
      have hsucc : P.nodes.length - 1 + 1 = P.nodes.length + 0 := by
        have hpos := P.nodes_length_pos
        omega
      rw [hQ, pathRayNode_last, hsucc, pathRayNode_tail] at hstep
      exact hstep
  · rintro ⟨hdisj, hseam⟩
    exact ⟨concatPathRay P R hdisj hseam, rfl⟩

/-- The same exact criterion stated directly on the concatenated stream. -/
theorem pathRayNode_simplePositive_iff
    (P : TypedPath d law) (R : TypedRay d law) :
    (Function.Injective (fun n => (pathRayNode P R n).1) ∧
      ∀ n, PositiveRouteStep law
        (pathRayNode P R n) (pathRayNode P R (n + 1))) ↔
      PathRayDisjoint P R ∧ PositiveRouteStep law P.last (R.node 0) := by
  constructor
  · intro h
    apply (concatPathRay_criterion P R).mp
    exact
      ⟨{ node := pathRayNode P R
         injective := h.1
         step := h.2 }, rfl⟩
  · rintro ⟨hdisj, hseam⟩
    exact ⟨pathRayNode_positions_injective P R hdisj,
      pathRayNode_step P R hseam⟩

end PathRayConcatenation


/-! ## Concrete limitations of existence -/

namespace RayPriorityExample

/-- Boolean glue labels interact exactly when they agree. -/
def matchingBoolLaw : Model.InteractionLaw Bool :=
  ⟨fun a b => if a = b then 1 else 0, fun a b => by simp [eq_comm]⟩

/-- The preferred tile: all four ports are true. -/
def lowTile : TileType 2 Bool := fun _ => true

/-- The other tile differs only on its horizontal ports. -/
def highTile : TileType 2 Bool :=
  fun e => if e.axis = 0 then false else true

/-- A two-tile inventory, with the lower rank assigned to lowTile. -/
def delayedRank : TileRank Bool where
  inventory := {lowTile, highTile}
  rank t := if t (⟨0, .positive⟩ : Direction 2) = true then 0 else 1
  injOn := by
    intro s hs t ht hst
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;>
      rcases ht with rfl | rfl <;>
      simp_all [lowTile, highTile]

theorem delayedRank_inventory_finite : delayedRank.inventory.Finite := by
  simp [delayedRank]

/-- On the vertical ray, the sole less-preferred tile occurs at n + 2. -/
def delayedNode (n k : ℕ) : Node 2 Bool :=
  (ATAM.Paths.Example.col (k : ℤ),
    if k = n + 2 then highTile else lowTile)

/-- Both tile types expose the same vertical glue. -/
theorem delayedNode_vertical
    (n k : ℕ) (e : Direction 2) (he : e.axis = 1) :
    (delayedNode n k).2 e = true := by
  by_cases h : k = n + 2
  · simp [delayedNode, h, highTile, he]
  · simp [delayedNode, h, lowTile]

/-- An infinite simple path under the matching-glue law. -/
def delayedRay (n : ℕ) : TypedRay 2 matchingBoolLaw where
  node := delayedNode n
  injective := by
    intro i j h
    have hy := congrFun h (1 : Fin 2)
    have hcast : (i : ℤ) = (j : ℤ) := by
      simpa [delayedNode, ATAM.Paths.Example.col] using hy
    omega
  step := by
    intro k
    refine ⟨⟨1, .negative⟩, ?_, ?_⟩
    · funext j
      fin_cases j <;>
        simp [delayedNode, ATAM.Paths.Example.col, Position.translate,
          Direction.step, AxisSign.coefficient] <;>
        omega
    · change 0 < matchingBoolLaw.strength
        ((delayedNode n (k + 1)).2 (⟨1, .negative⟩ : Direction 2))
        ((delayedNode n k).2 (⟨1, .positive⟩ : Direction 2))
      rw [delayedNode_vertical n (k + 1) _ rfl,
        delayedNode_vertical n k _ rfl]
      decide

theorem delayedRay_inventory (n k : ℕ) :
    ((delayedRay n).node k).2 ∈ delayedRank.inventory := by
  change (if k = n + 2 then highTile else lowTile) ∈
    ({lowTile, highTile} : Set (TileType 2 Bool))
  split_ifs <;> simp

def delayedSequence (n : ℕ) : NodeSequence Bool :=
  rayNodeSequence (delayedRay n).node

def delayedFamily : Set (NodeSequence Bool) :=
  Set.range delayedSequence

/-- Distinct delay parameters give distinct rays. -/
theorem delayedSequence_injective : Function.Injective delayedSequence := by
  intro n m h
  by_contra hnm
  have hplus : n + 2 ≠ m + 2 := by omega
  have hh := congrArg
    (fun A : NodeSequence Bool =>
      (A (n + 2)).map
        (fun a => a.2 (⟨0, .positive⟩ : Direction 2))) h
  simp [delayedSequence, rayNodeSequence, delayedRay, delayedNode,
    hnm, hplus, lowTile, highTile] at hh

/-- Every member has a strictly better successor, decided by tile rank. -/
theorem delayedSequence_step (ε : AxisSign) (n : ℕ) :
    SequencePriority ε delayedRank
      (delayedSequence n) (delayedSequence (n + 1)) := by
  refine ⟨n + 2, ?_, delayedNode n (n + 2),
    delayedNode (n + 1) (n + 2), rfl, rfl, ?_⟩
  · intro i hi
    have hn : i ≠ n + 2 := by omega
    have hm : i ≠ n + 1 + 2 := by omega
    simp [delayedSequence, rayNodeSequence, delayedRay, delayedNode, hn, hm]
  · right
    refine ⟨rfl, ?_⟩
    have hn : n + 2 ≠ n + 1 + 2 := by omega
    simp [delayedNode, hn, delayedRank, lowTile, highTile]

/-- This family meets every comparison-domain condition, including prefix-freeness. -/
theorem delayedFamily_domain :
    SequencePriorityDomain delayedRank delayedFamily where
  noGaps := by
    rintro A ⟨n, rfl⟩ i j a hij hj
    exact ⟨(delayedRay n).node i, rfl⟩
  two_nodes := by
    rintro A ⟨n, rfl⟩
    exact ⟨(delayedRay n).node 1, rfl⟩
  simple := by
    rintro A ⟨n, rfl⟩ i j a b ha hb hab
    have ha' : (delayedRay n).node i = a := Option.some.inj ha
    have hb' : (delayedRay n).node j = b := Option.some.inj hb
    apply (delayedRay n).injective
    show ((delayedRay n).node i).1 = ((delayedRay n).node j).1
    rw [ha', hb']
    exact hab
  adjacent := by
    rintro A ⟨n, rfl⟩ i a b ha hb
    have ha' : (delayedRay n).node i = a := Option.some.inj ha
    have hb' : (delayedRay n).node (i + 1) = b := Option.some.inj hb
    rw [← ha', ← hb']
    obtain ⟨e, he, _⟩ := (delayedRay n).step i
    exact Adjacent.symm ⟨e, he.symm⟩
  inventory := by
    rintro A ⟨n, rfl⟩ i a ha
    have ha' : (delayedRay n).node i = a := Option.some.inj ha
    rw [← ha']
    exact delayedRay_inventory n i
  firstTwo := by
    rintro A ⟨n, rfl⟩ B ⟨m, rfl⟩ i hi
    rfl
  nonPrefix := by
    rintro A ⟨n, rfl⟩ B ⟨m, rfl⟩ hp
    funext k
    exact (hp k ((delayedRay n).node k) rfl).symm

theorem delayedFamily_infinite : delayedFamily.Infinite :=
  Set.infinite_range_of_injective delayedSequence_injective

/-- Infinite families need not have a priority-greatest member, even with a
finite inventory and a valid prefix-free family of rays. -/
theorem delayedFamily_no_greatest (ε : AxisSign) :
    ¬∃ q, IsSequencePriorityGreatest ε delayedRank delayedFamily q := by
  rintro ⟨q, hq, hmax⟩
  rcases hq with ⟨n, rfl⟩
  have hsucc := delayedSequence_step ε n
  have hne : delayedSequence (n + 1) ≠ delayedSequence n := by
    intro h
    have hn := delayedSequence_injective h
    omega
  have hback :=
    hmax (delayedSequence (n + 1)) ⟨n + 1, rfl⟩ hne
  exact sequencePriority_asymm hsucc hback

/-! ### Even a finite family needs the literal non-prefix qualification -/

/-- Two initial tiles of an actual matching-glue path. -/
def shortPath : TypedPath 2 matchingBoolLaw :=
  (delayedRay 1).prefixPath 1

/-- Its three-tile extension. -/
def longPath : TypedPath 2 matchingBoolLaw :=
  (delayedRay 1).prefixPath 2

def shortSequence : NodeSequence Bool :=
  finiteNodeSequence shortPath.nodes

def longSequence : NodeSequence Bool :=
  finiteNodeSequence longPath.nodes

def prefixFamily : Set (NodeSequence Bool) :=
  {shortSequence, longSequence}

theorem shortPath_length : shortPath.nodes.length = 2 := by decide

theorem longPath_length : longPath.nodes.length = 3 := by decide

theorem prefixPaths_same_initial_edge :
    (shortPath.nodes.map Prod.fst).take 2 =
      (longPath.nodes.map Prod.fst).take 2 := rfl

theorem short_long_prefix :
    SequencePrefix shortSequence longSequence := by
  change SequencePrefix (finiteNodeSequence shortPath.nodes)
    (finiteNodeSequence longPath.nodes)
  apply (sequencePrefix_finite_iff _ _).mpr
  exact ⟨[(ATAM.Paths.Example.col 2, lowTile)], rfl⟩

theorem shortSequence_ne_longSequence : shortSequence ≠ longSequence := by
  intro h
  have hh := congrFun h 2
  change none = some (ATAM.Paths.Example.col 2, lowTile) at hh
  cases hh

theorem prefixFamily_finite : prefixFamily.Finite := by
  simp [prefixFamily]

theorem prefixFamily_nonempty : prefixFamily.Nonempty :=
  ⟨shortSequence, by simp [prefixFamily]⟩

/-- The literal relation leaves proper-prefix pairs incomparable.
Finiteness and a common initial edge alone do not fix this. -/
theorem prefixFamily_no_greatest (ε : AxisSign) :
    ¬∃ q, IsSequencePriorityGreatest ε delayedRank prefixFamily q := by
  rintro ⟨q, hq, hmax⟩
  simp only [prefixFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · have h :=
      hmax longSequence (by simp [prefixFamily])
        (Ne.symm shortSequence_ne_longSequence)
    exact (sequencePriority_not_prefix h).2 short_long_prefix
  · have h :=
      hmax shortSequence (by simp [prefixFamily])
        shortSequence_ne_longSequence
    exact (sequencePriority_not_prefix h).1 short_long_prefix

end RayPriorityExample

end MRW20
end Tile
