/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Encoding.BindingMatrix

/-!
# Ordered side lists for the Figure-13 selector

The repaired Figure-13 binding matrix already assigns one marker to every
candidate tile id.  A physical selector consumes one owner/direction row in
candidate order, so this file exposes that row as a small semantic interface
and proves its complete order structure.

No scheduling assumption is introduced.  The final theorem instead states a
finite choice principle: every nonfinal positive binder is marked `binds`, and
after any predicate has discarded all such earlier binders, the unskippable
`finalBind` entry is the unique remaining positive choice.
-/

namespace Tile
namespace Section4
namespace Encoding
namespace BindingMatrix

open Simulation

/-! ## 1. The canonical candidate-ordered row -/

/-- The side list read by a serialized selector.  This is a transparent alias
of `rowMarkers`, so there is only one marker semantics: candidate `i` occupies
list position `i`, and candidates range from `0` to `|T|-1`. -/
abbrev sideList (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) : List Marker :=
  rowMarkers code owner slot

/-- A side list has exactly one entry for every candidate tile id. -/
@[simp]
theorem length_sideList (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) :
    (sideList code owner slot).length = code.tiles.length := by
  simp [sideList, rowMarkers]

/-- Looking up position `candidate` in a side list recovers the binding-matrix
marker for that candidate.  This is the bridge used by later physical readers. -/
theorem getElem?_sideList (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ)
    (hcandidate : candidate < code.tiles.length) :
    (sideList code owner slot)[candidate]? =
      some (markerAt code owner slot candidate) := by
  simp [sideList, rowMarkers, hcandidate]

/-! ## 2. Empty rows and existence of a final marker

The first two results turn the visually read `n ... n` and `... f ...`
patterns into exact finite statements about the target glue physics.
-/

/-- Every marker in a side list is `noBind` exactly when no in-range candidate
binds positively on that side.  Both directions use the candidate-order map,
so the result also rules out missing or extraneous marker positions. -/
theorem sideList_all_noBind_iff (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) :
    (∀ marker ∈ sideList code owner slot, marker = .noBind) ↔
      ∀ candidate, candidate < code.tiles.length →
        ¬ PositivelyBinds code owner slot candidate := by
  constructor
  · intro hall candidate hcandidate
    have hmem : markerAt code owner slot candidate ∈
        sideList code owner slot := by
      exact List.mem_map.mpr
        ⟨candidate, List.mem_range.mpr hcandidate, rfl⟩
    exact (markerAt_eq_noBind_iff code owner slot candidate).1
      (hall _ hmem)
  · intro hnone marker hmarker
    simp only [sideList, rowMarkers, List.mem_map, List.mem_range] at hmarker
    rcases hmarker with ⟨candidate, hcandidate, rfl⟩
    exact markerAt_eq_noBind_of_no_binder code owner slot hnone hcandidate

/-- The finite set of candidate ids whose opposite faces bind positively.
The range bound makes the finite candidate domain explicit; `PositivelyBinds`
itself rejects every out-of-range owner or candidate id. -/
def bindingCandidates (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) : Finset ℕ :=
  (Finset.range code.tiles.length).filter
    (PositivelyBinds code owner slot)

/-- Membership in `bindingCandidates` is precisely in-range positive binding. -/
@[simp]
theorem mem_bindingCandidates_iff (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    candidate ∈ bindingCandidates code owner slot ↔
      candidate < code.tiles.length ∧
        PositivelyBinds code owner slot candidate := by
  simp [bindingCandidates]

/-- A `finalBind` marker occurs in the side list exactly when the side has at
least one positive binder.  For the reverse implication, the proof selects the
maximum element of the finite binding-candidate set and applies the semantic
characterization of `finalBind`. -/
theorem finalBind_mem_sideList_iff (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) :
    .finalBind ∈ sideList code owner slot ↔
      ∃ candidate, candidate < code.tiles.length ∧
        PositivelyBinds code owner slot candidate := by
  constructor
  · intro hfinal
    simp only [sideList, rowMarkers, List.mem_map, List.mem_range] at hfinal
    rcases hfinal with ⟨candidate, hcandidate, hmarker⟩
    have hpositive : PositivelyBinds code owner slot candidate :=
      (markerAt_eq_finalBind_iff code owner slot candidate).1 hmarker |>.1
    exact ⟨candidate, hcandidate, hpositive⟩
  · rintro ⟨candidate, hcandidate, hpositive⟩
    let binders := bindingCandidates code owner slot
    have hnonempty : binders.Nonempty := by
      refine ⟨candidate, ?_⟩
      simpa [binders] using
        (show candidate ∈ bindingCandidates code owner slot from
          (mem_bindingCandidates_iff code owner slot candidate).2
            ⟨hcandidate, hpositive⟩)
    let final := binders.max' hnonempty
    have hfinalMem : final ∈ binders := binders.max'_mem hnonempty
    have hfinalData : final < code.tiles.length ∧
        PositivelyBinds code owner slot final := by
      simpa [binders] using
        (mem_bindingCandidates_iff code owner slot final).1
          (by simpa [binders] using hfinalMem)
    have hnoLater : ∀ later, final < later →
        later < code.tiles.length →
        ¬ PositivelyBinds code owner slot later := by
      intro later hlt hlater hbind
      have hlaterMem : later ∈ binders := by
        simpa [binders] using
          (mem_bindingCandidates_iff code owner slot later).2
            ⟨hlater, hbind⟩
      have hle : later ≤ final := by
        exact binders.le_max' later hlaterMem
      exact (not_lt_of_ge hle) hlt
    have hmarker : markerAt code owner slot final = .finalBind :=
      (markerAt_eq_finalBind_iff code owner slot final).2
        ⟨hfinalData.2, hnoLater⟩
    simp only [sideList, rowMarkers, List.mem_map, List.mem_range]
    exact ⟨final, hfinalData.1, hmarker⟩

/-! ## 3. The unique greatest binding candidate -/

/-- `GreatestBinder` packages the order-theoretic meaning of Figure 13's
`finalBind`: the candidate is in range, binds, and dominates every other
in-range binding candidate. -/
def GreatestBinder (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) : Prop :=
  candidate < code.tiles.length ∧
    PositivelyBinds code owner slot candidate ∧
    ∀ other, other < code.tiles.length →
      PositivelyBinds code owner slot other → other ≤ candidate

/-- At an in-range candidate, carrying `finalBind` is equivalent to being the
greatest positive binder.  The proof merely converts "no larger binder" into
the corresponding maximum property in the linear order on natural ids. -/
theorem markerAt_eq_finalBind_iff_greatestBinder
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot)
    (candidate : ℕ) (hcandidate : candidate < code.tiles.length) :
    markerAt code owner slot candidate = .finalBind ↔
      GreatestBinder code owner slot candidate := by
  rw [markerAt_eq_finalBind_iff]
  constructor
  · rintro ⟨hpositive, hnoLater⟩
    refine ⟨hcandidate, hpositive, ?_⟩
    intro other hother hotherPositive
    by_contra hnotLe
    exact (hnoLater other (Nat.lt_of_not_ge hnotLe) hother) hotherPositive
  · rintro ⟨_, hpositive, hgreatest⟩
    refine ⟨hpositive, ?_⟩
    intro later hlater hlaterRange hlaterPositive
    exact (not_lt_of_ge (hgreatest later hlaterRange hlaterPositive)) hlater

/-- Two in-range `finalBind` markers must occupy the same candidate index.
Each is a positive binder and each claims that no larger positive binder
exists, so trichotomy leaves equality as the only possibility. -/
theorem finalBind_index_unique (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) {left right : ℕ}
    (hleftRange : left < code.tiles.length)
    (hrightRange : right < code.tiles.length)
    (hleft : markerAt code owner slot left = .finalBind)
    (hright : markerAt code owner slot right = .finalBind) :
    left = right := by
  have hleftGreatest :=
    (markerAt_eq_finalBind_iff_greatestBinder code owner slot left hleftRange).1
      hleft
  have hrightGreatest :=
    (markerAt_eq_finalBind_iff_greatestBinder code owner slot right hrightRange).1
      hright
  exact Nat.le_antisymm
    (hrightGreatest.2.2 left hleftRange hleftGreatest.2.1)
    (hleftGreatest.2.2 right hrightRange hrightGreatest.2.1)

/-- A side has a positive binder exactly when it has a unique in-range
`finalBind` index.  This combines finite existence with maximum uniqueness and
is the preferred interface for consumers that need the distinguished index. -/
theorem existsUnique_finalBind_index_iff
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot) :
    (∃! final, final < code.tiles.length ∧
      markerAt code owner slot final = .finalBind) ↔
      ∃ candidate, candidate < code.tiles.length ∧
        PositivelyBinds code owner slot candidate := by
  constructor
  · rintro ⟨final, ⟨hfinalRange, hfinal⟩, _⟩
    exact ⟨final, hfinalRange,
      ((markerAt_eq_finalBind_iff code owner slot final).1 hfinal).1⟩
  · intro hexists
    have hmem := (finalBind_mem_sideList_iff code owner slot).2 hexists
    simp only [sideList, rowMarkers, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨final, hfinalRange, hfinal⟩
    refine ⟨final, ⟨hfinalRange, hfinal⟩, ?_⟩
    intro other hother
    exact finalBind_index_unique code owner slot hother.1 hfinalRange
      hother.2 hfinal

/-! ## 4. Marker normal form around the maximum -/

/-- Around an in-range `finalBind` index, the row has an exact normal form.
Before the maximum, a candidate is marked `binds` exactly when it binds;
strictly after the maximum, every in-range candidate is marked `noBind`.
Nonbinding candidates before the maximum may of course also be `noBind`. -/
theorem marker_normal_form_around_finalBind
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot)
    {final : ℕ} (hfinalRange : final < code.tiles.length)
    (hfinal : markerAt code owner slot final = .finalBind) :
    (∀ candidate, candidate < final →
      (markerAt code owner slot candidate = .binds ↔
        PositivelyBinds code owner slot candidate)) ∧
    (∀ candidate, final < candidate →
      candidate < code.tiles.length →
        markerAt code owner slot candidate = .noBind) := by
  have hfinalData :=
    (markerAt_eq_finalBind_iff code owner slot final).1 hfinal
  constructor
  · intro candidate hcandidate
    rw [markerAt_eq_binds_iff]
    constructor
    · exact And.left
    · intro hpositive
      refine ⟨hpositive, ?_⟩
      exact ⟨final, Finset.mem_range.mpr hfinalRange,
        hcandidate, hfinalData.1⟩
  · intro candidate hcandidate hcandidateRange
    apply (markerAt_eq_noBind_iff code owner slot candidate).2
    exact hfinalData.2 candidate hcandidate hcandidateRange

/-! ## 5. Finite serialized choice and the fallback marker -/

/-- A candidate remains available after a finite skip decision when it is an
in-range positive binder and either has the unskippable `finalBind` marker or
has not been skipped.  The definition models only finite list filtering, not a
scheduler or a fairness policy. -/
def AvailableAfterSkipping (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (skipped : ℕ → Prop) (candidate : ℕ) : Prop :=
  candidate < code.tiles.length ∧
    PositivelyBinds code owner slot candidate ∧
    (markerAt code owner slot candidate = .finalBind ∨
      ¬ skipped candidate)

/-- The selector's finite choice law.  Any in-range positive binder distinct
from the final index is a legitimate `binds` choice.  For every skip predicate
that discards all such earlier binders, the `finalBind` candidate is the unique
remaining available positive choice.  This is a list theorem and asserts no
liveness or fairness property of an assembly schedule. -/
theorem nonfinal_choice_and_forced_final_fallback
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot)
    {final : ℕ} (hfinalRange : final < code.tiles.length)
    (hfinal : markerAt code owner slot final = .finalBind) :
    (∀ selected, selected < code.tiles.length → selected ≠ final →
      PositivelyBinds code owner slot selected →
        markerAt code owner slot selected = .binds) ∧
    ∀ skipped : ℕ → Prop,
      (∀ candidate, candidate < final →
        PositivelyBinds code owner slot candidate → skipped candidate) →
      ∃! choice, AvailableAfterSkipping code owner slot skipped choice := by
  have hnormal := marker_normal_form_around_finalBind code owner slot
    hfinalRange hfinal
  have hgreatest :=
    (markerAt_eq_finalBind_iff_greatestBinder code owner slot final
      hfinalRange).1 hfinal
  refine ⟨?_, ?_⟩
  · intro selected hselectedRange hselectedNe hpositive
    have hselectedLe : selected ≤ final :=
      hgreatest.2.2 selected hselectedRange hpositive
    have hselectedLt : selected < final :=
      lt_of_le_of_ne hselectedLe hselectedNe
    exact (hnormal.1 selected hselectedLt).2 hpositive
  · intro skipped hskip
    have hfinalPositive : PositivelyBinds code owner slot final :=
      ((markerAt_eq_finalBind_iff code owner slot final).1 hfinal).1
    refine ⟨final, ⟨hfinalRange, hfinalPositive, Or.inl hfinal⟩, ?_⟩
    intro choice hchoice
    have hchoiceLe : choice ≤ final :=
      hgreatest.2.2 choice hchoice.1 hchoice.2.1
    rcases Nat.lt_or_eq_of_le hchoiceLe with hchoiceLt | rfl
    · have hchoiceMarker :
          markerAt code owner slot choice = .binds :=
        (hnormal.1 choice hchoiceLt).2 hchoice.2.1
      have hchoiceSkipped := hskip choice hchoiceLt hchoice.2.1
      rcases hchoice.2.2 with hwrongFinal | hnotSkipped
      · rw [hchoiceMarker] at hwrongFinal
        cases hwrongFinal
      · exact False.elim (hnotSkipped hchoiceSkipped)
    · rfl

/-! ## 6. Worked-example side regression -/

/-- Figure 12's type-1 north side binds candidates `1`, `2`, and `4`, with
candidate `4` carrying the final marker.  This regression is the row used by
the paper's serialized selector example. -/
theorem figure12_t1_north_sideList :
    sideList figure12Code 1 .north =
      [.noBind, .binds, .binds, .noBind, .finalBind] := by
  decide

end BindingMatrix
end Encoding
end Section4
end Tile
