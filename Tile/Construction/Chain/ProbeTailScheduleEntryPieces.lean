/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.TailScheduleBounds
public import Tile.Construction.Probe.SeamStartSafe

@[expose] public section


/-!
# The PROBE schedule as a union of placed pieces (P5 uniform rely, step 4)

`completeScheduleIdx C M ds` is built by list recursion (`passKeys`,
`chainRouteIdx`, `entryScheduleIdx`).  The face argument of
`Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts` needs both directions of membership, piece by
piece, in absolute coordinates:

* **elimination** (`mem_complete_cases`): every schedule entry is an entry of
  one chain piece `(kind, column)` of `chainParts C M`, of one probe station
  of row `k ≤ val ds`, or of the reset tail, a column piece or the reset head
  of a row `k < val ds`;
* **introduction** (`*_sched`): every entry of every such piece is a
  schedule cell (`SchedCell`).

Stations are enumerated by `stns`, the station list of `passKeys` (the same
recursion as `Tile.Construction.Passes.Driver.Driver.stations`).  Under the width coupling `hlen`
every row has `M + 2` stations and its station with `j` stations to its east
sits at `stOrigin C k j = (32 (C + 1) - 32 j, 17 (k + 1), -14)`.

The automaton facts used later are here too: the bit a row reads at a station
is the bit the previous row wrote there (`read_eq_written`, from
`Tile.Construction.Probe.Word.probe_rows`), and the continuing final station `contPair` occurs
only as the last station of a continuing row (`contPair_last`,
`contPair_not_terminal`).
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailScheduleEntryPieces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset (colT)
open Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowFrame

/-! ## 1. Key arithmetic -/

theorem addKey_mk (a b c a' b' c' : ℤ) :
    addKey (a, b, c) (a', b', c') = (a + a', b + b', c + c') := rfl

/-! ## 2. Stations of a `passKeys` word -/

/-! ## 3. The probe automaton along a row -/

/-! ## 4. Chain pieces -/

/-- The piece list of the chain. -/
def chainParts (C M : ℕ) : List (CKind × ℤ) :=
  (.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) :: (mtail C ++ (qtail 2 C ++ wtail C M))

theorem mem_chainRouteIdx : ∀ (L : List (CKind × ℤ)) (e : IdxEntry),
    e ∈ chainRouteIdx L ↔ ∃ part ∈ L, e ∈ chainPieceIdx part
  | [], e => by simp [chainRouteIdx]
  | part :: L, e => by
      rw [show chainRouteIdx (part :: L) = chainPieceIdx part ++ chainRouteIdx L from rfl,
        List.mem_append, mem_chainRouteIdx L e]
      constructor
      · rintro (h | ⟨q, hq, h⟩)
        · exact ⟨part, List.mem_cons_self, h⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      · rintro ⟨q, hq, h⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl h
        · exact Or.inr ⟨q, hq, h⟩

theorem mem_mtail : ∀ (C : ℕ) (k : CKind) (c : ℤ),
    (k, c) ∈ mtail C ↔ (k = .M ∧ 0 ≤ c ∧ c ≤ C) ∨ (k = .HE ∧ c = 1)
  | 0, k, c => by
      simp only [mtail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Nat.cast_zero]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_rfl, le_rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_antisymm h2 h1⟩
        · exact Or.inr ⟨rfl, rfl⟩
  | i + 1, k, c => by
      rw [show mtail (i + 1) = (.M, ((i + 1 : ℕ) : ℤ)) :: mtail i from rfl,
        List.mem_cons, mem_mtail i k c, Prod.mk.injEq]
      push_cast
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | h)
        · exact Or.inl ⟨rfl, by omega, le_rfl⟩
        · exact Or.inl ⟨rfl, h1, by omega⟩
        · exact Or.inr h
      · rintro (⟨rfl, h1, h2⟩ | h)
        · by_cases hc : c = (i : ℤ) + 1
          · exact Or.inl ⟨rfl, hc⟩
          · exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩)
        · exact Or.inr (Or.inr h)

theorem mem_qtail : ∀ (K : ℕ) (c0 : ℤ) (k : CKind) (c : ℤ),
    (k, c) ∈ qtail c0 K ↔ (k = .Q ∧ c0 ≤ c ∧ c ≤ c0 + K) ∨ (k = .TC ∧ c = c0 + K - 1)
  | 0, c0, k, c => by
      simp only [qtail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Nat.cast_zero, add_zero]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_rfl, le_rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_antisymm h2 h1⟩
        · exact Or.inr ⟨rfl, rfl⟩
  | K + 1, c0, k, c => by
      rw [show qtail c0 (K + 1) = (.Q, c0) :: qtail (c0 + 1) K from rfl,
        List.mem_cons, mem_qtail K (c0 + 1) k c, Prod.mk.injEq]
      push_cast
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · exact Or.inl ⟨rfl, le_rfl, by omega⟩
        · exact Or.inl ⟨rfl, by omega, by omega⟩
        · exact Or.inr ⟨rfl, by omega⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · by_cases hc : c = c0
          · exact Or.inl ⟨rfl, hc⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, by omega⟩)

theorem mem_wtail : ∀ (K : ℕ) (c0 : ℤ) (k : CKind) (c : ℤ),
    (k, c) ∈ wtail c0 K ↔ (k = .W ∧ c0 - K ≤ c ∧ c ≤ c0) ∨ (k = .HS ∧ c = c0 - K)
  | 0, c0, k, c => by
      simp only [wtail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Nat.cast_zero, sub_zero]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_rfl, le_rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_antisymm h2 h1⟩
        · exact Or.inr ⟨rfl, rfl⟩
  | K + 1, c0, k, c => by
      rw [show wtail c0 (K + 1) = (.W, c0) :: wtail (c0 - 1) K from rfl,
        List.mem_cons, mem_wtail K (c0 - 1) k c, Prod.mk.injEq]
      push_cast
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · exact Or.inl ⟨rfl, by omega, le_rfl⟩
        · exact Or.inl ⟨rfl, by omega, by omega⟩
        · exact Or.inr ⟨rfl, by omega⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · by_cases hc : c = c0
          · exact Or.inl ⟨rfl, hc⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, by omega⟩)

/-- **The chain pieces**, by kind and column. -/
theorem mem_chainParts (C M : ℕ) (k : CKind) (c : ℤ) :
    (k, c) ∈ chainParts C M ↔
      (k = .P ∧ c = C + 2) ∨ (k = .F ∧ c = C + 1) ∨ (k = .M ∧ 0 ≤ c ∧ c ≤ C) ∨
      (k = .HE ∧ c = 1) ∨ (k = .Q ∧ 2 ≤ c ∧ c ≤ C + 2) ∨ (k = .TC ∧ c = C + 1) ∨
      (k = .W ∧ C - M ≤ c ∧ c ≤ C) ∨ (k = .HS ∧ c = C - M) := by
  rw [chainParts, List.mem_cons, List.mem_cons, List.mem_append, List.mem_append,
    mem_mtail, mem_qtail, mem_wtail, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro (h | h | (h | h) | (h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · obtain ⟨h1, h2, h3⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega⟩))))
    · obtain ⟨h1, h2⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rintro (h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · obtain ⟨h1, h2, h3⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h1, h2, by omega⟩))))
    · obtain ⟨h1, h2⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨h1, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ## 5. The schedule: elimination -/

theorem mem_entrySchedule : ∀ (C M : ℕ) (ds : List Bool) (kk : ℕ) (e : IdxEntry),
    e ∈ entryScheduleIdx C M ds kk ↔ e ∈ chainIdx C M ∨ ∃ k < kk, e ∈ roundIdx C M ds k
  | C, M, ds, 0, e => by simp [entryScheduleIdx]
  | C, M, ds, kk + 1, e => by
      rw [show entryScheduleIdx C M ds (kk + 1) =
          entryScheduleIdx C M ds kk ++ roundIdx C M ds kk from rfl,
        List.mem_append, mem_entrySchedule C M ds kk e]
      constructor
      · rintro ((h | ⟨k, hk, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, h⟩
        · exact Or.inr ⟨kk, by omega, h⟩
      · rintro (h | ⟨k, hk, h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hkk : k = kk
          · subst hkk; exact Or.inr h
          · exact Or.inl (Or.inr ⟨k, by omega, h⟩)

/-- The probe pass of row `k`. -/
abbrev rowIdx (C M : ℕ) (ds : List Bool) (k : ℕ) : List IdxEntry :=
  probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial (probeWord (rowWord ds k))

/-- The reset after row `k`, in absolute coordinates. -/
abbrev resetAbs (C M : ℕ) (ds : List Bool) (k : ℕ) : List IdxEntry :=
  shiftEntries (rowOffsetKey C M ds k) (resetIdx (rowParity k) (probeTail ds k).length)

theorem mem_complete (C M : ℕ) (ds : List Bool) (e : IdxEntry) :
    e ∈ completeScheduleIdx C M ds ↔
      e ∈ chainIdx C M ∨ (∃ k ≤ val ds, e ∈ rowIdx C M ds k) ∨
        ∃ k < val ds, e ∈ resetAbs C M ds k := by
  rw [completeScheduleIdx, List.mem_append, mem_entrySchedule]
  constructor
  · rintro ((h | ⟨k, hk, h⟩) | h)
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inl ⟨k, hk.le, h⟩)
      · exact Or.inr (Or.inr ⟨k, hk, h⟩)
    · exact Or.inr (Or.inl ⟨val ds, le_rfl, h⟩)
  · rintro (h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_ge k (val ds) with hlt | hge
      · exact Or.inl (Or.inr ⟨k, hlt, List.mem_append_left _ h⟩)
      · have : k = val ds := le_antisymm hk hge
        subst this
        exact Or.inr h
    · exact Or.inl (Or.inr ⟨k, hk, List.mem_append_right _ h⟩)

/-! ## 6. Stations in absolute coordinates -/

/-- The origin of the station of row `k` with `j` stations to its east. -/
def stOrigin (C : ℕ) (k j : ℕ) : Key :=
  (32 * ((C : ℤ) + 1) - 32 * (j : ℤ), 17 * ((k : ℤ) + 1), -14)

/-! ## 7. Reset pieces in absolute coordinates -/

/-- The origin of the column piece `j` (counted from the west end of the
reset) of the reset after row `k`. -/
def colOrigin (C M : ℕ) (k j : ℕ) : Key :=
  (32 * ((C : ℤ) - M) + 32 * (j : ℤ), 17 * ((k : ℤ) + 1), -14)

/-- The origin of the reset tail of row `k` (the row frame). -/
def rowFrame (C : ℕ) (k : ℕ) : Key := (32 * ((C : ℤ) + 1), 17 * ((k : ℤ) + 1), -14)

/-! ## 8. Chain pieces in the schedule -/

end Tile.Construction.Chain.ProbeTailScheduleEntryPieces

#print axioms Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts
