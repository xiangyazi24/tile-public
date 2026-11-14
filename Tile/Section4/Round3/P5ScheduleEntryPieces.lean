/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5ScheduleBounds
public import Tile.Section4.Round3.ProbeSeamStartSafe

@[expose] public section


/-!
# The PROBE schedule as a union of placed pieces (P5 uniform rely, step 4)

`completeScheduleIdx C M ds` is built by list recursion (`passKeys`,
`chainRouteIdx`, `entryScheduleIdx`).  The face argument of
`P5ScheduleEntryContacts` needs both directions of membership, piece by
piece, in absolute coordinates:

* **elimination** (`mem_complete_cases`): every schedule entry is an entry of
  one chain piece `(kind, column)` of `chainParts C M`, of one probe station
  of row `k ≤ val ds`, or of the reset tail, a column piece or the reset head
  of a row `k < val ds`;
* **introduction** (`*_sched`): every entry of every such piece is a
  schedule cell (`SchedCell`).

Stations are enumerated by `stns`, the station list of `passKeys` (the same
recursion as `PassDriver.Driver.stations`).  Under the width coupling `hlen`
every row has `M + 2` stations and its station with `j` stations to its east
sits at `stOrigin C k j = (32 (C + 1) - 32 j, 17 (k + 1), -14)`.

The automaton facts used later are here too: the bit a row reads at a station
is the bit the previous row wrote there (`read_eq_written`, from
`ProbeWord.probe_rows`), and the continuing final station `contPair` occurs
only as the last station of a continuing row (`contPair_last`,
`contPair_not_terminal`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5ScheduleEntryPieces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset (colT)
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame

/-! ## 1. Key arithmetic -/

theorem addKey_mk (a b c a' b' c' : ℤ) :
    addKey (a, b, c) (a', b', c') = (a + a', b + b', c + c') := rfl

theorem key_ext {a b c a' b' c' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    ((a, b, c) : Key) = (a', b', c') := by
  subst h1 h2 h3; rfl

/-! ## 2. Stations of a `passKeys` word -/

/-- The stations of `passKeys`: state, read bit, and the rest of the word
(whose length is the station's distance from the east end). -/
def stns {State : Type} (step : State → Bool → State) :
    State → List Bool → List (State × Bool × List Bool)
  | _, [] => []
  | s, b :: w => (s, b, w) :: stns step (step s b) w

/-- `passKeys` is the union over its stations of the translated templates. -/
theorem mem_passKeys_iff {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    ∀ (s : State) (word : List Bool) (e : IdxEntry),
      e ∈ passKeys step template origin s word ↔
        ∃ t ∈ stns step s word, e ∈ shiftEntries (origin t.2.2.length) (template t.1 t.2.1)
  | s, [], e => by simp [passKeys, stns]
  | s, b :: rest, e => by
      rw [show passKeys step template origin s (b :: rest) =
          shiftEntries (origin rest.length) (template s b) ++
            passKeys step template origin (step s b) rest from rfl,
        List.mem_append, mem_passKeys_iff step template origin (step s b) rest e]
      constructor
      · rintro (h | ⟨t, ht, h⟩)
        · exact ⟨(s, b, rest), List.mem_cons_self, h⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
      · rintro ⟨t, ht, h⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl h
        · exact Or.inr ⟨t, ht, h⟩

/-- A station's rest is shorter than the word. -/
theorem stns_rest_lt {State : Type} (step : State → Bool → State) :
    ∀ (s : State) (word : List Bool) (t : State × Bool × List Bool),
      t ∈ stns step s word → t.2.2.length < word.length
  | _, [], _, h => by simp [stns] at h
  | s, b :: w, t, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := stns_rest_lt step (step s b) w t h
        simp only [List.length_cons]; omega

/-- Every distance from the east end below the word length has a station. -/
theorem stns_exists {State : Type} (step : State → Bool → State) :
    ∀ (s : State) (word : List Bool) (j : ℕ), j < word.length →
      ∃ t ∈ stns step s word, t.2.2.length = j
  | _, [], _, h => by simp at h
  | s, b :: w, j, h => by
      by_cases hj : j = w.length
      · exact ⟨(s, b, w), List.mem_cons_self, hj.symm⟩
      · have hj' : j < w.length := by simp only [List.length_cons] at h; omega
        obtain ⟨t, ht, hl⟩ := stns_exists step (step s b) w j hj'
        exact ⟨t, List.mem_cons_of_mem _ ht, hl⟩

/-! ## 3. The probe automaton along a row -/

/-- The PROBE6 step. -/
abbrev pstep : PState → Bool → PState := fun s b => (pdelta s b).2

theorem prun_length : ∀ (s : PState) (w : List Bool), (prun s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by
      show ((pdelta s b).1 :: (prun (pdelta s b).2 w).1).length = _
      simp [prun_length _ w]

/-- A station splits the word and the written word at the same place. -/
theorem stns_split : ∀ (s : PState) (w : List Bool) (t : PState × Bool × List Bool),
    t ∈ stns pstep s w →
      (∃ pre, w = pre ++ t.2.1 :: t.2.2) ∧
      (∃ pre, (prun s w).1 = pre ++ (pdelta t.1 t.2.1).1 :: (prun (pdelta t.1 t.2.1).2 t.2.2).1) ∧
      (prun s w).2 = (prun (pdelta t.1 t.2.1).2 t.2.2).2
  | _, [], _, h => by simp [stns] at h
  | s, b :: w, t, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩, rfl⟩
      · obtain ⟨⟨pre, hp⟩, ⟨pre', hp'⟩, hend⟩ := stns_split (pstep s b) w t h
        refine ⟨⟨b :: pre, by rw [hp]; rfl⟩, ⟨(pdelta s b).1 :: pre', ?_⟩, hend⟩
        show (pdelta s b).1 :: (prun (pdelta s b).2 w).1 = _
        rw [show (pdelta s b).2 = pstep s b from rfl, hp']
        rfl

/-- Two splittings of one list with equally long suffixes pick the same
element. -/
theorem elem_eq_of_split {l a b u v : List Bool} {x y : Bool}
    (h1 : l = a ++ x :: u) (h2 : l = b ++ y :: v) (hl : u.length = v.length) : x = y := by
  have hab : a.length = b.length := by
    have e1 := congrArg List.length h1
    have e2 := congrArg List.length h2
    simp only [List.length_append, List.length_cons] at e1 e2
    omega
  rw [h1] at h2
  have := (List.append_inj h2 hab).2
  exact (List.cons.inj this).1

/-- **The bit row `k + 1` reads at a station is the bit row `k` wrote there.** -/
theorem read_eq_written (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds)
    (t : PState × Bool × List Bool) (ht : t ∈ stns pstep pInitial (probeWord (rowWord ds (k + 1))))
    (t' : PState × Bool × List Bool) (ht' : t' ∈ stns pstep pInitial (probeWord (rowWord ds k)))
    (hj : t.2.2.length = t'.2.2.length) :
    t.2.1 = (pdelta t'.1 t'.2.1).1 := by
  obtain ⟨⟨pre, hp⟩, -, -⟩ := stns_split _ _ t ht
  obtain ⟨-, ⟨pre', hp'⟩, -⟩ := stns_split _ _ t' ht'
  rw [(probe_rows ds hds k hk.le).1] at hp'
  exact elem_eq_of_split hp hp' (by rw [prun_length, hj])

theorem pdelta_contPair : pdelta .p_E_b0_seen1_p00100 false = (false, pDone false) := by
  decide

theorem pdelta_pDone_false_BAD (b : Bool) : (pdelta (pDone false) b).2 = .p_BAD := by
  cases b <;> decide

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

/-- A chain piece's entries, from the local template. -/
theorem mem_chainPieceIdx (part : CKind × ℤ) (e : IdxEntry) :
    e ∈ chainPieceIdx part ↔
      ∃ u ∈ (chainTmpl part.1).map entryIdx, e = (addKey (col part.2) u.1, u.2) := by
  simp only [chainPieceIdx, List.mem_map, entryIdx]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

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

theorem sched_of_mem {C M : ℕ} {ds : List Bool} {e : IdxEntry}
    (h : e ∈ completeScheduleIdx C M ds) : SchedCell C M ds e.1 :=
  List.mem_map_of_mem h

/-! ## 6. Stations in absolute coordinates -/

/-- The origin of the station of row `k` with `j` stations to its east. -/
def stOrigin (C : ℕ) (k j : ℕ) : Key :=
  (32 * ((C : ℤ) + 1) - 32 * (j : ℤ), 17 * ((k : ℤ) + 1), -14)

/-- Entries of one station template. -/
abbrev stEs (p : Parity) (s : PState) (b : Bool) : List IdxEntry :=
  (pgeomK (pgeoOf p s b)).zip (pidx p s b)

theorem rowOffsetKey_eq (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) :
    rowOffsetKey C M ds k = (32 * ((C : ℤ) + 1), 17 * ((k : ℤ) + 1), -14) := by
  have hx := rowOffsetKey_x C M ds hlen k
  rcases h : rowOffsetKey C M ds k with ⟨x, y, z⟩
  rw [h] at hx
  simp only [rowOffsetKey, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  simp only at hx
  rw [hx]

/-- **Row entries by station.** -/
theorem mem_rowIdx (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry) :
    e ∈ rowIdx C M ds k ↔
      ∃ t ∈ stns pstep pInitial (probeWord (rowWord ds k)),
        ∃ u ∈ stEs (rowParity k) t.1 t.2.1,
          e = (addKey (stOrigin C k t.2.2.length) u.1, u.2) := by
  rw [rowIdx, probePassIdx, mem_passKeys_iff]
  have hv := rowOffsetKey_eq C M ds hlen k
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    simp only [shiftEntries, List.mem_map] at he
    obtain ⟨e1, ⟨u, hu, rfl⟩, rfl⟩ := he
    refine ⟨u, hu, ?_⟩
    rw [hv]
    rcases u with ⟨⟨ux, uy, uz⟩, ut⟩
    simp only [addKey, stOrigin, Prod.mk.injEq, and_true]
    refine ⟨by ring, by ring, by ring⟩
  · rintro ⟨t, ht, u, hu, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [shiftEntries, List.mem_map]
    refine ⟨(addKey (rowOffsetKey C M ds k) u.1, u.2), ⟨u, hu, rfl⟩, ?_⟩
    rw [hv]
    rcases u with ⟨⟨ux, uy, uz⟩, ut⟩
    simp only [addKey, stOrigin, Prod.mk.injEq, and_true]
    refine ⟨by ring, by ring, by ring⟩

/-- Every entry of a station template of a placed row is a schedule cell. -/
theorem station_sched (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k ≤ val ds)
    (t : PState × Bool × List Bool) (ht : t ∈ stns pstep pInitial (probeWord (rowWord ds k)))
    (u : IdxEntry) (hu : u ∈ stEs (rowParity k) t.1 t.2.1) :
    SchedCell C M ds (addKey (stOrigin C k t.2.2.length) u.1) := by
  have he : ((addKey (stOrigin C k t.2.2.length) u.1, u.2) : IdxEntry) ∈ rowIdx C M ds k :=
    (mem_rowIdx C M ds hlen k _).2 ⟨t, ht, u, hu, rfl⟩
  exact sched_of_mem ((mem_complete C M ds _).2 (Or.inr (Or.inl ⟨k, hk, he⟩)))

/-- Every row has a station at each distance `j ≤ M + 1` from its east end. -/
theorem row_station_exists (M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k j : ℕ) (hj : j ≤ M + 1) :
    ∃ t ∈ stns pstep pInitial (probeWord (rowWord ds k)), t.2.2.length = j :=
  stns_exists pstep pInitial _ j (by rw [row_length_of_coupling M ds hlen k]; omega)

theorem row_station_le (M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ)
    (t : PState × Bool × List Bool) (ht : t ∈ stns pstep pInitial (probeWord (rowWord ds k))) :
    t.2.2.length ≤ M + 1 := by
  have := stns_rest_lt pstep pInitial _ t ht
  rw [row_length_of_coupling M ds hlen k] at this
  omega

/-! ## 7. Reset pieces in absolute coordinates -/

theorem stns_replicate : ∀ (m : ℕ) (s : Bool) (t : Bool × Bool × List Bool),
    t ∈ stns (fun _ _ => false) s (List.replicate (m + 1) false) →
      t.2.2.length ≤ m ∧ t.1 = (if t.2.2.length = m then s else false)
  | 0, s, t, h => by
      simp only [List.replicate, stns, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      simp
  | m + 1, s, t, h => by
      rw [show List.replicate (m + 1 + 1) false = false :: List.replicate (m + 1) false from rfl,
        show stns (fun _ _ => false) s (false :: List.replicate (m + 1) false) =
          (s, false, List.replicate (m + 1) false) ::
            stns (fun _ _ => false) false (List.replicate (m + 1) false) from rfl] at h
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · obtain ⟨h1, h2⟩ := stns_replicate m false t h
        refine ⟨by omega, ?_⟩
        rw [h2]
        split_ifs <;> first | rfl | omega

theorem stns_replicate_exists : ∀ (m : ℕ) (s : Bool) (j : ℕ), j ≤ m →
    ((if j = m then s else false), false, List.replicate j false) ∈
      stns (fun _ _ => false) s (List.replicate (m + 1) false)
  | 0, s, j, h => by
      have : j = 0 := by omega
      subst this
      simp [stns]
  | m + 1, s, j, h => by
      rw [show List.replicate (m + 1 + 1) false = false :: List.replicate (m + 1) false from rfl,
        show stns (fun _ _ => false) s (false :: List.replicate (m + 1) false) =
          (s, false, List.replicate (m + 1) false) ::
            stns (fun _ _ => false) false (List.replicate (m + 1) false) from rfl]
      by_cases hj : j = m + 1
      · subst hj; simp
      · have h' := stns_replicate_exists m false j (by omega)
        rw [if_neg hj]
        apply List.mem_cons_of_mem
        split_ifs at h' <;> exact h'

/-- The origin of the column piece `j` (counted from the west end of the
reset) of the reset after row `k`. -/
def colOrigin (C M : ℕ) (k j : ℕ) : Key :=
  (32 * ((C : ℤ) - M) + 32 * (j : ℤ), 17 * ((k : ℤ) + 1), -14)

/-- The origin of the reset tail of row `k` (the row frame). -/
def rowFrame (C : ℕ) (k : ℕ) : Key := (32 * ((C : ℤ) + 1), 17 * ((k : ℤ) + 1), -14)

/-- The three reset pieces of row `k`, entry by entry. -/
theorem mem_resetAbs (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry) :
    e ∈ resetAbs C M ds k ↔
      (∃ u ∈ (resetTail (rowParity k)).map entryIdx, e = (addKey (rowFrame C k) u.1, u.2)) ∨
      (∃ j ≤ M + 1, ∃ u ∈ (colT (rowParity k) (decide (j = M + 1))).map entryIdx,
        e = (addKey (colOrigin C M k j) u.1, u.2)) ∨
      (∃ u ∈ (resetHead (rowParity k)).map entryIdx, e = (addKey (colOrigin C M k 0) u.1, u.2)) := by
  have hv := rowOffsetKey_eq C M ds hlen k
  have hn := tail_length_of_coupling M ds hlen k
  have hcols : ∀ e1 : IdxEntry,
      e1 ∈ resetColumnsIdx (rowParity k) (M + 1) true (List.replicate (M + 1 + 1) false) ↔
        ∃ j ≤ M + 1, ∃ u ∈ (colT (rowParity k) (decide (j = M + 1))).map entryIdx,
          e1 = (addKey (col (j : ℤ)) (addKey (col (-((M + 1 : ℕ) : ℤ))) u.1), u.2) := by
    intro e1
    show e1 ∈ passKeys (fun _ _ => false)
        (fun s _ => shiftEntries (col (-((M + 1 : ℕ) : ℤ))) ((colT (rowParity k) s).map entryIdx))
        (fun k => col k) true (List.replicate (M + 1 + 1) false) ↔ _
    rw [mem_passKeys_iff]
    constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨hle, hs⟩ := stns_replicate (M + 1) true t ht
      have hs' : t.1 = decide (t.2.2.length = M + 1) := by
        rw [hs]; by_cases h : t.2.2.length = M + 1 <;> simp [h]
      rw [hs'] at he
      obtain ⟨e2, he2, rfl⟩ := List.mem_map.mp he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he2
      exact ⟨t.2.2.length, hle, u, hu, rfl⟩
    · rintro ⟨j, hj, u, hu, rfl⟩
      refine ⟨_, stns_replicate_exists (M + 1) true j hj, ?_⟩
      have hs' : (if j = M + 1 then true else false) = decide (j = M + 1) := by
        by_cases h : j = M + 1 <;> simp [h]
      simp only [List.length_replicate]
      rw [hs']
      exact List.mem_map_of_mem (List.mem_map_of_mem hu)
  rw [resetAbs, hn, hv]
  unfold resetIdx
  rw [shiftEntries, List.mem_map]
  constructor
  · rintro ⟨e1, he1, rfl⟩
    rcases List.mem_append.mp he1 with he1 | hH
    · rcases List.mem_append.mp he1 with hT | hC
      · refine Or.inl ⟨e1, hT, ?_⟩
        rfl
      · obtain ⟨j, hj, u, hu, rfl⟩ := (hcols e1).1 hC
        refine Or.inr (Or.inl ⟨j, hj, u, hu, ?_⟩)
        rcases u with ⟨⟨ux, uy, uz⟩, ut⟩
        simp only [addKey, colOrigin, col, Prod.mk.injEq, and_true]
        push_cast
        refine ⟨by ring, by ring, by ring⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hH
      refine Or.inr (Or.inr ⟨u, hu, ?_⟩)
      rcases u with ⟨⟨ux, uy, uz⟩, ut⟩
      simp only [addKey, colOrigin, col, Prod.mk.injEq, and_true]
      push_cast
      refine ⟨by ring, by ring, by ring⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hu), rfl⟩
    · refine ⟨_, List.mem_append_left _ (List.mem_append_right _ ((hcols _).2 ⟨j, hj, u, hu, rfl⟩)), ?_⟩
      rcases u with ⟨⟨ux, uy, uz⟩, ut⟩
      simp only [addKey, colOrigin, col, Prod.mk.injEq, and_true]
      push_cast
      refine ⟨by ring, by ring, by ring⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem hu), ?_⟩
      rcases u with ⟨⟨ux, uy, uz⟩, ut⟩
      simp only [addKey, colOrigin, col, Prod.mk.injEq, and_true]
      push_cast
      refine ⟨by ring, by ring, by ring⟩

theorem reset_sched (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k < val ds)
    (e : IdxEntry) (he : e ∈ resetAbs C M ds k) : SchedCell C M ds e.1 :=
  sched_of_mem ((mem_complete C M ds e).2 (Or.inr (Or.inr ⟨k, hk, he⟩)))

theorem rtail_sched (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k < val ds)
    (u : IdxEntry) (hu : u ∈ (resetTail (rowParity k)).map entryIdx) :
    SchedCell C M ds (addKey (rowFrame C k) u.1) :=
  reset_sched C M ds hlen k hk _ ((mem_resetAbs C M ds hlen k _).2 (Or.inl ⟨u, hu, rfl⟩))

theorem col_sched (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k < val ds)
    (j : ℕ) (hj : j ≤ M + 1)
    (u : IdxEntry) (hu : u ∈ (colT (rowParity k) (decide (j = M + 1))).map entryIdx) :
    SchedCell C M ds (addKey (colOrigin C M k j) u.1) :=
  reset_sched C M ds hlen k hk _ ((mem_resetAbs C M ds hlen k _).2
    (Or.inr (Or.inl ⟨j, hj, u, hu, rfl⟩)))

theorem rhead_sched (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (hk : k < val ds)
    (u : IdxEntry) (hu : u ∈ (resetHead (rowParity k)).map entryIdx) :
    SchedCell C M ds (addKey (colOrigin C M k 0) u.1) :=
  reset_sched C M ds hlen k hk _ ((mem_resetAbs C M ds hlen k _).2 (Or.inr (Or.inr ⟨u, hu, rfl⟩)))

/-! ## 8. Chain pieces in the schedule -/

theorem chain_sched (C M : ℕ) (ds : List Bool) (k : CKind) (c : ℤ)
    (hkc : (k, c) ∈ chainParts C M) (u : IdxEntry) (hu : u ∈ (chainTmpl k).map entryIdx) :
    SchedCell C M ds (addKey (col c) u.1) := by
  have he : ((addKey (col c) u.1, u.2) : IdxEntry) ∈ chainIdx C M := by
    show _ ∈ chainRouteIdx (chainParts C M)
    rw [mem_chainRouteIdx]
    exact ⟨(k, c), hkc, (mem_chainPieceIdx (k, c) _).2 ⟨u, hu, rfl⟩⟩
  exact sched_of_mem ((mem_complete C M ds _).2 (Or.inl he))

/-- **Elimination**: every schedule entry is an entry of one placed piece. -/
theorem mem_complete_cases (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (e : IdxEntry)
    (he : e ∈ completeScheduleIdx C M ds) :
    (∃ k c, (k, c) ∈ chainParts C M ∧ ∃ u ∈ (chainTmpl k).map entryIdx,
        e = (addKey (col c) u.1, u.2)) ∨
    (∃ k ≤ val ds, ∃ t ∈ stns pstep pInitial (probeWord (rowWord ds k)),
        ∃ u ∈ stEs (rowParity k) t.1 t.2.1, e = (addKey (stOrigin C k t.2.2.length) u.1, u.2)) ∨
    (∃ k < val ds,
      (∃ u ∈ (resetTail (rowParity k)).map entryIdx, e = (addKey (rowFrame C k) u.1, u.2)) ∨
      (∃ j ≤ M + 1, ∃ u ∈ (colT (rowParity k) (decide (j = M + 1))).map entryIdx,
        e = (addKey (colOrigin C M k j) u.1, u.2)) ∨
      (∃ u ∈ (resetHead (rowParity k)).map entryIdx, e = (addKey (colOrigin C M k 0) u.1, u.2))) := by
  rcases (mem_complete C M ds e).1 he with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
  · have h' : e ∈ chainRouteIdx (chainParts C M) := h
    rw [mem_chainRouteIdx] at h'
    obtain ⟨⟨k, c⟩, hkc, hp⟩ := h'
    exact Or.inl ⟨k, c, hkc, (mem_chainPieceIdx (k, c) e).1 hp⟩
  · exact Or.inr (Or.inl ⟨k, hk, (mem_rowIdx C M ds hlen k e).1 h⟩)
  · exact Or.inr (Or.inr ⟨k, hk, (mem_resetAbs C M ds hlen k e).1 h⟩)

end Tile.Section4.Round3.P5ScheduleEntryPieces

#print axioms Tile.Section4.Round3.P5ScheduleEntryPieces.mem_complete_cases
#print axioms Tile.Section4.Round3.P5ScheduleEntryPieces.read_eq_written
#print axioms Tile.Section4.Round3.P5ScheduleEntryPieces.mem_chainParts
