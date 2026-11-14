/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# Round 3, logical core item 3: the delay transducer of the quarter turn

ROUND3 §6.12 and `the Round-3 design note` §1, §5 ("Lean").  The quarter turn lays the
word as a pitch-32 column by DELAY passes.  An *output* DELAY pass is a delay-by-one transducer
on the row: output bit `j` is input bit `j − 1`, station 0 receives the filler `0`, the row keeps
its length `L` (`L_bits` of ROUND3 §0.3) and the bit that falls off the east end is deposited in
the column.  The pass is *final* when every bit before the falling bit is `0`.

The three word-level/arithmetic facts listed in the design are proved here for every word and
every `m`:

1. `shiftIter_eq_delayRow`: after `m ≤ L` output passes the row is `0^m w[0..L−1−m]`.
2. `final_iff`: given the header `w[0] = 1`, the final test on the row of output `m < L` fires
   iff `m = L − 1` — the word is its own ruler (termination T2).  `fallen_bit` says output `m`
   deposits `w[L−1−m]`, so the column is the word reversed and the final deposit is the
   header (`fallen_final`).
3. The phase schedule `p_m = ⌈32m/17⌉`: `offset_le` (`r_m ∈ [0,16]`), `offset_eq`
   (`r_m = 2m mod 17`), `phasePass_add17` (period 17 ↦ 32), `offset_of_phase` (the offset is a
   function of the phase `p_m mod 32`), `phasePass_strictMono` (at most one output per pass),
   and `oy_eq` (`OY_m = y_0 + 17 + 32m`: bit pitch exactly 32 from row pitch 17).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.DelayTransducer

/-! ## The delay-by-one transducer -/

/-- One output DELAY pass on a row: filler `0` at station 0, every other bit moved one station
east, the last bit falls off (it is `fallen`). -/
def shift (u : List Bool) : List Bool := false :: u.dropLast

/-- The bit that falls off the east end during an output pass on row `u` (none on an empty
row). -/
def fallen (u : List Bool) : Option Bool := u.getLast?

/-- The final test of a pass on row `u`: every bit before the falling bit is `0`. -/
def finalTest (u : List Bool) : Bool := u.dropLast.all fun b => !b

/-- The row after `m` output passes, as the design states it: `0^m w[0..L−1−m]`. -/
def delayRow (m : ℕ) (w : List Bool) : List Bool :=
  List.replicate m false ++ w.take (w.length - m)

theorem length_delayRow (m : ℕ) (w : List Bool) (hm : m ≤ w.length) :
    (delayRow m w).length = w.length := by
  simp [delayRow, List.length_take]; omega

theorem dropLast_take (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    (w.take k).dropLast = w.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; omega

/-- The row that the pass of output `m` reads, with its last bit removed. -/
theorem dropLast_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    (delayRow m w).dropLast = List.replicate m false ++ w.take (w.length - 1 - m) := by
  unfold delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.dropLast_append_of_ne_nil hne, dropLast_take _ _ (by omega)]
  congr 2; omega

/-- One output pass takes the row of output `m` to the row of output `m + 1`. -/
theorem shift_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    shift (delayRow m w) = delayRow (m + 1) w := by
  unfold shift
  rw [dropLast_delayRow m w hm]
  simp [delayRow, List.replicate_succ]
  omega

/-- **Fact 1 (shifted word).**  After `m ≤ L` output passes the row is `0^m w[0..L−1−m]`. -/
theorem shiftIter_eq_delayRow (w : List Bool) (m : ℕ) (hm : m ≤ w.length) :
    shift^[m] w = delayRow m w := by
  induction m with
  | zero => simp [delayRow]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih (by omega), shift_delayRow m w (by omega)]

/-- Output `m` deposits the input bit `w[L−1−m]`: the column is the word reversed. -/
theorem fallen_bit (w : List Bool) (m : ℕ) (hm : m < w.length) :
    fallen (delayRow m w) = w[w.length - 1 - m]? := by
  unfold fallen delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_getElem?, List.length_take,
    List.getElem?_take]
  rw [if_pos (by omega)]
  congr 1; omega

/-- **Fact 2 (final key).**  If the header bit is `1`, the final test on the row of output
`m < L` fires exactly at `m = L − 1`; no earlier output pass can be final.  The only bit that can
stand before an all-zero prefix at the last station is the header. -/
theorem final_iff (w : List Bool) (hw : w.head? = some true) (m : ℕ) (hm : m < w.length) :
    finalTest (delayRow m w) = true ↔ m = w.length - 1 := by
  unfold finalTest
  rw [dropLast_delayRow m w hm]
  simp only [List.all_append, List.all_replicate, Bool.not_false, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, h⟩
    by_contra hne
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hm
      | cons b w' => exact ⟨b, w', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have hk : (true :: w').length - 1 - m = (w'.length - m - 1) + 1 := by
      simp only [List.length_cons] at hne hm ⊢; omega
    have := h true (by rw [hk, List.take_succ_cons]; simp)
    simp at this
  · intro h
    refine ⟨by cases m <;> simp, ?_⟩
    have : w.length - 1 - m = 0 := by omega
    simp [this]

/-- The final pass deposits the header `1`. -/
theorem fallen_final (w : List Bool) (hw : w.head? = some true) (hL : 0 < w.length) :
    fallen (delayRow (w.length - 1) w) = some true := by
  rw [fallen_bit w _ (by omega)]
  have : w.length - 1 - (w.length - 1) = 0 := by omega
  rw [this, ← List.head?_eq_getElem?, hw]

/-! ## The phase schedule -/

/-- The pass in which output `m` happens: `p_m = ⌈32m/17⌉`. -/
def phasePass (m : ℕ) : ℕ := (32 * m + 16) / 17

/-- The deposit offset of output `m`: `r_m = 17 p_m − 32 m`. -/
def offset (m : ℕ) : ℕ := 17 * phasePass m - 32 * m

/-- `p_m` is the ceiling of `32m/17`. -/
theorem phasePass_ceil (m : ℕ) : 32 * m ≤ 17 * phasePass m ∧ 17 * phasePass m < 32 * m + 17 := by
  unfold phasePass; omega

/-- **Fact 3a.**  `r_m ∈ [0,16]`. -/
theorem offset_le (m : ℕ) : offset m ≤ 16 := by
  unfold offset phasePass; omega

/-- `r_m = 2m mod 17` (since `−32 ≡ 2 mod 17`): each value `0..16` once per 17 outputs. -/
theorem offset_eq (m : ℕ) : offset m = (2 * m) % 17 := by
  unfold offset phasePass; omega

/-- Seventeen outputs take exactly 32 passes. -/
theorem phasePass_add17 (m : ℕ) : phasePass (m + 17) = phasePass m + 32 := by
  unfold phasePass; omega

/-- At most one output per pass, and consecutive outputs are one or two passes apart. -/
theorem phasePass_strictMono (m : ℕ) :
    phasePass m < phasePass (m + 1) ∧ phasePass (m + 1) ≤ phasePass m + 2 := by
  unfold phasePass; omega

/-- Decomposition along the period: `p_m = 32 ⌊m/17⌋ + p_{m mod 17}`. -/
theorem phasePass_decomp (m : ℕ) : phasePass m = 32 * (m / 17) + phasePass (m % 17) := by
  unfold phasePass; omega

/-- Within one period the output passes are distinct phases. -/
theorem phasePass_inj_period :
    ∀ j < 17, ∀ j' < 17, phasePass j = phasePass j' → j = j' := by decide

/-- The offset is a function of the phase `φ = p_m mod 32` alone, so it can be carried as a
finite controller value in the key (never in the word). -/
theorem offset_of_phase (m m' : ℕ) (h : phasePass m % 32 = phasePass m' % 32) :
    offset m = offset m' := by
  have hlt : ∀ j < 17, phasePass j < 32 := by decide
  have e : ∀ n, phasePass n % 32 = phasePass (n % 17) := by
    intro n
    rw [phasePass_decomp n]
    have := hlt (n % 17) (Nat.mod_lt _ (by omega))
    omega
  rw [e, e] at h
  have hj := phasePass_inj_period _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
  rw [offset_eq, offset_eq]
  omega

/-- The rotated station origin of output `m`: pass `p_m` sits at `y_0 + 17 p_m`, and the
deposit is placed `17 − r_m` above it. -/
def oy (y0 : ℤ) (m : ℕ) : ℤ := y0 + 17 * (phasePass m : ℤ) + (17 - (offset m : ℤ))

/-- **Fact 3b.**  `OY_m = y_0 + 17 + 32m`: the column has bit pitch exactly 32 while every pass
keeps row pitch 17. -/
theorem oy_eq (y0 : ℤ) (m : ℕ) : oy y0 m = y0 + 17 + 32 * (m : ℤ) := by
  have h1 := phasePass_ceil m
  have h2 : ((offset m : ℕ) : ℤ) = 17 * (phasePass m : ℤ) - 32 * (m : ℤ) := by
    unfold offset; push_cast [Nat.cast_sub h1.1]; ring
  unfold oy; rw [h2]; ring

/-- Number of DELAY passes for an `L`-bit row: `P(L) = p_{L−1} + 1`. -/
def delayPasses (L : ℕ) : ℕ := phasePass (L - 1) + 1

/-- The design's counts for n = 1, 2, 3 (`L_bits` = 79, 181, 331). -/
theorem delayPasses_values :
    delayPasses 79 = 148 ∧ delayPasses 181 = 340 ∧ delayPasses 331 = 623 := by
  decide

#print axioms shiftIter_eq_delayRow
#print axioms fallen_bit
#print axioms final_iff
#print axioms fallen_final
#print axioms offset_le
#print axioms offset_eq
#print axioms offset_of_phase
#print axioms phasePass_strictMono
#print axioms oy_eq

end Tile.Section4.Round3.DelayTransducer
