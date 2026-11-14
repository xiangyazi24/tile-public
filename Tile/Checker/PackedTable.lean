/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# Packed tables and chunked Boolean loops for kernel checks

Generated certificates over stocks of a few hundred thousand tile types cannot be
list literals: a kernel lookup in a list is linear in the index.  A *packed table*
stores fixed-width natural numbers bit-packed into the leaves of a balanced binary
tree of natural-number literals.  A lookup is one tree descent (logarithmic in the
number of leaves) followed by one shift and one remainder, all of which the kernel
evaluates with its arbitrary-precision arithmetic.  No soundness is needed: every
generated table is simply *defined* as such a lookup function, and every fact about
it is decided by the kernel.

The definitions are written for the kernel, not for the compiler: recursors instead
of pattern matching, `cond` on `Nat.ble` instead of `if` on a decidable proposition,
and the raw `Nat` operations the kernel evaluates natively.  They are therefore
`noncomputable` (the code generator does not support recursors); they are only ever
evaluated by `decide +kernel`.

`allFrom f i n` checks `f` on the `n` indices starting at `i`; `allFrom_chunks`
assembles a check on `[0, K * B)` from `K` separately decided chunks of size `B`,
so that one kernel run never has to traverse the whole range.  `sumFrom` is the
matching chunked sum.
-/

set_option autoImplicit false

namespace Tile.Checker.PackedTable

/-- A balanced binary tree whose leaves are natural-number literals. -/
inductive NTree where
  | leaf (v : ℕ)
  | node (l r : NTree)

/-- The leaf at index `i` of a tree whose left subtree holds `h` leaves (a power of
two, halved at each level). -/
noncomputable def NTree.get (t : NTree) : ℕ → ℕ → ℕ :=
  NTree.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun v _ _ => v)
    (fun _ _ gl gr h i => cond (Nat.ble h i) (gr (Nat.div h 2) (Nat.sub i h)) (gl (Nat.div h 2) i))
    t

/-- A packed table: entries of `width` bits, `per` entries per leaf, `half` leaves in
the left subtree of the root, `mask = 2 ^ width`. -/
structure Packed where
  tree : NTree
  half : ℕ
  width : ℕ
  per : ℕ
  mask : ℕ

/-- Entry `i` of a packed table. -/
noncomputable def Packed.get (P : Packed) (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (P.tree.get P.half (Nat.div i P.per)) (Nat.mul P.width (Nat.mod i P.per)))
    P.mask

/-! ## Raw `Nat` operations

Checkers are written with the raw `Nat` functions; these lemmas translate them. -/

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := ble_iff (a + 1) b

theorem not_beq_iff (a b : ℕ) : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [Bool.not_false, true_iff]
    intro hab
    rw [hab, Nat.beq_refl] at h
    exact absurd h (by decide)
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_not]
    exact Nat.eq_of_beq_eq_true h

theorem beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← not_beq_iff]; cases Nat.beq a b <;> simp

theorem raw_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem raw_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem raw_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem raw_div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem raw_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

/-! ## Chunked loops -/

/-- `allFrom f i n`: `f` holds (as a Boolean) at `i, i + 1, …, i + n - 1`. -/
noncomputable def allFrom (f : ℕ → Bool) (i n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k acc => and (f (Nat.add i k)) acc) n

theorem allFrom_zero (f : ℕ → Bool) (i : ℕ) : allFrom f i 0 = true := rfl

theorem allFrom_succ (f : ℕ → Bool) (i n : ℕ) :
    allFrom f i (n + 1) = (f (i + n) && allFrom f i n) := rfl

theorem allFrom_spec (f : ℕ → Bool) (i n : ℕ) :
    allFrom f i n = true ↔ ∀ j, i ≤ j → j < i + n → f j = true := by
  induction n with
  | zero => simp only [allFrom_zero, true_iff]; intro j h1 h2; omega
  | succ n ih =>
      rw [allFrom_succ, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h0, h⟩ j hj1 hj2
        rcases Nat.lt_or_ge j (i + n) with hlt | hge
        · exact h j hj1 hlt
        · rw [show j = i + n by omega]; exact h0
      · intro h
        exact ⟨h (i + n) (by omega) (by omega), fun j hj1 hj2 => h j hj1 (by omega)⟩

theorem allFrom_of (f : ℕ → Bool) (i n : ℕ) (h : allFrom f i n = true) :
    ∀ j, i ≤ j → j < i + n → f j = true :=
  (allFrom_spec f i n).1 h

/-- A check on `[0, n)` from one kernel run. -/
theorem allFrom_zero_of (f : ℕ → Bool) (n : ℕ) (h : allFrom f 0 n = true) :
    ∀ j, j < n → f j = true :=
  fun j hj => allFrom_of f 0 n h j (Nat.zero_le j) (by omega)

/-- A check on `[0, K * B)` from `K` chunk checks of size `B`. -/
theorem allFrom_chunks (f : ℕ → Bool) (B K : ℕ)
    (h : ∀ k, k < K → allFrom f (k * B) B = true) :
    ∀ j, j < K * B → f j = true := by
  intro j hj
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp at hj
    · exact hB
  have hk : j / B < K := by
    rw [Nat.div_lt_iff_lt_mul hB]
    exact hj
  apply allFrom_of f _ _ (h (j / B) hk) j
  · exact Nat.div_mul_le_self j B
  · have := Nat.lt_div_mul_add (a := j) hB
    linarith

/-- A check on `[0, n)` from chunk checks of size `B` covering it. -/
theorem allFrom_cover (f : ℕ → Bool) (B K n : ℕ) (hn : n ≤ K * B)
    (h : ∀ k, k < K → allFrom f (k * B) B = true) :
    ∀ j, j < n → f j = true :=
  fun j hj => allFrom_chunks f B K h j (by omega)

/-- A check on `[0, n)` from `K` full chunks of size `B` and one last chunk of size `r`. -/
theorem allFrom_cover_last (f : ℕ → Bool) (B K r n : ℕ) (hn : n ≤ K * B + r)
    (h : ∀ k, k < K → allFrom f (k * B) B = true) (hl : allFrom f (K * B) r = true) :
    ∀ j, j < n → f j = true := by
  intro j hj
  rcases Nat.lt_or_ge j (K * B) with hlt | hge
  · exact allFrom_chunks f B K h j hlt
  · exact allFrom_of f _ _ hl j hge (by omega)

/-- The sum of `f` over `[i, i + n)`. -/
noncomputable def sumFrom (f : ℕ → ℕ) (i n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add (f (Nat.add i k)) acc) n

theorem sumFrom_zero (f : ℕ → ℕ) (i : ℕ) : sumFrom f i 0 = 0 := rfl

theorem sumFrom_succ (f : ℕ → ℕ) (i n : ℕ) :
    sumFrom f i (n + 1) = f (i + n) + sumFrom f i n := rfl

theorem sumFrom_eq (f : ℕ → ℕ) (i n : ℕ) :
    sumFrom f i n = ∑ j ∈ Finset.range n, f (i + j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFrom_succ, ih, Finset.sum_range_succ, add_comm]

/-- A sum over `[0, K * B)` is the sum of its `K` chunk sums. -/
theorem sumFrom_chunks (f : ℕ → ℕ) (B : ℕ) :
    ∀ K, sumFrom f 0 (K * B) = ∑ k ∈ Finset.range K, sumFrom f (k * B) B := by
  intro K
  induction K with
  | zero => rw [Nat.zero_mul]; rfl
  | succ K ih =>
      rw [Finset.sum_range_succ, ← ih, sumFrom_eq, sumFrom_eq, sumFrom_eq, Nat.succ_mul,
        Finset.sum_range_add]
      simp only [Nat.zero_add]

/-- A sum over `[i, i + len * B)` from a list of chunk sums. -/
theorem sumFrom_of_chunks (f : ℕ → ℕ) (B : ℕ) (cs : List ℕ)
    (h : ∀ k (hk : k < cs.length), sumFrom f (k * B) B = cs[k]) :
    sumFrom f 0 (cs.length * B) = cs.sum := by
  rw [sumFrom_chunks]
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih =>
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.sum_append,
        List.sum_singleton]
      congr 1
      · apply ih
        intro k hk
        rw [h k (by simp; omega), List.getElem_append_left hk]
      · rw [h cs.length (by simp), List.getElem_append_right (le_refl _)]
        simp

end Tile.Checker.PackedTable
