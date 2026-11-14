/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChainData

@[expose] public section


/-!
# Reducing a `sepX` check to the cells that can clash

`sepX bad L1 L2` compares every cell of `L1` with every cell of `L2`, although two cells
can only clash when their `y`, `z` and `x mod 32` agree.  Here each cell has a numeric key
built from those three coordinates, each list a bit mask of its keys, and `sepX_of_filter`
reduces the check to the cells whose key occurs in the other list.  The filtered lists are
short, so the kernel performs a linear pass instead of the quadratic comparison.  Two
distinct cells may share a key; that only makes the filter keep them, never drop them.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverChain

/-- A number determined by `y`, `z` and `x mod 32` of a cell. -/
def clashKey (c : Cell) : ℕ :=
  (c.1 % 32).toNat + 32 * (c.2.2 + 8).toNat + 1024 * (c.2.1 + 64).toNat

/-- The bit mask of the keys of a list of cells. -/
def clashMask (L : List Cell) : ℕ := L.foldl (fun m c => m ||| 2 ^ clashKey c) 0

theorem testBit_foldl_of_testBit (k : ℕ) : ∀ (L : List Cell) (m : ℕ), m.testBit k = true →
    (L.foldl (fun m c => m ||| 2 ^ clashKey c) m).testBit k = true
  | [], _, h => h
  | _ :: L, _, h => testBit_foldl_of_testBit k L _ (by rw [Nat.testBit_or, h, Bool.true_or])

theorem testBit_foldl_of_mem : ∀ (L : List Cell) (m : ℕ) {c : Cell}, c ∈ L →
    (L.foldl (fun m c => m ||| 2 ^ clashKey c) m).testBit (clashKey c) = true
  | _ :: L, _, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact testBit_foldl_of_testBit _ L _
          (by rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true])
      · exact testBit_foldl_of_mem L _ h

theorem testBit_clashMask {L : List Cell} {c : Cell} (h : c ∈ L) :
    (clashMask L).testBit (clashKey c) = true :=
  testBit_foldl_of_mem L 0 h

/-- Cells that clash have the same key. -/
theorem clashKey_eq {p q : Cell} (hy : p.2.1 = q.2.1) (hz : p.2.2 = q.2.2)
    (hx : (p.1 - q.1) % 32 = 0) : clashKey p = clashKey q := by
  have h : p.1 % 32 = q.1 % 32 := by omega
  simp only [clashKey, h, hy, hz]

/-- **`sepX` reduced to the cells that can clash.** -/
theorem sepX_of_filter {bad : ℤ → Bool} {L1 L2 : List Cell}
    (h : sepX bad (L1.filter fun p => (clashMask L2).testBit (clashKey p))
      (L2.filter fun q => (clashMask L1).testBit (clashKey q)) = true) :
    sepX bad L1 L2 = true := by
  unfold sepX at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro p hp
  rw [List.all_eq_true]
  intro q hq
  by_cases hc : (decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hy, hz⟩, hx⟩, -⟩ := hc
    have hk := clashKey_eq hy hz hx
    have hp' : p ∈ L1.filter fun p => (clashMask L2).testBit (clashKey p) :=
      List.mem_filter.mpr ⟨hp, by rw [hk]; exact testBit_clashMask hq⟩
    have hq' : q ∈ L2.filter fun q => (clashMask L1).testBit (clashKey q) :=
      List.mem_filter.mpr ⟨hq, by rw [← hk]; exact testBit_clashMask hp⟩
    exact List.all_eq_true.mp (h p hp') q hq'
  · simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr hc

end Tile.Section4.Round3.PassDriverChain
