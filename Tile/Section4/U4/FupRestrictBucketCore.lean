/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPPieceGenerated

@[expose] public section


/-! Numeric range buckets give a linear-size certificate of row-code uniqueness. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FupRestrictBucketCore

/-- Check a short consecutive range of quotient buckets. -/
def bucketCheck (xs : List Nat) (width lo count : Nat) : Bool :=
  (List.range' lo count).all fun k =>
    decide ((xs.filter fun x => x / width == k).Nodup)

theorem bucketCheck_sound (xs : List Nat) (width lo count k : Nat)
    (h : bucketCheck xs width lo count = true)
    (hlo : lo ≤ k) (hhi : k < lo + count) :
    (xs.filter fun x => x / width == k).Nodup := by
  have hk := List.all_eq_true.mp h k
    (List.mem_range'_1.mpr ⟨hlo, hhi⟩)
  exact of_decide_eq_true hk

/-- A duplicate numeric code belongs to the same quotient bucket twice. -/
theorem nodup_of_quotient_buckets (xs : List Nat) (width buckets : Nat)
    (hbound : ∀ x ∈ xs, x / width < buckets)
    (hchecked : ∀ k, k < buckets →
      (xs.filter fun x => x / width == k).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      apply List.nodup_cons.mpr
      constructor
      · intro hx
        have hk : x / width < buckets := hbound x (by simp)
        have hbucket := hchecked (x / width) hk
        have hfilter :
            ((x :: rest).filter fun y => y / width == x / width) =
              x :: (rest.filter fun y => y / width == x / width) := by
          simp
        rw [hfilter] at hbucket
        have hnot : x ∉ rest.filter (fun y => y / width == x / width) := by
          exact (List.nodup_cons.mp hbucket).1
        apply hnot
        exact List.mem_filter.mpr ⟨hx, by simp⟩
      · apply ih
        · intro y hy
          exact hbound y (by simp [hy])
        · intro k hk
          exact (hchecked k hk).sublist
            ((List.sublist_cons_self x rest).filter fun y => y / width == k)

end Tile.Section4.U4.FupRestrictBucketCore

#print axioms Tile.Section4.U4.FupRestrictBucketCore.nodup_of_quotient_buckets
#print axioms Tile.Section4.U4.FupRestrictBucketCore.bucketCheck_sound
