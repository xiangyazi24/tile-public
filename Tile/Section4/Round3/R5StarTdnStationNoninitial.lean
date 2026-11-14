/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TdnStructJ
public import Tile.Section4.Round3.R5Lift1J

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdnStationNoninitial

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-- The four fixed original TDN station shapes have no `lo _ 3` receiving input
after the genuine first LU. -/
private theorem entsN_tail_no_lo3 (p b : Bool) :
    ((R5TdnStructJ.entsN p b).tail.all fun en =>
      (R5Lift1J.inLab en != R5Lift1J.LL.lo false 3) &&
      (R5Lift1J.inLab en != R5Lift1J.LL.lo true 3)) = true := by
  cases p <;> cases b <;> decide +kernel

/-- A positive-index lookup lies in the tail of the annotated station. -/
private theorem mem_tail_of_getElem?_succ {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i + 1]? = some x) : x ∈ l.tail := by
  rw [← List.getElem?_tail] at h
  exact List.mem_of_getElem? h

/-- The genuine first LU at index 0 is the only `lo _ 3` receiver of an original
TDN station; every positive-index annotated entry receives something else. -/
theorem station_noninitial_ne_lo3 (p b : Bool) (i : Nat) (hi : 0 < i)
    (en : R5Lift1J.Ent) (current : (R5TdnStructJ.entsN p b)[i]? = some en) :
    ∀ q : Bool, R5Lift1J.inLab en ≠ R5Lift1J.LL.lo q 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have htail : en ∈ (R5TdnStructJ.entsN p b).tail :=
    mem_tail_of_getElem?_succ current
  have hall := List.all_eq_true.mp (entsN_tail_no_lo3 p b) en htail
  obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hall
  intro q
  cases q
  · simpa [bne_iff_ne] using hf
  · simpa [bne_iff_ne] using ht

#check @station_noninitial_ne_lo3
#print axioms station_noninitial_ne_lo3
#check @entsN_tail_no_lo3

end Tile.Section4.Round3.R5StarTdnStationNoninitial
