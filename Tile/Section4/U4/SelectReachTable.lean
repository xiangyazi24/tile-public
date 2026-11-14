/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverBFGenerated
public import Tile.Section4.Round3.PassDriverBF1eGenerated
public import Tile.Section4.Round3.PassDriverBF2eGenerated
public import Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated

@[expose] public section


/-!
# The even SELECT tables never return below state `3`

Table facts behind `R5SelectConfine.Facts.reachNo` / `start3` (field 8, `take_last`, through
`R5SelectWorldFacts.StaticSel`), for the four even tables `BF`, `BF1e`, `BF2e`, `BF3e`
(`FamilySelect.evenData`):

* `keyOf_three`: state `3` (the SELECT start `H.sel`) is not live: `4 ≤ keyOf 3`;
* `step_ge_three`: a row from a non-live state `s ≥ 3` goes to a state `≥ 3`.

So the forward closure of `3` through non-live states (`R5SelectConfine.Reach`) misses `0`, `1`,
`2` (the Round3 adapter is an induction on `Reach`). Each table is checked in one linear kernel
pass (`zipCheck`, `decide +kernel`) that walks `keyTable` and `optTable` together.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SelectReachTable

open Tile.Section4.Round3.PassDriverSelect

/-- One pass over the states `s, s+1, …`: a non-live state `≥ 3` has all options `≥ 3`. -/
def zipCheck : ℕ → List ℕ → List (List (Bool × ℕ)) → Bool
  | _, [], _ => true
  | s, k :: ks, os =>
      (decide (s < 3) || decide (k < 4) ||
        ((os.getD 0 []).all (fun o => decide (3 ≤ o.2)) &&
          (os.getD 1 []).all (fun o => decide (3 ≤ o.2)))) &&
      zipCheck (s + 1) ks (os.drop 2)

theorem getD_drop_two (os : List (List (Bool × ℕ))) (m : ℕ) :
    (os.drop 2).getD m [] = os.getD (m + 2) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

theorem zipCheck_spec : ∀ (ks : List ℕ) (s : ℕ) (os : List (List (Bool × ℕ))),
    zipCheck s ks os = true → ∀ i, 3 ≤ s + i → 4 ≤ ks.getD i 0 →
      ∀ b : Bool, ∀ o ∈ os.getD (2 * i + b.toNat) [], 3 ≤ o.2
  | [], _, _, _, i, _, hk => by simp at hk
  | k :: ks, s, os, h, i, hs, hk => by
      simp only [zipCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h
      obtain ⟨hhead, htail⟩ := h
      cases i with
      | zero =>
        simp only [List.getD_cons_zero] at hk
        rcases hhead with (h1 | h1) | ⟨h0, h1⟩
        · omega
        · omega
        · intro b o ho
          cases b
          · exact h0 o (by simpa using ho)
          · exact h1 o (by simpa using ho)
      | succ j =>
        simp only [List.getD_cons_succ] at hk
        intro b o ho
        have ho' : o ∈ (os.drop 2).getD (2 * j + b.toNat) [] := by
          rw [getD_drop_two]
          have : 2 * j + b.toNat + 2 = 2 * (j + 1) + b.toNat := by omega
          rw [this]
          exact ho
        exact zipCheck_spec ks (s + 1) (os.drop 2) htail j (by omega) hk b o ho'

/-- The table form: every row from a non-live state `≥ 3` targets a state `≥ 3`. -/
def StepGeThree (D : Data) : Prop :=
  ∀ s, 3 ≤ s → 4 ≤ D.keyOf s → ∀ (b : Bool), ∀ o ∈ D.opts s b, 3 ≤ o.2

theorem stepGeThree_of_check (D : Data) (h : zipCheck 0 D.keyTable D.optTable = true) :
    StepGeThree D := by
  intro s hs hk b o ho
  exact zipCheck_spec D.keyTable 0 D.optTable h s (by omega) hk b o ho

theorem check_BF : zipCheck 0 BF.data.keyTable BF.data.optTable = true := by decide +kernel

theorem check_BF1e : zipCheck 0 BF1e.data.keyTable BF1e.data.optTable = true := by
  decide +kernel

theorem check_BF2e : zipCheck 0 BF2e.data.keyTable BF2e.data.optTable = true := by
  decide +kernel

theorem check_BF3e : zipCheck 0 BF3e.data.keyTable BF3e.data.optTable = true := by
  decide +kernel

theorem step_BF : StepGeThree BF.data := stepGeThree_of_check _ check_BF
theorem step_BF1e : StepGeThree BF1e.data := stepGeThree_of_check _ check_BF1e
theorem step_BF2e : StepGeThree BF2e.data := stepGeThree_of_check _ check_BF2e
theorem step_BF3e : StepGeThree BF3e.data := stepGeThree_of_check _ check_BF3e

theorem keyOf_three_BF : 4 ≤ BF.data.keyOf 3 := by decide +kernel
theorem keyOf_three_BF1e : 4 ≤ BF1e.data.keyOf 3 := by decide +kernel
theorem keyOf_three_BF2e : 4 ≤ BF2e.data.keyOf 3 := by decide +kernel
theorem keyOf_three_BF3e : 4 ≤ BF3e.data.keyOf 3 := by decide +kernel

/-- A row of `D` comes from an option of its source state. -/
theorem row_opt (D : Data) (r : Row) (hr : r ∈ D.rows) :
    ∃ o ∈ D.opts r.s r.b, r.t = o.2 := by
  unfold Data.rows at hr
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨s, -, b, -, o, ho, rfl⟩ := hr
  exact ⟨o, ho, rfl⟩

/-- The row form of `StepGeThree`. -/
theorem row_ge_three {D : Data} (h : StepGeThree D) (r : Row) (hr : r ∈ D.rows)
    (hs : 3 ≤ r.s) (hk : 4 ≤ D.keyOf r.s) : 3 ≤ r.t := by
  obtain ⟨o, ho, ht⟩ := row_opt D r hr
  rw [ht]
  exact h r.s hs hk r.b o ho

end Tile.Section4.U4.SelectReachTable

#print axioms Tile.Section4.U4.SelectReachTable.step_BF
#print axioms Tile.Section4.U4.SelectReachTable.row_ge_three
