/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Cov52
import Tile.MW17.Lemmas.F11Pump
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MW17 Lemma 5.5 and Corollary 5.6, printed forms: typed kernel counterexamples (errata MW17-E7)

Printed Lemma 5.5 (p. 21): for a path `P` producible in a temperature-1 system, `i < j` with
`glue(P_i P_{i+1}), glue(P_j P_{j+1}) ∈ V_P^+` of equal type, `q` the pumping of `P` between `i`
and `j`, and `Q` the maximal prefix of `q` that is an assemblable path,
`V^+_{P_{0..j}} ⊆ V^+_Q`.  Corollary 5.6 is the same statement for `V^-`.

The theorems below are stated in the frozen MW17 vocabulary (`GrowsFrom`, `VSide`,
`SameGlueType`, `MW17.Pump.pumpL`) in the one-tile-type system `MW17.Lemma52Example.sys`
(every side carries the same strength-1 glue, temperature 1, seed at `(0,-1)`).  They exhibit an
assemblable pump prefix `q[0..j+1]` (it grows from the seed) and a glue in `V^±_{P_{0..j}}` that is
not in `V^±` of that prefix.  Since `q[0..j+1]` is assemblable it is a prefix of the maximal
assemblable prefix `Q`, and membership in `V^±` is antitone under extension of the path (more
midpoints can only block the southward ray), so the printed containment fails for `Q`.

Path (Lemma 5.5): `(0,0),(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(-1,-2),(0,-2),(1,-2)`,
`i = 7`, `j = 8`; the pump prefix `q[0..9]` is the path itself, and its last bond
`(0,-2)→(1,-2)` lies directly below the first bond `(0,0)→(1,0)`.  Corollary 5.6 uses the
mirror image in the y-axis.  This is the typed form of the positional
`Tile.MW17.Errata.lemma55_printed_false` / `corollary56_printed_false`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17.Pump

namespace Lemma55TypedExample

open Lemma52Example (sys tile interacts_of)

/-- The Lemma 5.5 path, translated so that the seed `(0,-1)` of `Lemma52Example.sys` sits
directly below `P₀`. -/
def pathE : List (PTile Unit) :=
  [(![0, 0], tile), (![1, 0], tile), (![1, 1], tile), (![0, 1], tile), (![-1, 1], tile),
    (![-1, 0], tile), (![-1, -1], tile), (![-1, -2], tile), (![0, -2], tile), (![1, -2], tile)]

/-- The mirror image of `pathE` in the y-axis (Corollary 5.6). -/
def pathW : List (PTile Unit) :=
  [(![0, 0], tile), (![-1, 0], tile), (![-1, 1], tile), (![0, 1], tile), (![1, 1], tile),
    (![1, 0], tile), (![1, -1], tile), (![1, -2], tile), (![0, -2], tile), (![-1, -2], tile)]

theorem isPath_E : IsPath sys pathE := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i < 9 := by have : i + 1 < 10 := by simpa [pathE] using hi
                           omega
    interval_cases i
    · exact interacts_of _ _ west (by funext k; fin_cases
                                        k <;> simp [west, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ south (by funext k; fin_cases
                                        k <;> simp [south, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by funext k; fin_cases
                                        k <;> simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by funext k; fin_cases
                                        k <;> simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ north (by funext k; fin_cases
                                        k <;> simp [north, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ north (by funext k; fin_cases
                                        k <;> simp [north, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ north (by funext k; fin_cases
                                        k <;> simp [north, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ west (by funext k; fin_cases
                                        k <;> simp [west, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ west (by funext k; fin_cases
                                        k <;> simp [west, Direction.step, AxisSign.coefficient])
  · intro i j hi hj h
    have hi' : i < 10 := by simpa [pathE] using hi
    have hj' : j < 10 := by simpa [pathE] using hj
    interval_cases i <;> interval_cases j <;> first | rfl | (exfalso; simp
                                                                [ps, tl, pathE, funext_iff,
                                                                Fin.forall_fin_two] at h)

theorem isPath_W : IsPath sys pathW := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i < 9 := by have : i + 1 < 10 := by simpa [pathW] using hi
                           omega
    interval_cases i
    · exact interacts_of _ _ east (by funext k; fin_cases
                                        k <;> simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ south (by funext k; fin_cases
                                        k <;> simp [south, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ west (by funext k; fin_cases
                                        k <;> simp [west, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ west (by funext k; fin_cases
                                        k <;> simp [west, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ north (by funext k; fin_cases
                                        k <;> simp [north, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ north (by funext k; fin_cases
                                        k <;> simp [north, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ north (by funext k; fin_cases
                                        k <;> simp [north, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by funext k; fin_cases
                                        k <;> simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by funext k; fin_cases
                                        k <;> simp [east, Direction.step, AxisSign.coefficient])
  · intro i j hi hj h
    have hi' : i < 10 := by simpa [pathW] using hi
    have hj' : j < 10 := by simpa [pathW] using hj
    interval_cases i <;> interval_cases j <;> first | rfl | (exfalso; simp
                                                                [ps, tl, pathW, funext_iff,
                                                                Fin.forall_fin_two] at h)

theorem growsFrom_E : GrowsFrom sys sys.seedState pathE := by
  refine ⟨isPath_E, by simp [pathE], ?_, ?_, ?_⟩
  · intro a ha
    show System.SingletonRoot.raw (![0, -1] : Pos) tile a.1 = none
    apply System.SingletonRoot.raw_of_ne
    simp only [pathE, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [funext_iff, Fin.forall_fin_two]
  · refine ⟨![0, -1], tile, ?_, ?_⟩
    · exact (System.SingletonRoot.raw_root (![0, -1] : Pos) tile :
        System.SingletonRoot.raw (![0, -1] : Pos) tile (![0, -1] : Pos) = some tile)
    · exact interacts_of _ _ south (by funext k; fin_cases
                                        k <;> simp [south, Direction.step, AxisSign.coefficient])
  · intro a ha
    simp only [pathE, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sys]

theorem growsFrom_W : GrowsFrom sys sys.seedState pathW := by
  refine ⟨isPath_W, by simp [pathW], ?_, ?_, ?_⟩
  · intro a ha
    show System.SingletonRoot.raw (![0, -1] : Pos) tile a.1 = none
    apply System.SingletonRoot.raw_of_ne
    simp only [pathW, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [funext_iff, Fin.forall_fin_two]
  · refine ⟨![0, -1], tile, ?_, ?_⟩
    · exact (System.SingletonRoot.raw_root (![0, -1] : Pos) tile :
        System.SingletonRoot.raw (![0, -1] : Pos) tile (![0, -1] : Pos) = some tile)
    · exact interacts_of _ _ south (by funext k; fin_cases
                                        k <;> simp [south, Direction.step, AxisSign.coefficient])
  · intro a ha
    simp only [pathW, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sys]

/-- The pump prefix `q[0..9]` between `7` and `8` is the path itself. -/
theorem pump_E : pumpL pathE 7 8 10 = pathE := by
  simp only [pumpL, pumpW, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append]
  simp [tl, pathE, trT, delta, ps]
  constructor <;> funext k <;> fin_cases k <;> simp [scaleV]

theorem pump_W : pumpL pathW 7 8 10 = pathW := by
  simp only [pumpL, pumpW, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append]
  simp [tl, pathW, trT, delta, ps]
  constructor <;> funext k <;> fin_cases k <;> simp [scaleV]

/-- A visible glue of either path, by enumeration of the other bonds. -/
theorem vside_E (i : ℕ) (hi : i = 7 ∨ i = 8) : VSide pathE .plus i := by
  rcases hi with rfl | rfl <;>
  · refine ⟨⟨by simp [HasGlue, pathE], ?_, ?_⟩, by simp [HasGlue, pathE], ?_⟩
    · simp [ps, tl, pathE]
    · intro j hj hne
      have hj' : j < 9 := by have : j + 1 < 10 := by simpa [HasGlue, pathE] using hj
                             omega
      interval_cases j <;> simp_all [mid2, ps, tl, pathE]
    · funext k; fin_cases k <;> simp [ps, tl, pathE, Side.dir, east, Direction.step,
        AxisSign.coefficient]

theorem vside_W (i : ℕ) (hi : i = 7 ∨ i = 8) : VSide pathW .minus i := by
  rcases hi with rfl | rfl <;>
  · refine ⟨⟨by simp [HasGlue, pathW], ?_, ?_⟩, by simp [HasGlue, pathW], ?_⟩
    · simp [ps, tl, pathW]
    · intro j hj hne
      have hj' : j < 9 := by have : j + 1 < 10 := by simpa [HasGlue, pathW] using hj
                             omega
      interval_cases j <;> simp_all [mid2, ps, tl, pathW]
    · funext k; fin_cases k <;> simp [ps, tl, pathW, Side.dir, west, Direction.step,
        AxisSign.coefficient]

/-- Glue `0` is in `V^+` of the printed prefix `P_{0..8}`. -/
theorem prefix_vside_E : VSide (pathE.take 9) .plus 0 := by
  refine ⟨⟨by simp [HasGlue, pathE], ?_, ?_⟩, by simp [HasGlue, pathE], ?_⟩
  · simp [ps, tl, pathE]
  · intro j hj hne
    have hj' : j < 8 := by have : j + 1 < 9 := by simpa [HasGlue, pathE] using hj
                           omega
    interval_cases j <;> simp_all [mid2, ps, tl, pathE]
  · funext k; fin_cases k <;> simp [ps, tl, pathE, Side.dir, east, Direction.step,
      AxisSign.coefficient]

theorem prefix_vside_W : VSide (pathW.take 9) .minus 0 := by
  refine ⟨⟨by simp [HasGlue, pathW], ?_, ?_⟩, by simp [HasGlue, pathW], ?_⟩
  · simp [ps, tl, pathW]
  · intro j hj hne
    have hj' : j < 8 := by have : j + 1 < 9 := by simpa [HasGlue, pathW] using hj
                           omega
    interval_cases j <;> simp_all [mid2, ps, tl, pathW]
  · funext k; fin_cases k <;> simp [ps, tl, pathW, Side.dir, west, Direction.step,
      AxisSign.coefficient]

/-- In the whole path (= the pump prefix) bond `8` lies directly below bond `0`. -/
theorem not_vside_E : ¬ VSide pathE .plus 0 := by
  intro h
  exact h.1.2.2 8 (by simp [HasGlue, pathE]) (by decide)
    ⟨by simp [mid2, ps, tl, pathE], by simp [mid2, ps, tl, pathE]⟩

theorem not_vside_W : ¬ VSide pathW .minus 0 := by
  intro h
  exact h.1.2.2 8 (by simp [HasGlue, pathW]) (by decide)
    ⟨by simp [mid2, ps, tl, pathW], by simp [mid2, ps, tl, pathW]⟩

theorem sameGlue_E : SameGlueType pathE 7 8 := by
  refine ⟨east, east, ⟨by simp [HasGlue, pathE], ?_⟩, ⟨by simp [HasGlue, pathE], ?_⟩, rfl⟩ <;>
    · funext k; fin_cases k <;> simp [ps, tl, pathE, east, Direction.step, AxisSign.coefficient]

theorem sameGlue_W : SameGlueType pathW 7 8 := by
  refine ⟨west, west, ⟨by simp [HasGlue, pathW], ?_⟩, ⟨by simp [HasGlue, pathW], ?_⟩, rfl⟩ <;>
    · funext k; fin_cases k <;> simp [ps, tl, pathW, west, Direction.step, AxisSign.coefficient]

end Lemma55TypedExample

open Lemma55TypedExample in
/-- **MW17 Lemma 5.5, printed form, is false** (errata MW17-E7, typed).  In the one-tile-type
temperature-1 system `Lemma52Example.sys`, the path `pathE` grows from the seed, its glues `7` and
`8` are in `V⁺_P` with equal type, the pump prefix `q[0..9]` between `7` and `8` grows from the
seed (so it is a prefix of the maximal assemblable prefix `Q`), and glue `0` is in `V⁺` of
`P_{0..8}` but not in `V⁺` of `q[0..9]`. -/
theorem lemma_5_5_printed_false :
    ∃ (S : System 2 Unit) (P : List (PTile Unit)), S.TemperatureOne ∧
      GrowsFrom S S.seedState P ∧
      ∃ i j : ℕ, i < j ∧ j + 1 < P.length ∧ VSide P .plus i ∧ VSide P .plus j ∧
        SameGlueType P i j ∧
        GrowsFrom S S.seedState (pumpL P i j (j + 2)) ∧
        ∃ v, VSide (P.take (j + 1)) .plus v ∧ ¬ VSide (pumpL P i j (j + 2)) .plus v := by
  refine ⟨Lemma52Example.sys, pathE, rfl, growsFrom_E, 7, 8, by decide, by simp [pathE],
    vside_E 7 (Or.inl rfl), vside_E 8 (Or.inr rfl), sameGlue_E, ?_, 0, prefix_vside_E, ?_⟩
  · rw [pump_E]; exact growsFrom_E
  · rw [pump_E]; exact not_vside_E

open Lemma55TypedExample in
/-- **MW17 Corollary 5.6, printed form, is false** (errata MW17-E7, typed): the y-axis mirror
image of `lemma_5_5_printed_false`, with `V⁻` in place of `V⁺`. -/
theorem corollary_5_6_printed_false :
    ∃ (S : System 2 Unit) (P : List (PTile Unit)), S.TemperatureOne ∧
      GrowsFrom S S.seedState P ∧
      ∃ i j : ℕ, i < j ∧ j + 1 < P.length ∧ VSide P .minus i ∧ VSide P .minus j ∧
        SameGlueType P i j ∧
        GrowsFrom S S.seedState (pumpL P i j (j + 2)) ∧
        ∃ v, VSide (P.take (j + 1)) .minus v ∧ ¬ VSide (pumpL P i j (j + 2)) .minus v := by
  refine ⟨Lemma52Example.sys, pathW, rfl, growsFrom_W, 7, 8, by decide, by simp [pathW],
    vside_W 7 (Or.inl rfl), vside_W 8 (Or.inr rfl), sameGlue_W, ?_, 0, prefix_vside_W, ?_⟩
  · rw [pump_W]; exact growsFrom_W
  · rw [pump_W]; exact not_vside_W

end MW17
