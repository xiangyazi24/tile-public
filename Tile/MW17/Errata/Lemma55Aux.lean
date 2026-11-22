/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Errata.Lemma55Typed
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MW17 Lemma 5.5 proof, two auxiliary steps refuted in the kernel (errata MW17-E7, proof
auxiliaries)

Checked 2026-11-10 (controller, realplane stage). K1 drafted by an earlier analysis; K2 restated by
the controller on the typed fixture of `Lemma55Typed` (the draft used the positional `pathB` from
`Tile.MW17.Errata.Lemma55`, which is not on this branch).

* K1 (ext. 1093-1099 proof): "the vector P_iP_j has positive horizontal component" does not follow
  from the typed Lemma 5.5 hypotheses.
* K2 (ext. 1135-1138): "l_k is to the left of l_j (by the contrapositive of Lemma 5.3)" fails: glue
  k = 0 is in V+ of P_{0..8}, P_9 is to the right of every tile of P_{0..8}, yet the glue lines of
  k = 0 and j = 8 coincide.
-/

namespace Tile.MW17.ErrataProofSteps

open Tile.Geometry Tile.ATAM
open _root_.MW17
open _root_.MW17.Lemma52Example (sys tile interacts_of)

/-! ## E7 auxiliary K1: the pump vector need not point east -/

/-- A one-tile, temperature-one path with two east-visible equal-type glues
at indices `0 < 6`, but displacement `P₆-P₀ = (-2,0)`.

The system is the existing all-glue `Lemma52Example.sys`, whose singleton
seed is at `(0,-1)`. -/
def eSevenWestwardPairPath : List (_root_.MW17.PTile Unit) :=
  [((![0, 0] : _root_.MW17.Pos), tile),
   ((![1, 0] : _root_.MW17.Pos), tile),
   ((![1, 1] : _root_.MW17.Pos), tile),
   ((![0, 1] : _root_.MW17.Pos), tile),
   ((![-1, 1] : _root_.MW17.Pos), tile),
   ((![-2, 1] : _root_.MW17.Pos), tile),
   ((![-2, 0] : _root_.MW17.Pos), tile),
   ((![-1, 0] : _root_.MW17.Pos), tile)]

theorem eSevenWestwardPairIsPath :
    _root_.MW17.IsPath sys eSevenWestwardPairPath := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i < 7 := by
      have : i + 1 < 8 := by
        simpa [eSevenWestwardPairPath] using hi
      omega
    interval_cases i
    · exact interacts_of _ _ west (by
        funext k
        fin_cases k <;>
          simp [west, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ south (by
        funext k
        fin_cases k <;>
          simp [south, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by
        funext k
        fin_cases k <;>
          simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by
        funext k
        fin_cases k <;>
          simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ east (by
        funext k
        fin_cases k <;>
          simp [east, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ north (by
        funext k
        fin_cases k <;>
          simp [north, Direction.step, AxisSign.coefficient])
    · exact interacts_of _ _ west (by
        funext k
        fin_cases k <;>
          simp [west, Direction.step, AxisSign.coefficient])
  · intro i j hi hj h
    have hi' : i < 8 := by
      simpa [eSevenWestwardPairPath] using hi
    have hj' : j < 8 := by
      simpa [eSevenWestwardPairPath] using hj
    interval_cases i <;> interval_cases j <;>
      first
      | rfl
      | (exfalso
         simp [ps, tl, eSevenWestwardPairPath,
           funext_iff, Fin.forall_fin_two] at h)

theorem eSevenWestwardPairGrows :
    _root_.MW17.GrowsFrom sys sys.seedState eSevenWestwardPairPath := by
  refine ⟨eSevenWestwardPairIsPath, by simp [eSevenWestwardPairPath], ?_, ?_, ?_⟩
  · intro a ha
    show System.SingletonRoot.raw (![0, -1] : _root_.MW17.Pos) tile a.1 = none
    apply System.SingletonRoot.raw_of_ne
    simp only [eSevenWestwardPairPath, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [funext_iff, Fin.forall_fin_two]
  · refine ⟨![0, -1], tile, ?_, ?_⟩
    · exact
        (System.SingletonRoot.raw_root (![0, -1] : _root_.MW17.Pos) tile :
          System.SingletonRoot.raw (![0, -1] : _root_.MW17.Pos) tile
            (![0, -1] : _root_.MW17.Pos) = some tile)
    · exact interacts_of _ _ south (by
        funext k
        fin_cases k <;>
          simp [south, Direction.step, AxisSign.coefficient])
  · intro a ha
    simp only [eSevenWestwardPairPath, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sys]

theorem eSevenWestwardPairVisibleStart :
    _root_.MW17.VSide eSevenWestwardPairPath .plus 0 := by
  refine ⟨⟨by simp [HasGlue, eSevenWestwardPairPath], ?_, ?_⟩,
    by simp [HasGlue, eSevenWestwardPairPath], ?_⟩
  · simp [ps, tl, eSevenWestwardPairPath]
  · intro j hj hne
    have hj' : j < 7 := by
      have : j + 1 < 8 := by
        simpa [HasGlue, eSevenWestwardPairPath] using hj
      omega
    interval_cases j <;>
      simp_all [mid2, ps, tl, eSevenWestwardPairPath] <;> omega
  · funext k
    fin_cases k <;>
      simp [ps, tl, eSevenWestwardPairPath, Side.dir,
        east, Direction.step, AxisSign.coefficient]

theorem eSevenWestwardPairVisibleFinish :
    _root_.MW17.VSide eSevenWestwardPairPath .plus 6 := by
  refine ⟨⟨by simp [HasGlue, eSevenWestwardPairPath], ?_, ?_⟩,
    by simp [HasGlue, eSevenWestwardPairPath], ?_⟩
  · simp [ps, tl, eSevenWestwardPairPath]
  · intro j hj hne
    have hj' : j < 7 := by
      have : j + 1 < 8 := by
        simpa [HasGlue, eSevenWestwardPairPath] using hj
      omega
    interval_cases j <;>
      simp_all [mid2, ps, tl, eSevenWestwardPairPath] <;> omega
  · funext k
    fin_cases k <;>
      simp [ps, tl, eSevenWestwardPairPath, Side.dir,
        east, Direction.step, AxisSign.coefficient]

theorem eSevenWestwardPairSameGlue :
    _root_.MW17.SameGlueType eSevenWestwardPairPath 0 6 := by
  refine ⟨east, east, ?_, ?_, ?_⟩
  · simpa [Side.dir] using eSevenWestwardPairVisibleStart.2
  · simpa [Side.dir] using eSevenWestwardPairVisibleFinish.2
  · rfl

/-- Kernel counterexample to the Lemma 5.5 proof assertion that the selected
pump vector has strictly positive x-coordinate.  The witness satisfies the
actual typed, temperature-one, producible-path, visibility, orientation, and
equal-glue-type hypotheses. -/
theorem eSevenPositiveHorizontalComponentFalse :
    ∃ (S : System 2 Unit) (P : List (_root_.MW17.PTile Unit)) (i j : ℕ),
      S.TemperatureOne ∧
      _root_.MW17.GrowsFrom S S.seedState P ∧
      i < j ∧
      _root_.MW17.VSide P .plus i ∧
      _root_.MW17.VSide P .plus j ∧
      _root_.MW17.SameGlueType P i j ∧
      ¬ 0 < (_root_.MW17.ps P j - _root_.MW17.ps P i) 0 := by
  refine ⟨sys, eSevenWestwardPairPath, 0, 6, rfl,
    eSevenWestwardPairGrows, by norm_num,
    eSevenWestwardPairVisibleStart,
    eSevenWestwardPairVisibleFinish,
    eSevenWestwardPairSameGlue, ?_⟩
  norm_num [ps, tl, eSevenWestwardPairPath, Pi.sub_apply]

/-! ## E7 auxiliary K2: the cited Lemma 5.3 contrapositive is inapplicable -/

open _root_.MW17.Lemma55TypedExample in
/-- On the typed Lemma 5.5 fixture (`pathE`, pair `7 < 8`): glue `0` is east-pointing and in `V⁺` of
`P_{0..8}`, not in `V⁺` of `P`, the later tile `P₉` is weakly right of every tile of `P_{0..8}`, and
the glue line of `0` is not strictly left of the glue line of `8` (they coincide). -/
theorem eSevenContrapositiveLineOrderFalse :
    VSide pathE .plus 7 ∧ VSide pathE .plus 8 ∧ SameGlueType pathE 7 8 ∧
    VSide (pathE.take 9) .plus 0 ∧ ¬ VSide pathE .plus 0 ∧
    (∀ t, t ≤ 8 → ps pathE t 0 ≤ ps pathE 9 0) ∧
    ¬ (mid2 pathE 0 0 < mid2 pathE 8 0) := by
  refine ⟨vside_E 7 (Or.inl rfl), vside_E 8 (Or.inr rfl), sameGlue_E, prefix_vside_E,
    not_vside_E, ?_, ?_⟩
  · intro t ht
    interval_cases t <;> simp [ps, tl, pathE]
  · simp [mid2, ps, tl, pathE]

end Tile.MW17.ErrataProofSteps
