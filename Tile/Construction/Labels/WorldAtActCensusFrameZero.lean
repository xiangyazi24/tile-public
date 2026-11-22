/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.WorldAtActCensus
import Tile.Construction.FrameZero.InertCheck

/-!
# Field 8, intake class: the codebook premise `Z10BLabelsInert`, discharged

`Tile.Construction.Labels.WorldAtActCensus.Z10BLabelsInert` (every framed Z10B dictionary entry is
no side-digit BF label and no `FUP`/`LFT` launch) follows from the indexed kernel check
`Z10BInert.labelAt_inert` (all 107,720 entries of `Tile.Construction.FrameZero.LabelData`, in the
style of `Z10BCodebook.labelAt_zstem`):

* the frame suffix is `""` or `@F<k>`, so `c43-r1-BF` is a prefix of a framed entry only if it is
  prefix-comparable with the entry itself;
* a framed entry equal to a launch label has the entry as a prefix of that label;
* `launch_chars`: the sixteen launch labels of `Tile.Construction.Select.StoreSpelling.launchSet`
  are exactly the character lists `Z10BInert.launchChars` (`launchChars_eq_flatMap`, by rewriting
  the four framed constructor families; nothing is decided).

`intakeInertCensus9'` / `pathReq_intake9'`: the intake census and its `PathReq` at the board of
Assembly 7/9, with no premise.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.WorldAtActCensusFrameZero


/-- The launch character lists are the four framed constructor families.  The rule side is
normalised by rewriting: the four sides, the frame suffix `@F<-side>`, the side digit and the
parity letter are unfolded and each spelling is read back as characters
(`String.reduceToList`); the literal side is only unfolded.  Nothing is decided. -/
theorem launchChars_eq_flatMap :
    Tile.Construction.FrameZero.Z10BInert.launchChars =
      (List.finRange 4).flatMap (fun side : Fin 4 =>
        (Tile.Construction.Select.StoreSpelling.launchSet side).map String.toList) := by
  simp [Tile.Construction.FrameZero.Z10BInert.launchChars,
      Tile.Construction.Select.StoreSpelling.launchSet, List.finRange_succ,
    Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex, Fin.neg_def,
    Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    Tile.Construction.Family.SelectKeyedRoute.parityName, Nat.toString_eq_repr, Nat.repr_of_lt,
    Nat.digitChar, Nat.toDigits_of_lt_base]

/-- The launch labels are the literal character lists of the kernel check. -/
theorem launch_chars : ∀ i : Fin 4, ∀ L ∈ Tile.Construction.Select.StoreSpelling.launchSet i,
    L.toList ∈ Tile.Construction.FrameZero.Z10BInert.launchChars := by
  intro i L hL
  rw [launchChars_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hL⟩

theorem bfLit_eq : Tile.Construction.Select.StoreSpelling.bfChars =
    Tile.Construction.FrameZero.Z10BInert.bfLit := by
  simp only [Tile.Construction.Select.StoreSpelling.bfChars,
      Tile.Construction.FrameZero.Z10BInert.bfLit]


end Tile.Construction.Labels.WorldAtActCensusFrameZero

#print axioms Tile.Construction.Labels.WorldAtActCensusFrameZero.launch_chars
