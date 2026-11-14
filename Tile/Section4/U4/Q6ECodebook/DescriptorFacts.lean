/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.Q6LabelDescriptor
public import Tile.Section4.U4.Q6ECodebook.Premises
public import Tile.Section4.U4.FrozenFrames
import all Tile.Section4.U4.Q6EvenLabelData
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# Q6E codebook premises from descriptor constructors

The public dictionary is the erasure of its positioned descriptor tree.
Its shape, exact continue preimages, and exclusion of nonzero frame suffixes
therefore follow from constructor laws and generic tree lookup. None of the
old Blocks/Tree/Facts certificate modules is imported.

The eight original premise conclusions and their names are retained. Their
existing generic consequences of Shape are reused without an extra premise.
-/

set_option autoImplicit false
namespace Tile.Section4.U4.Q6ECodebook

/-- Every actual lookup is empty or has the original character-level Shape. -/
theorem codebookShape : CodebookShape := by
  intro k
  exact Tile.Checker.Q6LabelDescriptor.lookup_default_shape
    Q6EvenLabelData.labelsDescTree k

theorem q6eCodebookStem : Hard.Q6ECodebookStem := Hard.q6eCodebookStem codebookShape
theorem q6eCodebookBF : BF.Q6ECodebookBF := BF.q6eCodebookBF codebookShape
theorem q6eCodebookGate2 : Gate.Q6ECodebookGate Gate.G2 := Gate.q6eCodebookGate2 codebookShape
theorem q6eCodebookGate3 : Gate.Q6ECodebookGate Gate.G3 := Gate.q6eCodebookGate3 codebookShape
theorem q6eCodebookZStem : Z.Q6ECodebookZStem := Z.q6eCodebookZStem codebookShape
theorem q6eCodebookNoModeEnd : Delay.Q6ECodebookNoModeEnd :=
  Delay.q6eCodebookNoModeEnd codebookShape
theorem q6eCodebookCentreFree : Centre.Q6ECodebookCentreFree :=
  Centre.q6eCodebookCentreFree codebookShape
theorem q6eCodebookEdgeFree : Edge.Q6ECodebookEdgeFree := Edge.q6eCodebookEdgeFree codebookShape

/-- Exact original continue positions, with existence and uniqueness proved
by positioned constructors rather than two closed dictionary path checks. -/
theorem labelAt_continue_iff (k : Nat) (odd : Bool) :
    Q6EvenLabelData.labelAt k = Tile.Checker.Q6LabelDescriptor.continueLabel odd ↔
      k = Tile.Checker.Q6LabelDescriptor.continueIndex odd := by
  exact Tile.Checker.Q6LabelDescriptor.lookup_default_continue_iff
    Q6EvenLabelData.labelsDescTree k odd (by cases odd <;> decide)

/-- The three nonzero frame suffixes are excluded for both continue labels
by their final character. Together with exact inversion this supplies the
dictionary portion of all seven same/source-zero frame cases. -/
theorem labelAt_ne_framed_continue (k : Nat) (odd : Bool) (frame : Fin 4)
    (hne : frame ≠ 0) :
    Q6EvenLabelData.labelAt k ≠
      FrozenFrames.label frame (Tile.Checker.Q6LabelDescriptor.continueLabel odd) := by
  fin_cases frame
  · exact False.elim (hne rfl)
  · exact Tile.Checker.Q6LabelDescriptor.lookup_default_ne_of_last
      Q6EvenLabelData.labelsDescTree k _ '1' (by cases odd <;> decide) (by decide) (by decide)
  · exact Tile.Checker.Q6LabelDescriptor.lookup_default_ne_of_last
      Q6EvenLabelData.labelsDescTree k _ '2' (by cases odd <;> decide) (by decide) (by decide)
  · exact Tile.Checker.Q6LabelDescriptor.lookup_default_ne_of_last
      Q6EvenLabelData.labelsDescTree k _ '3' (by cases odd <;> decide) (by decide) (by decide)

end Tile.Section4.U4.Q6ECodebook

#check Tile.Section4.U4.Q6ECodebook.q6eCodebookStem
#check Tile.Section4.U4.Q6ECodebook.q6eCodebookBF
#check Tile.Section4.U4.Q6ECodebook.q6eCodebookGate2
#check Tile.Section4.U4.Q6ECodebook.q6eCodebookGate3
#check Tile.Section4.U4.Q6ECodebook.q6eCodebookZStem
#check Tile.Section4.U4.Q6ECodebook.q6eCodebookNoModeEnd
#check Tile.Section4.U4.Q6ECodebook.q6eCodebookCentreFree
#check Tile.Section4.U4.Q6ECodebook.q6eCodebookEdgeFree
#print axioms Tile.Section4.U4.Q6ECodebook.codebookShape
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookStem
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookBF
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookGate2
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookGate3
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookZStem
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookNoModeEnd
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookCentreFree
#print axioms Tile.Section4.U4.Q6ECodebook.q6eCodebookEdgeFree
#print axioms Tile.Section4.U4.Q6ECodebook.labelAt_continue_iff
#print axioms Tile.Section4.U4.Q6ECodebook.labelAt_ne_framed_continue
