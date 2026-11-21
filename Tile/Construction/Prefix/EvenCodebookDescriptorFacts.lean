/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.Q6LabelDescriptor
public import Tile.Construction.Prefix.EvenCodebookPremises
public import Tile.Construction.Frames.Frozen
import all Tile.Construction.Prefix.EvenLabelData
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
namespace Tile.Construction.Prefix.Q6ECodebook

/-- Every actual lookup is empty or has the original character-level Shape. -/
theorem codebookShape : CodebookShape := by
  intro k
  exact Tile.Checker.Q6LabelDescriptor.lookup_default_shape
    Tile.Construction.Prefix.EvenLabelData.labelsDescTree k

theorem q6eCodebookBF : BF.Q6ECodebookBF := BF.q6eCodebookBF codebookShape
theorem q6eCodebookGate3 : Gate.Q6ECodebookGate Gate.G3 := Gate.q6eCodebookGate3 codebookShape
theorem q6eCodebookZStem : Z.Q6ECodebookZStem := Z.q6eCodebookZStem codebookShape
theorem q6eCodebookCentreFree : Centre.Q6ECodebookCentreFree :=
  Centre.q6eCodebookCentreFree codebookShape
theorem q6eCodebookEdgeFree : Edge.Q6ECodebookEdgeFree := Edge.q6eCodebookEdgeFree codebookShape

end Tile.Construction.Prefix.Q6ECodebook

#check Tile.Construction.Prefix.Q6ECodebook.q6eCodebookBF
#check Tile.Construction.Prefix.Q6ECodebook.q6eCodebookGate3
#check Tile.Construction.Prefix.Q6ECodebook.q6eCodebookZStem
#check Tile.Construction.Prefix.Q6ECodebook.q6eCodebookCentreFree
#check Tile.Construction.Prefix.Q6ECodebook.q6eCodebookEdgeFree
#print axioms Tile.Construction.Prefix.Q6ECodebook.codebookShape
#print axioms Tile.Construction.Prefix.Q6ECodebook.q6eCodebookBF
#print axioms Tile.Construction.Prefix.Q6ECodebook.q6eCodebookGate3
#print axioms Tile.Construction.Prefix.Q6ECodebook.q6eCodebookZStem
#print axioms Tile.Construction.Prefix.Q6ECodebook.q6eCodebookCentreFree
#print axioms Tile.Construction.Prefix.Q6ECodebook.q6eCodebookEdgeFree
