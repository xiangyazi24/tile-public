/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5PartialCatalog

@[expose] public section


/-!
The installed RACE55 leaf uses the source-role grammar at frame zero and its
physical frame images at frames one through three. This contract concerns
the installed source family, not the legacy numeric race system.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.R5LabelOwnershipRace55

/-- Every occupied face in an installed RACE55 frame has an independent
source-role port witness, transported by that frame's rotation and spelling. -/
theorem installed_sound (j : Fin 4) :
    (R5Inventory.r5Inventory.family (.race55 j)).FaceLabelsIn
      (Race55Source.allows j) := by
  change (if j.val = 0 then Race55Source.stringFamily
    else FrozenFrames.family j Race55Source.stringFamily).FaceLabelsIn
      (Race55Source.allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using Race55Source.string_faces_zero
  · simpa [hj] using Race55Source.framed_faces j

#print axioms Race55Source.string_faces_zero
#print axioms installed_sound

end Tile.Section4.U4.R5LabelOwnershipRace55
