/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FrozenFrames
public import Tile.Section4.U4.FamiliesSmall
public import Tile.Section4.U4.RaceSpelling
public import Tile.Section4.Round3.Q6StructuralStitch

@[expose] public section


/-!
Direct-from-F0 family values for the frozen frame rows.  The frame-0 sources
below contain no terminal `@F0`–`@F3` labels: the two `FamiliesSmall` sources
are literal F0 keys, the Q6 stitch labels are built by its untagged structural
generators, and the race source uses direct semantic constructor spellings.
The SEED family is deliberately excluded: its v7g TDN12 delta contains `@F2`.
BGATE is also excluded: its frozen launch changes BF0 to BF3/BF2/BF1 across
frames, so it is not the plain frame image of its F0 key.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FrozenFrameFamilies

inductive Base where
  | leg | q6d | q6estitch | race55
  deriving DecidableEq

namespace Base

protected abbrev enumList : List Base := [.leg, .q6d, .q6estitch, .race55]

protected theorem enumList_getElem?_ctorIdx_eq (x : Base) :
    Base.enumList[Base.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem enumList_nodup : Base.enumList.Nodup := by
  simp [Base.enumList]

end Base

instance instFintypeBase : Fintype Base where
  elems := {.leg, .q6d, .q6estitch, .race55}
  complete x := by cases x <;> simp

/-- The one String-valued F0 source for each framed family group. -/
def source : Base → Family String
  | .leg => FamiliesSmall.legFamily
  | .q6d => FamiliesSmall.q6dFamily
  | .q6estitch => Tile.Section4.Round3.Q6StructuralStitch.family
  | .race55 => RaceSpelling.raceStringFamily

/-- All F1–F3 rows are images of their original F0 source, with no
per-family copy of the physical frame transformation. -/
def frame (b : Base) (j : Fin 4) : Family String :=
  FrozenFrames.family j (source b)

theorem stock_frame (b : Base) (j : Fin 4) :
    (frame b j).stock = (source b).stock.image (FrozenFrames.tile j) :=
  FrozenFrames.stock_family j (source b)

theorem stock_card (b : Base) (j : Fin 4) :
    (frame b j).stock.card = (source b).stock.card :=
  FrozenFrames.stock_card j (source b)

theorem stock_frame_zero (b : Base) :
    (frame b (0 : Fin 4)).stock = (source b).stock :=
  FrozenFrames.stock_family_zero (source b)

#print axioms stock_frame
#print axioms stock_card
#print axioms stock_frame_zero

end Tile.Section4.U4.FrozenFrameFamilies
