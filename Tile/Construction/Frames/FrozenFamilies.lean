/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Frames.Frozen
public import Tile.Construction.Family.FamiliesSmall
public import Tile.Construction.Race.Spelling
public import Tile.Construction.Prefix.Stitch

@[expose] public section


/-!
Direct-from-F0 family values for the frozen frame rows.  The frame-0 sources
below contain no terminal `@F0`–`@F3` labels: the two `Tile.Construction.Family.FamiliesSmall`
sources are literal F0 keys, the Q6 stitch labels are built by its untagged structural
generators, and the race source uses direct semantic constructor spellings.
The SEED family is deliberately excluded: its v7g TDN12 delta contains `@F2`.
BGATE is also excluded: its frozen launch changes BF0 to BF3/BF2/BF1 across
frames, so it is not the plain frame image of its F0 key.
-/

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenFamilies

inductive Base where
  | leg | q6d | q6estitch | race55
  deriving DecidableEq

instance instFintypeBase : Fintype Base where
  elems := {.leg, .q6d, .q6estitch, .race55}
  complete x := by cases x <;> simp

/-- The one String-valued F0 source for each framed family group. -/
def source : Base → Tile.Construction.Family.Family String
  | .leg => Tile.Construction.Family.FamiliesSmall.legFamily
  | .q6d => Tile.Construction.Family.FamiliesSmall.q6dFamily
  | .q6estitch => Tile.Construction.Prefix.Stitch.family
  | .race55 => Tile.Construction.Race.Spelling.raceStringFamily

/-- All F1–F3 rows are images of their original F0 source, with no
per-family copy of the physical frame transformation. -/
def frame (b : Base) (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j (source b)

theorem stock_frame (b : Base) (j : Fin 4) :
    (frame b j).stock = (source b).stock.image (Tile.Construction.Frames.Frozen.tile j) :=
  Tile.Construction.Frames.Frozen.stock_family j (source b)

#print axioms stock_frame

end Tile.Construction.Frames.FrozenFamilies
