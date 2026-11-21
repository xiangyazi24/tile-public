/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.TranslationDynamics

@[expose] public section


/-!
# A chronology moves with its assembly

Every tile-level gadget in this development is built once, in its own local
frame, and then has to appear somewhere else: at the block the compiler assigns
it, at the side that owns it, at the offset `Tile.Construction.Encoding.GridLayout` names.  `Configuration`
translation is already exact at every level the dynamics uses -- one side's
contribution (`contribution_translate`), the finite threshold sum
(`attachmentStrength_translate`), the local test (`enabledAt_translate_iff`),
legality (`isLegalAssembly_translate_iff`), and the whole system
(`translateSystem`).  What was missing was the chronological level.

`PlacementRun.translate` is that: the same list of placements, every position
moved by the same vector, is a run of the translated system.  Nothing is
assumed -- translation is an equivalence of the dynamics, so a run cannot be
lost or gained by moving it.

With `PlacementRun.replayAcross` this is the second half of the transport a
gadget needs: translate the gadget's run to where the compiler puts it, then
replay it inside the assembly that is already there.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

open Tile.Geometry
open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The same placement, moved. -/
def translatePlacement (v : Position d) (S : System d Label)
    (placement : S.Placement) : (translateSystem v S).Placement where
  position := Position.translate v placement.position
  tile := placement.tile

@[simp]
theorem translatePlacement_position (v : Position d) (S : System d Label)
    (placement : S.Placement) :
    (translatePlacement v S placement).position
      = Position.translate v placement.position := rfl

@[simp]
theorem translatePlacement_tile (v : Position d) (S : System d Label)
    (placement : S.Placement) :
    (translatePlacement v S placement).tile = placement.tile := rfl

/-- **A legal attachment moves.** -/
theorem canAttach_translateState (v : Position d) (S : System d Label)
    {before : S.State} {p : Position d}
    {tile : TileType d (GluePort Label)} (h : S.CanAttach before p tile) :
    (translateSystem v S).CanAttach (translateState v S before)
      (Position.translate v p) tile :=
  ⟨h.1, (enabledAt_translate_iff S.temperature S.glue.interactionLaw before.1 v p
    tile).mpr h.2⟩

/-- **Translating commutes with attaching.** -/
theorem translateState_attachState (v : Position d) (S : System d Label)
    {before : S.State} {p : Position d}
    {tile : TileType d (GluePort Label)} (h : S.CanAttach before p tile) :
    translateState v S (S.attachState before p tile h)
      = (translateSystem v S).attachState (translateState v S before)
          (Position.translate v p) tile (canAttach_translateState v S h) := by
  apply Subtype.ext
  show ((S.attachState before p tile h).1).translate v
    = ((translateSystem v S).attachState (translateState v S before)
        (Position.translate v p) tile (canAttach_translateState v S h)).1
  rw [S.attachState_val, (translateSystem v S).attachState_val]
  exact Configuration.translate_place v before.1 p tile

namespace PlacementRun

variable {S : System d Label}

/-- **A chronology moves with its assembly.** -/
theorem translate (v : Position d) {before finish : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    (translateSystem v S).PlacementRun (translateState v S before)
      (placements.map (translatePlacement v S)) (translateState v S finish) := by
  induction run with
  | nil st => exact PlacementRun.nil _
  | @cons b f placement rest enabled tail ih =>
      rw [List.map_cons]
      refine PlacementRun.cons (canAttach_translateState v S enabled) ?_
      rwa [translateState_attachState v S enabled] at ih

end PlacementRun

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#check translatePlacement
#check canAttach_translateState
#check translateState_attachState
#check PlacementRun.translate
end Tile.ATAM.System
