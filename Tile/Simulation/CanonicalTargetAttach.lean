/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CanonicalTarget
import Tile.Simulation.CanonicalBinding
import Tile.ATAM.Advance

/-!
# Target attachability from the binding matrix

At temperature one a coded target tile attaches at a vacant cell as soon as
one neighbour binds it positively.  The executable binding predicate of the
encoding (`PositivelyBinds code owner slot candidate`) says exactly that the
owner's tile binds the candidate's tile across the owner's `slot` face, so a
represented owner on the `slot.direction.opposite` side of a vacant cell makes
the candidate attachable there.  This is the target-side half of the shelf
commit obligation: the physical construction only has to show that a
completed code word names a candidate that positively binds a represented
neighbour.
-/

namespace Tile
namespace Simulation
namespace CanonicalTargetAttach

open ATAM Tile.Construction.Encoding.BindingMatrix

/-- In-range tile ids decode through the list lookup. -/
theorem tileOfId_eq (code : CanonicalTargetCode 2) {i : ℕ} (hi : i < code.tiles.length) :
    code.tileOfId i = code.decodeTile (code.tiles[i]'hi) := by
  unfold CanonicalTargetCode.tileOfId
  rw [List.getD_eq_getElem _ _ hi]

/-- **Attachability from positive binding.**  A vacant cell whose
`slot.direction.opposite` neighbour carries the owner's tile accepts the
candidate's tile whenever the owner positively binds the candidate across
`slot`, at temperature one. -/
theorem canAttach_of_positivelyBinds (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (htemp : code.temperature = 1) (alpha : (code.system hcode).State)
    (x : Geometry.Position 2) (hvac : alpha.1 x = none) {owner candidate : ℕ}
    (howner : owner < code.tiles.length) (hcandidate : candidate < code.tiles.length)
    (slot : DirectionSlot)
    (hnbr : alpha.1 (nbr x slot.direction.opposite) = some (code.tileOfId owner))
    (hbind : PositivelyBinds code owner slot candidate) :
    (code.system hcode).CanAttach alpha x (code.tileOfId candidate) := by
  refine ⟨code.tileOfId_mem_tileFinset hcandidate, ?_⟩
  change EnabledAt code.temperature code.gluePhysics.interactionLaw alpha.1 x
    (code.tileOfId candidate)
  rw [htemp, enabledAt_one_iff]
  refine ⟨hvac, slot.direction.opposite, ?_⟩
  unfold SupportingSide contribution
  rw [show Geometry.Position.translate slot.direction.opposite.step x =
    nbr x slot.direction.opposite from rfl, hnbr]
  change 0 < bondStrength code.gluePhysics.interactionLaw (code.tileOfId candidate)
    (code.tileOfId owner) slot.direction.opposite
  rw [bondStrength_reverse, tileOfId_eq code howner, tileOfId_eq code hcandidate]
  exact (positivelyBinds_iff_bondStrength code owner howner slot candidate hcandidate).mp hbind

end CanonicalTargetAttach
end Simulation
end Tile

namespace Tile.Simulation.CanonicalTargetAttach
#print axioms tileOfId_eq
#print axioms canAttach_of_positivelyBinds
end Tile.Simulation.CanonicalTargetAttach
