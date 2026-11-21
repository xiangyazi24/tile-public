/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CanonicalTarget
import Tile.Blocks.BlockShift

/-!
# Moving a code's seed to the origin

The endgame quantifies over canonical codes whose seed list has one entry,
wherever that entry sits.  The compiler needs the entry at the origin.  Nothing
normalizes them, because the coverage theorem builds its code from the target's
own seed.

`atOrigin` moves every seed entry to the origin position code, changing nothing
else.  For a singleton seed the decoded seed of the original is exactly the
decoded seed of the moved code, translated by the entry's own position -- which
is the fact the transport needs, and which this file proves.

The empty coordinate list is the origin: `PositionCode.decode` reads coordinates
with `List.getD` and default zero, so `⟨[]⟩` decodes to the zero position in
every dimension.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace CanonicalTargetCode

open ATAM
open Tile.Geometry

variable {d : ℕ}

/-- The origin position code: no coordinates, hence all coordinates zero. -/
def originCode : PositionCode := ⟨[]⟩

@[simp] theorem originCode_decode :
    originCode.decode d = (0 : Geometry.Position d) := by
  funext i
  rfl

/-- The same code with every seed entry moved to the origin. -/
def atOrigin (code : CanonicalTargetCode d) : CanonicalTargetCode d :=
  { code with seed := code.seed.map fun entry => (originCode, entry.2) }

@[simp] theorem atOrigin_glueStrengths (code : CanonicalTargetCode d) :
    (atOrigin code).glueStrengths = code.glueStrengths := rfl

@[simp] theorem atOrigin_tiles (code : CanonicalTargetCode d) :
    (atOrigin code).tiles = code.tiles := rfl

@[simp] theorem atOrigin_temperature (code : CanonicalTargetCode d) :
    (atOrigin code).temperature = code.temperature := rfl

@[simp] theorem atOrigin_seed (code : CanonicalTargetCode d) :
    (atOrigin code).seed = code.seed.map (fun entry => (originCode, entry.2)) := rfl

@[simp] theorem atOrigin_seed_length (code : CanonicalTargetCode d) :
    (atOrigin code).seed.length = code.seed.length := List.length_map _

/-- Moving the seed leaves the decoded tiles alone. -/
@[simp] theorem atOrigin_tileOfId (code : CanonicalTargetCode d) (n : ℕ) :
    (atOrigin code).tileOfId n = code.tileOfId n := rfl

/-- Moving the seed leaves the tile inventory alone. -/
@[simp] theorem atOrigin_tileFinset (code : CanonicalTargetCode d) :
    (atOrigin code).tileFinset = code.tileFinset := rfl

/-- And the glue physics. -/
@[simp] theorem atOrigin_gluePhysics (code : CanonicalTargetCode d) :
    (atOrigin code).gluePhysics = code.gluePhysics := rfl

/-- **The decoded seed of a singleton code is the moved code's decoded seed,
translated by the entry's own position.** -/
theorem decodeSeed_eq_translate_atOrigin (code : CanonicalTargetCode d)
    {pos : PositionCode} {tid : ℕ} (h : code.seed = [(pos, tid)]) :
    code.decodeSeed =
      Configuration.translate (pos.decode d) (atOrigin code).decodeSeed := by
  funext p
  have hmoved : (atOrigin code).seed = [(originCode, tid)] := by
    rw [atOrigin_seed, h]; rfl
  show _ = (atOrigin code).decodeSeed (p - pos.decode d)
  simp only [decodeSeed, h, hmoved, List.find?_cons, List.find?_nil,
    originCode_decode, atOrigin_tileOfId]
  by_cases hp : pos.decode d = p
  · subst hp
    simp
    rfl
  · have hne : ¬ ((0 : Geometry.Position d) = p - pos.decode d) := by
      intro hzero
      exact hp (by
        have := sub_eq_zero.mp hzero.symm
        exact this.symm)
    simp [hp, hne]
    rfl

end CanonicalTargetCode
end Simulation
end Tile

namespace Tile.Simulation.CanonicalTargetCode
#check atOrigin
#check originCode_decode
#check decodeSeed_eq_translate_atOrigin

#print axioms originCode_decode
#print axioms atOrigin_seed_length
#print axioms decodeSeed_eq_translate_atOrigin
end Tile.Simulation.CanonicalTargetCode
