/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System
public import Tile.ATAM.LocalAttachment
public import Tile.ATAM.Connectivity

@[expose] public section

/-!
# A one-tile system (split from `Tile.Construction.Travel.TdnJ`)

`oneSeed` and `oneTileSystem`, moved verbatim from `Tile.Construction.Travel.TdnJ` (same names, same
namespace) so that reference systems built from them
(`Tile.Construction.Passes.Lift.Lift1J.globSys`,
`Tile.Construction.Passes.Lift.Lift1RouteJ.routeSys`) do not import the TDN pass stack and the Q6SER
data that `Tile.Construction.Travel.TdnJ` needs for its own theorems.
`Tile.Construction.Travel.TdnJ` imports this module.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Travel.TdnJ

open Tile.ATAM Tile.Geometry

/-! ## A one-tile system -/

section OneTile

variable {d : ℕ} {L : Type*} [DecidableEq L]

/-- One tile at the origin. -/
def oneSeed (t : TileType d (GluePort L)) : RawAssembly d (GluePort L) :=
  fun q => if q = 0 then some t else none

theorem oneSeed_support (t : TileType d (GluePort L)) : (oneSeed t).support = {0} := by
  ext p
  simp [Configuration.support, oneSeed]

/-- **A system with a one-tile seed**, temperature one. -/
def oneTileSystem (ph : GluePhysics L) (T : Finset (TileType d (GluePort L)))
    (t : TileType d (GluePort L)) (ht : t ∈ T) : System d L where
  glue := ph
  tileSet := T
  seed := oneSeed t
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [oneSeed_support]
    exact Set.finite_singleton _
  seed_isAssembly := by
    rw [IsAssembly, oneSeed_support]
    refine ⟨Set.singleton_nonempty _, ?_⟩
    intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl
  seed_usesOnly := by
    intro p a hp
    simp only [oneSeed] at hp
    split_ifs at hp
    obtain rfl := Option.some.inj hp
    exact ht
  seed_stable := stable_one_of_bindingConnected (by
    rw [BindingConnected, oneSeed_support]
    intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl)

end OneTile

end Tile.Construction.Travel.TdnJ
