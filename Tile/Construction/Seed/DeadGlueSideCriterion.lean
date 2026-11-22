/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.CompilerC7
import Tile.Simulation.CanonicalSeedSerialization

/-!
# The compiler's seed-output-side criterion is strictly stronger than the printed one

§4.2.6 gives the seed one output superside "corresponding to each side of `s`
which has a glue".  `Tile.Construction.Seed.CompilerC7.hasGlue` transcribes that wording literally.
The compiler does not use it: `Tile.Construction.Seed.CompilerC7.writesSide` asks instead that some
inventory tile can actually bind across that side, and `Tile.Construction.Seed.CompilerC7`'s own
docstrings explain why -- writing an all-`n` superside at a side no tile
matches is not inert, it starts a probe in the neighbouring block which wins
that block's empty competition and owns its centre, so the block never decodes
and the equivalent-productions clause breaks.

Only one direction of the comparison was recorded: `hasGlue_of_writesSide`.
The failure of the converse was asserted in prose and never proved, so nothing
in the development ruled out the two criteria agreeing on every valid code --
in which case every statement phrased over `writesSide` would silently be the
literal one.  This file settles it with a witness.

The witness is the smallest possible dead glue: one glue of strength one, one
tile carrying it on its north face and blank elsewhere, that tile alone at the
origin, temperature one.  The tile's north face has positive strength, so the
printed criterion holds on the north side; nothing in the inventory shows that
glue on its south face, so no tile binds there and the compiler writes nothing.

This is a specification mismatch recorded as errata, not a refutation: the
printed clause is a design instruction, and the development deviates from it
deliberately and with a stated reason.  What is proved here is only that the
deviation is real rather than vacuous.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.DeadGlueSideCriterion

open Tile.ATAM
open Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Encoding.TileSetEncoder (Side4)

/-- The canonical four-face order for dimension two is
`W, E, S, N` (`directionIndex e = 2 * e.axis + directionSignBit e.sign`, with
`negative ↦ 0` and `positive ↦ 1`), so the north face is index `3`.  This tile
carries glue `0` there and nothing anywhere else. -/
def deadGlueTile : TileCode := ⟨[none, none, none, some 0]⟩

/-- The origin of the plane. -/
def deadGlueRoot : PositionCode := ⟨[0, 0]⟩

/-- One tile, one glue of strength one on its north face, that tile alone at
the origin, temperature one. -/
def deadGlueCode : CanonicalTargetCode 2 where
  glueStrengths := [1]
  tiles := [deadGlueTile]
  seed := [(deadGlueRoot, 0)]
  temperature := 1

theorem deadGlueCode_decodeSeed_eq_raw :
    deadGlueCode.decodeSeed =
      System.SingletonRoot.raw (deadGlueRoot.decode 2) (deadGlueCode.tileOfId 0) := by
  simpa [deadGlueCode, CanonicalTargetCode.withSeed] using
    (deadGlueCode.withSeed_singleton_decodeSeed_eq_raw (deadGlueRoot, 0))

/-- The witness really is a well-formed target code. -/
theorem deadGlueCode_valid : deadGlueCode.Valid := by
  refine
    { faces_length := ?_
      glue_lt := ?_
      coords_length := ?_
      tileId_lt := ?_
      tiles_nodup := ?_
      seed_positions_nodup := ?_
      temperature_pos := ?_
      seed_isAssembly := ?_
      seed_stable := ?_ }
  · intro tile htile
    simp [deadGlueCode] at htile
    subst tile
    rfl
  · intro tile htile glueId hglue
    simp [deadGlueCode] at htile
    subst tile
    simp [deadGlueTile] at hglue
    simp [deadGlueCode]
    omega
  · intro entry hentry
    simp [deadGlueCode] at hentry
    subst entry
    rfl
  · intro entry hentry
    simp [deadGlueCode] at hentry
    subst entry
    decide
  · simp [deadGlueCode]
  · simp [deadGlueCode]
  · simp [deadGlueCode]
  · rw [deadGlueCode_decodeSeed_eq_raw]
    exact System.SingletonRoot.raw_isAssembly _ _
  · rw [deadGlueCode_decodeSeed_eq_raw]
    exact stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected
        deadGlueCode.gluePhysics.interactionLaw
        (deadGlueRoot.decode 2) (deadGlueCode.tileOfId 0))

/-- The printed criterion holds on the north side: that face carries a glue of
positive strength. -/
theorem hasGlue_deadGlueCode_N : Tile.Construction.Seed.CompilerC7.hasGlue deadGlueCode Side4.N =
    true := by
  decide

/-- The compiler's criterion fails on the same side: no inventory tile binds
across it, so the seed writes nothing there. -/
theorem writesSide_deadGlueCode_N : Tile.Construction.Seed.CompilerC7.writesSide deadGlueCode
    Side4.N = false := by
  decide

/-- **The compiler's seed-output-side criterion is strictly stronger than the
printed one.**

First conjunct: on every valid code the compiler's criterion implies the
printed one (this is `Tile.Construction.Seed.CompilerC7.hasGlue_of_writesSide`).

Second conjunct: the converse fails, on a valid code, at an exhibited side.  So
the deviation recorded in `Tile.Construction.Seed.CompilerC7`'s docstrings is real, and a statement
phrased over `writesSide` is strictly weaker than the printed clause rather
than an equivalent rephrasing of it. -/
theorem compiler_sideCriterion_strictly_stronger :
    (∀ (code : CanonicalTargetCode 2), code.Valid → ∀ s : Side4,
      Tile.Construction.Seed.CompilerC7.writesSide code s = true →
          Tile.Construction.Seed.CompilerC7.hasGlue code s = true) ∧
    (∃ code : CanonicalTargetCode 2, ∃ _ : code.Valid, ∃ s : Side4,
      Tile.Construction.Seed.CompilerC7.hasGlue code s = true ∧
          Tile.Construction.Seed.CompilerC7.writesSide code s = false) :=
  ⟨fun code hcode s h => Tile.Construction.Seed.CompilerC7.hasGlue_of_writesSide code hcode s h,
   ⟨deadGlueCode, deadGlueCode_valid, Side4.N,
     hasGlue_deadGlueCode_N, writesSide_deadGlueCode_N⟩⟩

end Tile.Construction.Seed.DeadGlueSideCriterion
