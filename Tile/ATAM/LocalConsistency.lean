/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Terminal

@[expose] public section


/-!
# Local consistency

Doty et al.'s locally consistent class combines two independent restrictions:
every producible attachment binds with exactly the temperature, and no
producible assembly contains a glue mismatch.  Neither restriction is part of
the standard aTAM transition rule.

The equality-based mismatch predicate below is deliberately specific to
standard `GluePort` systems.  The generic interaction-law substrate remains
unchanged, so future models can supply their own contact-compatibility notion.
-/

namespace Tile
namespace ATAM

/-- Every pair of occupied face-neighbors exposes equal standard glue ports.
This is stronger and cleaner than merely saying that unequal positive glues
do not contribute a bond: local consistency forbids the unequal contact. -/
def NoGlueMismatches {d : ℕ} {Label : Type*}
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p direction first second,
    assembly p = some first →
      assembly (Geometry.Position.translate direction.step p) = some second →
        first direction = second direction.opposite

/-- Replacing one cell by a tile whose ports agree with every old occupied
neighbor preserves mismatch-freedom.  The reverse-contact branch is derived
from the opposite lattice direction rather than treated as a second visual
case. -/
theorem NoGlueMismatches.place {d : ℕ} {Label : Type*}
    {assembly : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {placed : TileType d (GluePort Label)}
    (hold : NoGlueMismatches assembly)
    (hcontacts : ∀ direction neighbor,
      assembly (Geometry.Position.translate direction.step p) = some neighbor →
        placed direction = neighbor direction.opposite) :
    NoGlueMismatches (assembly.place p placed) := by
  intro q direction first second hfirst hsecond
  by_cases hqp : q = p
  · subst q
    have hfirstPlaced : first = placed :=
      Configuration.value_unique hfirst (Configuration.place_same _ _ _)
    subst first
    have hneighborNe :
        Geometry.Position.translate direction.step p ≠ p :=
      (Geometry.Adjacent.ne (Geometry.Adjacent.of_step p direction)).symm
    rw [Configuration.place_of_ne _ _ hneighborNe] at hsecond
    exact hcontacts direction second hsecond
  · rw [Configuration.place_of_ne _ _ hqp] at hfirst
    by_cases hneighbor :
        Geometry.Position.translate direction.step q = p
    · have hsecondPlaced : second = placed := by
        have hplaced : assembly.place p placed
            (Geometry.Position.translate direction.step q) = some placed := by
          rw [hneighbor]
          exact Configuration.place_same _ _ _
        exact Configuration.value_unique hsecond hplaced
      subst second
      have hreverse :
          Geometry.Position.translate direction.opposite.step p = q := by
        rw [← hneighbor]
        simp
      have hq : assembly
          (Geometry.Position.translate direction.opposite.step p) =
          some first := by
        rw [hreverse]
        exact hfirst
      have hmatch := hcontacts direction.opposite first hq
      simpa using hmatch.symm
    · rw [Configuration.place_of_ne _ _ hneighbor] at hsecond
      exact hold q direction first second hfirst hsecond

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every enabled attachment from a producible state has no excess initial
binding strength. -/
def ExactThresholdGrowth (S : System d Label) : Prop :=
  ∀ state, S.Producible state → ∀ p tile,
    S.CanAttach state p tile →
      attachmentStrength S.glue.interactionLaw state.1 p tile = S.temperature

/-- No finite or omega producible assembly contains a standard-glue
mismatch. -/
def ProduciblyMismatchFree (S : System d Label) : Prop :=
  ∀ state, S.Producible state → NoGlueMismatches state.1

/-- The natural temperature-parametric form of the class cited by Meunier et
al.; the cited construction specializes it to temperature two. -/
def LocallyConsistent (S : System d Label) : Prop :=
  S.ExactThresholdGrowth ∧ S.ProduciblyMismatchFree

end System
end ATAM
end Tile
