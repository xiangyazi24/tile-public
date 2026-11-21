/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SealedImmutable

/-!
# A program seed: a socket patch and a scaffold sealed onto it

The two interfaces compose in one way only: first replace one seed tile by the
same tile plus a fresh socket face, then seal the scaffold onto the patched
seed.  A `ProgramSeed` packages that pair, and this file transports the
projection, the lift and the omega collapse through both layers at once, so
that later work can speak about the final system and land directly on a
production of the original one.

The point of the transport is that everything already proved about the base
system's runs survives verbatim: a production of the programmed system is the
scaffold overlaid on the patch overlaid on a production of the base system, and
the scaffold and patch cells keep their tiles forever.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A socket patch of a system, and a scaffold sealed onto the patched one. -/
structure ProgramSeed (S : System d Label) where
  sock : SeedPatchRun S
  scaf : SealedSeedRun sock.system

namespace ProgramSeed

variable {S : System d Label} (P : ProgramSeed S)

/-- The programmed system. -/
def system : System d Label := P.scaf.system

theorem system_tileSet :
    P.system.tileSet = (S.tileSet ∪ P.sock.patchTiles) ∪ P.scaf.extraTiles := rfl

theorem system_seed :
    P.system.seed = overlay P.scaf.extra (overlay P.sock.patch S.seed) := rfl

/-- **Projection through both layers.** -/
theorem projection {B : P.system.State}
    (hB : P.system.FiniteProduces P.system.seedState B) :
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧
      B.1 = overlay P.scaf.extra (overlay P.sock.patch A.1) := by
  obtain ⟨A', hA', -, hBA⟩ := P.scaf.projection hB
  obtain ⟨A, hA, hA'A⟩ := P.sock.projection hA'
  exact ⟨A, hA, by rw [hBA, hA'A]⟩

/-- **Lift through both layers**, for a base production the scaffold avoids. -/
theorem lift {A : S.State} (hA : S.FiniteProduces S.seedState A)
    (hap : ∀ p, P.scaf.extra p ≠ none → overlay P.sock.patch A.1 p = none) :
    ∃ B : P.system.State, P.system.FiniteProduces P.system.seedState B ∧
      B.1 = overlay P.scaf.extra (overlay P.sock.patch A.1) := by
  obtain ⟨A', hA', hA'A⟩ := P.sock.lift hA
  obtain ⟨B, hB, hBA⟩ := P.scaf.lift hA' (by rw [hA'A]; exact hap)
  exact ⟨B, hB, by rw [hBA, hA'A]⟩

/-- Every production of the programmed system stays inside the base bound plus
the two seeded footprints. -/
theorem support_of_finite {F : Set (Geometry.Position d)}
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : P.system.State} (hB : P.system.FiniteProduces P.system.seedState B) :
    B.1.support ⊆ P.scaf.extra.support ∪ (P.sock.patch.support ∪ F) := by
  obtain ⟨A, hA, hBA⟩ := P.projection hB
  rw [hBA, InertSeed.support_overlay, InertSeed.support_overlay]
  exact Set.union_subset_union_right _
    (Set.union_subset_union_right _ (hbound A hA))

/-- **Omega collapse.** -/
theorem finiteProduces_of_bounded {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : P.system.State} (hB : P.system.Producible B) :
    P.system.FiniteProduces P.system.seedState B := by
  refine P.scaf.finiteProduces_of_bounded (P.sock.patch_finite.union hF) ?_ hB
  intro A' hA'
  exact P.sock.support_of_finite hbound hA'

theorem projection_of_producible {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : P.system.State} (hB : P.system.Producible B) :
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧
      B.1 = overlay P.scaf.extra (overlay P.sock.patch A.1) :=
  P.projection (P.finiteProduces_of_bounded hF hbound hB)

/-! ## What the program pins down -/

/-- A scaffold cell keeps its tile in every production of the programmed
system. -/
theorem scaffold_immutable {B : P.system.State}
    (hB : P.system.FiniteProduces P.system.seedState B)
    {p : Geometry.Position d} {u : TileType d (GluePort Label)}
    (h : P.scaf.extra p = some u) : B.1 p = some u :=
  P.scaf.extra_immutable hB h

/-- **A door is a door.**  Nothing ever attaches at a scaffold cell. -/
theorem not_canAttach_scaffold {B : P.system.State}
    (hB : P.system.FiniteProduces P.system.seedState B)
    {p : Geometry.Position d} (h : P.scaf.extra p ≠ none)
    (t : TileType d (GluePort Label)) : ¬ P.system.CanAttach B p t :=
  P.scaf.not_canAttach_extra hB h t

/-- The socket keeps its patched tile. -/
theorem socket_immutable {B : P.system.State}
    (hB : P.system.FiniteProduces P.system.seedState B)
    {p : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hx : P.scaf.extra p = none) (h : P.sock.patch p = some u) : B.1 p = some u := by
  obtain ⟨A', hA', -, hBA⟩ := P.scaf.projection hB
  rw [hBA, overlay_of_none hx]
  exact P.sock.patch_immutable hA' h

end ProgramSeed
end System
end ATAM
end Tile

namespace Tile.ATAM.System.ProgramSeed
#print axioms system
#print axioms projection
#print axioms lift
#print axioms finiteProduces_of_bounded
#print axioms scaffold_immutable
#print axioms not_canAttach_scaffold
#print axioms socket_immutable
end Tile.ATAM.System.ProgramSeed
