/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SocketPatch

/-!
# What a sealed extension pins down forever

A cell of the extra assembly carries its seeded tile in **every** production of
the extended system, and never carries anything else.  This is what makes a
steric door a door: the blocked cell is occupied from the start and stays
occupied by the same tile, so nothing the system can do will ever put a runtime
tile there.

The same statement for a patched cell says the patched tile stays where it was
put, which is what keeps a socket a socket.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SealedSeedRun

variable {S : System d Label} (I : SealedSeedRun S)

/-- **An extra cell is immutable.**  Every seed-rooted finite production of the
extended system carries the seeded tile at every extra cell. -/
theorem extra_immutable {B : I.system.State}
    (hB : I.system.FiniteProduces I.system.seedState B)
    {p : Geometry.Position d} {u : TileType d (GluePort Label)}
    (h : I.extra p = some u) : B.1 p = some u := by
  obtain ⟨A, -, -, hBA⟩ := I.projection hB
  rw [hBA]
  exact overlay_of_some h

/-- An extra cell never carries anything but its seeded tile. -/
theorem extra_eq_of_mem {B : I.system.State}
    (hB : I.system.FiniteProduces I.system.seedState B)
    {p : Geometry.Position d} {u v : TileType d (GluePort Label)}
    (h : I.extra p = some u) (hv : B.1 p = some v) : v = u :=
  Option.some.inj ((I.extra_immutable hB h) ▸ hv).symm

/-- Under a finite base bound the same holds of every producible state. -/
theorem extra_immutable_of_producible {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.Producible B)
    {p : Geometry.Position d} {u : TileType d (GluePort Label)}
    (h : I.extra p = some u) : B.1 p = some u :=
  I.extra_immutable (I.finiteProduces_of_bounded hF hbound hB) h

/-- Nothing ever attaches at an extra cell, because it is never vacant. -/
theorem extra_not_vacant {B : I.system.State}
    (hB : I.system.FiniteProduces I.system.seedState B)
    {p : Geometry.Position d} (h : I.extra p ≠ none) : B.1 p ≠ none := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
  rw [I.extra_immutable hB hu]
  exact Option.some_ne_none _

theorem not_canAttach_extra {B : I.system.State}
    (hB : I.system.FiniteProduces I.system.seedState B)
    {p : Geometry.Position d} (h : I.extra p ≠ none)
    (t : TileType d (GluePort Label)) : ¬ I.system.CanAttach B p t := by
  intro hc
  exact I.extra_not_vacant hB h hc.2.1

end SealedSeedRun

namespace SeedPatchRun

variable {S : System d Label} (I : SeedPatchRun S)

/-- A patched cell carries its patched tile in every production. -/
theorem patch_immutable {B : I.system.State}
    (hB : I.system.FiniteProduces I.system.seedState B)
    {p : Geometry.Position d} {u : TileType d (GluePort Label)}
    (h : I.patch p = some u) : B.1 p = some u := by
  obtain ⟨A, -, hBA⟩ := I.projection hB
  rw [hBA]
  exact overlay_of_some h

end SeedPatchRun
end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms SealedSeedRun.extra_immutable
#print axioms SealedSeedRun.extra_eq_of_mem
#print axioms SealedSeedRun.extra_immutable_of_producible
#print axioms SealedSeedRun.not_canAttach_extra
#print axioms SeedPatchRun.patch_immutable
end Tile.ATAM.System
