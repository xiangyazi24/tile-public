/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SocketPatchVacant

/-!
# One socket per scaffold

The construction needs a socket for every candidate of every owner, so the
patch replaces a finite set of seed tiles rather than one.  Everything works as
before, cell by cell, with one extra observation: two patched tiles never bond
each other, because the added face always points the same way and a direction is
never its own opposite.

The obligations are the same five static facts as for a single socket, asked of
every patched cell.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A finite family of sockets: one cell each, all adding the same face with the
same fresh glue. -/
structure SocketFamily (S : System d Label) where
  /-- Which cells carry a socket. -/
  socket : Geometry.Position d → Prop
  decide : DecidablePred socket
  finite : {p | socket p}.Finite
  /-- The direction of the added face, the same at every socket. -/
  dir : Geometry.Direction d
  /-- The fresh glue. -/
  glue : Label
  /-- The tile the seed already carries at a socket. -/
  base : Geometry.Position d → TileType d (GluePort Label)
  seed_at : ∀ p, socket p → S.seed p = some (base p)
  base_blank : ∀ p, socket p → (base p) dir = none
  glue_fresh : ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some glue
  temp_one : S.temperature = 1
  base_not_enabled : ∀ A : S.State, S.FiniteProduces S.seedState A →
    ∀ p, A.1 p = none → ∀ c, socket c →
      attachmentStrength S.glue.interactionLaw A.1 p (base c) < S.temperature

namespace SocketFamily

variable {S : System d Label} (F : SocketFamily S)

attribute [local instance] SocketFamily.decide

/-- The replacement tile at a socket. -/
def patched (c : Geometry.Position d) : TileType d (GluePort Label) := fun e =>
  if e = F.dir then some F.glue else (F.base c) e

theorem patched_dir (c : Geometry.Position d) : F.patched c F.dir = some F.glue := by
  unfold patched; rw [if_pos rfl]

theorem patched_of_ne {c : Geometry.Position d} {e : Geometry.Direction d}
    (h : e ≠ F.dir) : F.patched c e = (F.base c) e := by
  unfold patched; rw [if_neg h]

/-- The patch assembly. -/
noncomputable def raw : RawAssembly d (GluePort Label) := fun p =>
  if F.socket p then some (F.patched p) else none

theorem raw_socket {p : Geometry.Position d} (h : F.socket p) :
    F.raw p = some (F.patched p) := by unfold raw; rw [if_pos h]

theorem raw_not_socket {p : Geometry.Position d} (h : ¬ F.socket p) : F.raw p = none := by
  unfold raw; rw [if_neg h]

theorem raw_eq_some {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h : F.raw p = some t) : F.socket p ∧ t = F.patched p := by
  by_cases hp : F.socket p
  · exact ⟨hp, (Option.some.inj ((F.raw_socket hp) ▸ h)).symm⟩
  · rw [F.raw_not_socket hp] at h; cases h

theorem support_subset : F.raw.support ⊆ {p | F.socket p} := by
  intro p hp
  by_contra hs
  exact hp (F.raw_not_socket hs)

end SocketFamily
end System
end ATAM
end Tile

namespace Tile.ATAM.System.SocketFamily
#print axioms patched
#print axioms raw
#print axioms raw_eq_some
#print axioms support_subset
end Tile.ATAM.System.SocketFamily
