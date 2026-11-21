/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SocketFamilyRun

/-!
# A family of sockets, as a seed patch

Assembling the pieces: a socket family is a production-quantified seed patch,
and when the tiles it replaces belong to a confined class of glues the dynamic
field is free, so the whole thing is built from static data asked of every
socket.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SocketFamily

variable {S : System d Label} (F : SocketFamily S)

attribute [local instance] SocketFamily.decide

/-- The tiles the family introduces. -/
noncomputable def tiles : Finset (TileType d (GluePort Label)) :=
  F.finite.toFinset.image F.patched

theorem patched_mem {c : Geometry.Position d} (hc : F.socket c) :
    F.patched c ∈ F.tiles :=
  Finset.mem_image_of_mem _ (by rw [Set.Finite.mem_toFinset]; exact hc)

theorem tiles_cases {u : TileType d (GluePort Label)} (hu : u ∈ F.tiles) :
    ∃ c, F.socket c ∧ u = F.patched c := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨c, by rwa [Set.Finite.mem_toFinset] at hc, rfl⟩

/-- **A family of sockets is a seed patch.** -/
noncomputable def toRun : SeedPatchRun S where
  patch := F.raw
  patchTiles := F.tiles
  patch_finite := F.finite.subset F.support_subset
  patch_usesOnly := by
    intro p t hp
    obtain ⟨hs, rfl⟩ := F.raw_eq_some hp
    exact F.patched_mem hs
  patch_in_seed := by
    intro p hp
    by_cases h : F.socket p
    · rw [F.seed_at p h]; exact Option.some_ne_none _
    · exact absurd (F.raw_not_socket h) hp
  seed_isAssembly := by
    have h := S.seed_isAssembly
    unfold IsAssembly at h ⊢
    rw [F.support_eq]
    exact h
  seed_stable := by
    rw [F.temp_one]
    exact stable_one_of_bindingConnected F.seed_bindingConnected
  strength_eq := by
    intro A hA p _ t ht
    have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
    exact F.strength_eq_aux A.1 (fun c hc => hsub c (F.base c) (F.seed_at c hc)) p t
      (fun e => F.glue_fresh t ht e)
  fresh_not_enabled := by
    intro A hA p hvac u hu _
    obtain ⟨c, hc, rfl⟩ := F.tiles_cases hu
    have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
    rw [F.strength_patched_eq A.1 A.2.1 (fun x hx => hsub x (F.base x) (F.seed_at x hx)) p c hc]
    refine F.base_not_enabled A hA p ?_ c hc
    by_contra hne
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    have : overlay F.raw A.1 p ≠ none := by
      cases hx : F.raw p with
      | none => rw [overlay_of_none hx, hw]; exact Option.some_ne_none _
      | some v => rw [overlay_of_some hx]; exact Option.some_ne_none _
    exact this hvac

theorem toRun_patch : F.toRun.patch = F.raw := rfl

end SocketFamily

/-- **A socket family from static censuses.**  The dynamic field is supplied by
the confinement of the glue class the replaced tiles belong to. -/
noncomputable def SocketFamily.ofConfined {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G)
    (socket : Geometry.Position d → Prop) (dec : DecidablePred socket)
    (fin : {p | socket p}.Finite)
    (dir : Geometry.Direction d) (glue : Label)
    (base : Geometry.Position d → TileType d (GluePort Label))
    (seed_at : ∀ p, socket p → S.seed p = some (base p))
    (above_vacant : ∀ p, socket p → S.seed (nbr p dir) = none)
    (glue_fresh : ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some glue)
    (temp_one : S.temperature = 1)
    (base_pure : ∀ p, socket p → PureGlue G (base p)) : SocketFamily S where
  socket := socket
  decide := dec
  finite := fin
  dir := dir
  glue := glue
  base := base
  seed_at := seed_at
  base_blank := fun p hp =>
    SocketPatch.blank_of_confined C (seed_at p hp) (base_pure p hp) (above_vacant p hp)
  glue_fresh := glue_fresh
  temp_one := temp_one
  base_not_enabled := by
    intro A hA p hvac c hc
    rw [C.not_enabled_of_produces hA hvac (base_pure c hc), temp_one]
    exact Nat.zero_lt_one

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms SocketFamily.tiles
#print axioms SocketFamily.toRun
#print axioms SocketFamily.ofConfined
end Tile.ATAM.System
