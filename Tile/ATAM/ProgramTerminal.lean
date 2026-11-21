/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.ProgramSeed

/-!
# Terminality transfers through a program seed

If nothing can attach to a production of the base system, nothing can attach to
the corresponding production of the patched or programmed one.  The three tile
kinds are handled by the three facts the interfaces already carry: an old tile
is offered exactly the old strength, a patched tile is never enabled, and a
scaffold tile is never enabled.

This is the shape the quiescence and liveness obligations want: it lets a
terminal-state analysis be carried out on the bare system and then transported
to the programmed one, instead of being redone in the presence of the doors.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SeedPatchRun

variable {S : System d Label} (I : SeedPatchRun S)

/-- **Terminality transfers across a patch.** -/
theorem terminal_transfer {A : S.State} (hA : S.FiniteProduces S.seedState A)
    {B : I.system.State} (hBA : B.1 = overlay I.patch A.1)
    (hterm : ∀ p t, ¬ S.CanAttach A p t) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) : ¬ I.system.CanAttach B p t := by
  rintro ⟨hmem, hvac, hstr⟩
  rw [hBA] at hvac hstr
  have hvac' : overlay I.patch A.1 p = none := hvac
  have hstr' : S.temperature ≤
      attachmentStrength S.glue.interactionLaw (overlay I.patch A.1) p t := hstr
  obtain ⟨hpx, hvacA⟩ := I.vacant_split hvac'
  by_cases ht : t ∈ S.tileSet
  · refine hterm p t ⟨ht, hvacA, ?_⟩
    rwa [I.strength_eq A hA p hvac' t ht] at hstr'
  · have hu : t ∈ I.patchTiles := (Finset.mem_union.mp hmem).resolve_left ht
    have := I.fresh_not_enabled A hA p hvac' t hu ht
    omega

end SeedPatchRun

namespace SealedSeedRun

variable {S : System d Label} (I : SealedSeedRun S)

/-- **Terminality transfers across a seal.** -/
theorem terminal_transfer {A : S.State} (hA : S.FiniteProduces S.seedState A)
    (hap : I.Apart A.1) {B : I.system.State} (hBA : B.1 = overlay I.extra A.1)
    (hterm : ∀ p t, ¬ S.CanAttach A p t) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) : ¬ I.system.CanAttach B p t := by
  rintro ⟨hmem, hvac, hstr⟩
  rw [hBA] at hvac hstr
  have hvac' : overlay I.extra A.1 p = none := hvac
  have hstr' : S.temperature ≤
      attachmentStrength S.glue.interactionLaw (overlay I.extra A.1) p t := hstr
  have hpx : I.extra p = none := by
    by_contra h
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
    rw [overlay_of_some hu] at hvac'
    cases hvac'
  have hvacA : A.1 p = none := by rwa [overlay_of_none hpx] at hvac'
  by_cases ht : t ∈ S.tileSet
  · refine hterm p t ⟨ht, hvacA, ?_⟩
    rwa [I.attachmentStrength_overlay hap (I.seed_le_overlay hA) hvac' t] at hstr'
  · have hu : t ∈ I.extraTiles := (Finset.mem_union.mp hmem).resolve_left ht
    have := I.fresh_not_enabled A hA hap p hvac' t hu ht
    omega

end SealedSeedRun

namespace ProgramSeed

variable {S : System d Label} (P : ProgramSeed S)

/-- **Terminality transfers through a program seed.** -/
theorem terminal_transfer {A : S.State} (hA : S.FiniteProduces S.seedState A)
    {A' : P.sock.system.State} (hA' : P.sock.system.FiniteProduces
      P.sock.system.seedState A') (hA'A : A'.1 = overlay P.sock.patch A.1)
    (hap : P.scaf.Apart A'.1)
    {B : P.system.State} (hBA : B.1 = overlay P.scaf.extra A'.1)
    (hterm : ∀ p t, ¬ S.CanAttach A p t) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) : ¬ P.system.CanAttach B p t :=
  P.scaf.terminal_transfer hA' hap hBA
    (fun x u => P.sock.terminal_transfer hA hA'A hterm x u) p t

end ProgramSeed
end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms SeedPatchRun.terminal_transfer
#print axioms SealedSeedRun.terminal_transfer
#print axioms ProgramSeed.terminal_transfer
end Tile.ATAM.System
