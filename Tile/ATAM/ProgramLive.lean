/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.ProgramTerminal

/-!
# Attachments survive a program seed

The converse of the previous file: an attachment the base system can make at a
cell the program does not occupy is still available in the patched and in the
programmed system.  A patch changes no strength offered to an old tile, and a
saturated seal changes none either, so the threshold test has the same answer
on both sides.

Terminality transfers one way and attachability the other, so the two systems
agree about which cells are still growing.  That is what a liveness or
no-dead-ends obligation needs in order to be checked on the bare system.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SeedPatchRun

variable {S : System d Label} (I : SeedPatchRun S)

/-- **An old attachment survives a patch.** -/
theorem canAttach_lift {A : S.State} (hA : S.FiniteProduces S.seedState A)
    {B : I.system.State} (hBA : B.1 = overlay I.patch A.1)
    {p : Geometry.Position d} (hpx : I.patch p = none)
    {t : TileType d (GluePort Label)} (hc : S.CanAttach A p t) :
    I.system.CanAttach B p t := by
  obtain ⟨ht, hvacA, hstr⟩ := hc
  have hvac : overlay I.patch A.1 p = none := by rw [overlay_of_none hpx]; exact hvacA
  refine ⟨Finset.mem_union_left _ ht, ?_, ?_⟩
  · change B.1 p = none
    rw [hBA]; exact hvac
  · change S.temperature ≤ attachmentStrength S.glue.interactionLaw B.1 p t
    rw [hBA, I.strength_eq A hA p hvac t ht]
    exact hstr

end SeedPatchRun

namespace SealedSeedRun

variable {S : System d Label} (I : SealedSeedRun S)

/-- **An old attachment survives a seal.** -/
theorem canAttach_lift {A : S.State} (hA : S.FiniteProduces S.seedState A)
    (hap : I.Apart A.1) {B : I.system.State} (hBA : B.1 = overlay I.extra A.1)
    {p : Geometry.Position d} (hpx : I.extra p = none)
    {t : TileType d (GluePort Label)} (hc : S.CanAttach A p t) :
    I.system.CanAttach B p t := by
  obtain ⟨ht, hvacA, hstr⟩ := hc
  have hvac : overlay I.extra A.1 p = none := by rw [overlay_of_none hpx]; exact hvacA
  refine ⟨Finset.mem_union_left _ ht, ?_, ?_⟩
  · change B.1 p = none
    rw [hBA]; exact hvac
  · change S.temperature ≤ attachmentStrength S.glue.interactionLaw B.1 p t
    rw [hBA, I.attachmentStrength_overlay hap (I.seed_le_overlay hA) hvac t]
    exact hstr

end SealedSeedRun

namespace ProgramSeed

variable {S : System d Label} (P : ProgramSeed S)

/-- **An old attachment survives a program seed.** -/
theorem canAttach_lift {A : S.State} (hA : S.FiniteProduces S.seedState A)
    {A' : P.sock.system.State} (hA' : P.sock.system.FiniteProduces
      P.sock.system.seedState A') (hA'A : A'.1 = overlay P.sock.patch A.1)
    (hap : P.scaf.Apart A'.1)
    {B : P.system.State} (hBA : B.1 = overlay P.scaf.extra A'.1)
    {p : Geometry.Position d} (hscaf : P.scaf.extra p = none)
    (hsock : P.sock.patch p = none)
    {t : TileType d (GluePort Label)} (hc : S.CanAttach A p t) :
    P.system.CanAttach B p t :=
  P.scaf.canAttach_lift hA' hap hBA hscaf
    (P.sock.canAttach_lift hA hA'A hsock hc)

/-- The programmed system is still growing exactly where the base one is, at
cells the program does not occupy. -/
theorem canAttach_iff {A : S.State} (hA : S.FiniteProduces S.seedState A)
    {A' : P.sock.system.State} (hA' : P.sock.system.FiniteProduces
      P.sock.system.seedState A') (hA'A : A'.1 = overlay P.sock.patch A.1)
    (hap : P.scaf.Apart A'.1)
    {B : P.system.State} (hBA : B.1 = overlay P.scaf.extra A'.1)
    {p : Geometry.Position d} (hscaf : P.scaf.extra p = none)
    (hsock : P.sock.patch p = none) {t : TileType d (GluePort Label)}
    (ht : t ∈ S.tileSet) :
    P.system.CanAttach B p t ↔ S.CanAttach A p t := by
  constructor
  · rintro ⟨-, hvac, hstr⟩
    rw [hBA] at hvac hstr
    have hvac' : overlay P.scaf.extra A'.1 p = none := hvac
    have h1 : S.temperature ≤
        attachmentStrength S.glue.interactionLaw (overlay P.scaf.extra A'.1) p t := hstr
    have h2 : S.temperature ≤ attachmentStrength S.glue.interactionLaw A'.1 p t := by
      rwa [show attachmentStrength S.glue.interactionLaw (overlay P.scaf.extra A'.1) p t =
        attachmentStrength S.glue.interactionLaw A'.1 p t from
        P.scaf.attachmentStrength_overlay hap (P.scaf.seed_le_overlay hA') hvac' t] at h1
    have hvacA' : A'.1 p = none := by rwa [overlay_of_none hscaf] at hvac'
    have hvacA : A.1 p = none := by
      rw [hA'A, overlay_of_none hsock] at hvacA'; exact hvacA'
    have hvac'' : overlay P.sock.patch A.1 p = none := by
      rw [overlay_of_none hsock]; exact hvacA
    rw [hA'A] at h2
    rw [show attachmentStrength S.glue.interactionLaw (overlay P.sock.patch A.1) p t =
      attachmentStrength S.glue.interactionLaw A.1 p t from
      P.sock.strength_eq A hA p hvac'' t ht] at h2
    exact ⟨ht, hvacA, h2⟩
  · exact P.canAttach_lift hA hA' hA'A hap hBA hscaf hsock

end ProgramSeed
end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms SeedPatchRun.canAttach_lift
#print axioms SealedSeedRun.canAttach_lift
#print axioms ProgramSeed.canAttach_lift
#print axioms ProgramSeed.canAttach_iff
end Tile.ATAM.System
