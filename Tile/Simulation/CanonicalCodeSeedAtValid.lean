/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CanonicalCodeSeedAt

/-!
# Moving the seed keeps the code valid, and moves the system

Two facts finish the code half of the normalization.

Validity transports.  Seven of the ten clauses do not mention the seed's
position at all; the coordinate-length clause holds by choosing a position code
of the right length; and the two dynamic clauses -- the seed being an assembly
and being stable -- transport because the moved seed is the original translated
back (`ATAM.TranslationDynamics.isAssembly_translate`, `stable_translate`).
Position-nondegeneracy is trivial for a singleton seed.

And the system moves with it: a singleton-seed code's system is the moved code's
system, translated by the entry's own decoded position.  That is the identity
the endgame needs in order to hand the compiler a code whose seed sits at the
origin.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace CanonicalTargetCode

open ATAM
open Tile.Geometry

variable {d : ℕ}

/-- The moved seed is the original seed, translated back. -/
theorem decodeSeed_seedAt_eq (code : CanonicalTargetCode d)
    (pc : PositionCode) (hpc : pc.decode d = (0 : Position d))
    {pos : PositionCode} {tid : ℕ} (h : code.seed = [(pos, tid)]) :
    (seedAt pc code).decodeSeed =
      Configuration.translate (-(pos.decode d)) code.decodeSeed := by
  rw [decodeSeed_eq_translate_seedAt code pc hpc h]
  exact (Configuration.translate_neg (pos.decode d) _).symm

/-- **Validity transports.** -/
theorem seedAt_valid (code : CanonicalTargetCode d) (hcode : code.Valid)
    (pc : PositionCode) (hpc : pc.decode d = (0 : Position d))
    (hlen : pc.coords.length = d)
    {pos : PositionCode} {tid : ℕ} (h : code.seed = [(pos, tid)]) :
    (seedAt pc code).Valid where
  faces_length := hcode.faces_length
  glue_lt := hcode.glue_lt
  coords_length := by
    intro entry hentry
    rw [seedAt_seed] at hentry
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hentry
    exact hlen
  tileId_lt := by
    intro entry hentry
    rw [seedAt_seed] at hentry
    obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp hentry
    exact hcode.tileId_lt e hmem
  tiles_nodup := hcode.tiles_nodup
  seed_positions_nodup := by
    rw [seedAt_seed, h]
    simp
  temperature_pos := hcode.temperature_pos
  seed_isAssembly := by
    rw [decodeSeed_seedAt_eq code pc hpc h]
    exact ATAM.TranslationDynamics.isAssembly_translate _ hcode.seed_isAssembly
  seed_stable := by
    rw [decodeSeed_seedAt_eq code pc hpc h]
    exact ATAM.TranslationDynamics.stable_translate _ _ hcode.seed_stable

/-- **The system moves with the seed.** -/
theorem system_eq_translateSystem (code : CanonicalTargetCode d)
    (hcode : code.Valid) (pc : PositionCode)
    (hpc : pc.decode d = (0 : Position d))
    (h0 : (seedAt pc code).Valid)
    {pos : PositionCode} {tid : ℕ} (h : code.seed = [(pos, tid)]) :
    code.system hcode =
      ATAM.TranslationDynamics.translateSystem (pos.decode d)
        ((seedAt pc code).system h0) := by
  refine ATAM.System.eq_of_fields rfl rfl ?_ rfl
  rw [CanonicalTargetCode.system_seed,
    ATAM.TranslationDynamics.translateSystem_seed,
    CanonicalTargetCode.system_seed]
  exact decodeSeed_eq_translate_seedAt code pc hpc h

end CanonicalTargetCode
end Simulation
end Tile

namespace Tile.Simulation.CanonicalTargetCode
#check decodeSeed_seedAt_eq
#check seedAt_valid
#check system_eq_translateSystem

#print axioms decodeSeed_seedAt_eq
#print axioms seedAt_valid
#print axioms system_eq_translateSystem
end Tile.Simulation.CanonicalTargetCode
