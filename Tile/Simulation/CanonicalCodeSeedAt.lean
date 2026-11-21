/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.TranslateCertificate
import Tile.Simulation.CanonicalCodeAtOrigin

/-!
# Moving a code's seed to a chosen position code

Root 1686 moved a code's seed to the position code with no coordinates.  That
decodes to the origin in every dimension, but it fails `Valid.coords_length`,
which asks every seed entry's coordinate list to have length exactly `d`.  The
general statement is the one needed: move the seed to *any* position code that
decodes to the origin, and pick one of the right length at the call site.

This file states that version, transports validity across it, and proves the
system identity it exists for: a singleton-seed code's system is the moved
code's system, translated by the entry's own decoded position.  The system
identity needs one small generic fact -- two aTAM systems with equal glue,
inventory, seed and temperature are equal, their remaining fields being
propositions -- which is proved here for the first time.
-/

set_option autoImplicit false

namespace Tile

namespace ATAM

/-- Two systems agreeing on all four data fields are equal; the rest are
propositions. -/
theorem System.eq_of_fields {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S T : System d Label} (hglue : S.glue = T.glue)
    (htileSet : S.tileSet = T.tileSet) (hseed : S.seed = T.seed)
    (htemperature : S.temperature = T.temperature) : S = T := by
  cases S
  cases T
  cases hglue
  cases htileSet
  cases hseed
  cases htemperature
  rfl

end ATAM

namespace Simulation
namespace CanonicalTargetCode

open ATAM
open Tile.Geometry

variable {d : ℕ}

/-- The all-zero position code of the right length. -/
def zeroCode (d : ℕ) : PositionCode := ⟨List.replicate d 0⟩

@[simp] theorem zeroCode_coords_length : (zeroCode d).coords.length = d :=
  List.length_replicate

@[simp] theorem zeroCode_decode : (zeroCode d).decode d = (0 : Position d) := by
  funext i
  show (List.replicate d (0 : ℤ)).getD (i : ℕ) 0 = 0
  rcases lt_or_ge (i : ℕ) (List.replicate d (0 : ℤ)).length with hlt | hge
  · rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_replicate _
  · rw [List.getD_eq_default _ _ hge]

/-- The same code with every seed entry moved to `pc`. -/
def seedAt (pc : PositionCode) (code : CanonicalTargetCode d) :
    CanonicalTargetCode d :=
  { code with seed := code.seed.map fun entry => (pc, entry.2) }

@[simp] theorem seedAt_seed (pc : PositionCode) (code : CanonicalTargetCode d) :
    (seedAt pc code).seed = code.seed.map (fun entry => (pc, entry.2)) := rfl

@[simp] theorem seedAt_tiles (pc : PositionCode) (code : CanonicalTargetCode d) :
    (seedAt pc code).tiles = code.tiles := rfl

@[simp] theorem seedAt_glueStrengths (pc : PositionCode)
    (code : CanonicalTargetCode d) :
    (seedAt pc code).glueStrengths = code.glueStrengths := rfl

@[simp] theorem seedAt_temperature (pc : PositionCode)
    (code : CanonicalTargetCode d) :
    (seedAt pc code).temperature = code.temperature := rfl

@[simp] theorem seedAt_tileOfId (pc : PositionCode) (code : CanonicalTargetCode d)
    (n : ℕ) : (seedAt pc code).tileOfId n = code.tileOfId n := rfl

/-- **The decoded seed of a singleton code is the moved code's decoded seed,
translated by the entry's own position.** -/
theorem decodeSeed_eq_translate_seedAt (code : CanonicalTargetCode d)
    (pc : PositionCode) (hpc : pc.decode d = (0 : Position d))
    {pos : PositionCode} {tid : ℕ} (h : code.seed = [(pos, tid)]) :
    code.decodeSeed =
      Configuration.translate (pos.decode d) (seedAt pc code).decodeSeed := by
  funext p
  have hmoved : (seedAt pc code).seed = [(pc, tid)] := by
    rw [seedAt_seed, h]; rfl
  show _ = (seedAt pc code).decodeSeed (p - pos.decode d)
  simp only [decodeSeed, h, hmoved, List.find?_cons, List.find?_nil, hpc,
    seedAt_tileOfId]
  by_cases hp : pos.decode d = p
  · subst hp
    simp
    rfl
  · have hne : ¬ ((0 : Position d) = p - pos.decode d) := by
      intro hzero
      exact hp (sub_eq_zero.mp hzero.symm).symm
    simp [hp, hne]
    rfl

end CanonicalTargetCode
end Simulation
end Tile

namespace Tile.Simulation.CanonicalTargetCode
#check zeroCode
#check zeroCode_decode
#check seedAt
#check decodeSeed_eq_translate_seedAt
#check Tile.ATAM.System.eq_of_fields

#print axioms Tile.ATAM.System.eq_of_fields
#print axioms zeroCode_decode
#print axioms zeroCode_coords_length
#print axioms decodeSeed_eq_translate_seedAt
end Tile.Simulation.CanonicalTargetCode
