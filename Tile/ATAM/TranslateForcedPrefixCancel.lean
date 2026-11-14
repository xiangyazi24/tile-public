/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.TranslateCancel
public import Tile.ATAM.TranslateForcedPrefix

@[expose] public section


/-! # Returning a translated forced prefix to the original system

`ForcedPrefix.translate` moves a globally forced finite execution together
with its system.  When translation is used only as a change of origin, the
translated-back system is propositionally equal to the original system.  This
file packages the dependent cast across that equality and records the three
observable fields that downstream geometry uses: raw states, positions, and
tiles.
-/

set_option autoImplicit false

namespace Tile.ATAM

open Tile.Geometry
open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace ForcedPrefix

/-- Transport a forced prefix across equality of its ambient systems. -/
def castSystem {S T : System d Label} {N : ℕ} (h : S = T)
    (P : ForcedPrefix S N) : ForcedPrefix T N := by
  subst T
  exact P

@[simp] theorem castSystem_raw
    {S T : System d Label} {N : ℕ} (h : S = T)
    (P : ForcedPrefix S N) (i : Fin (N + 1)) :
    ((P.castSystem h).state i).1 = (P.state i).1 := by
  subst T
  rfl

@[simp] theorem castSystem_pos
    {S T : System d Label} {N : ℕ} (h : S = T)
    (P : ForcedPrefix S N) (i : Fin N) :
    (P.castSystem h).pos i = P.pos i := by
  subst T
  rfl

@[simp] theorem castSystem_tile
    {S T : System d Label} {N : ℕ} (h : S = T)
    (P : ForcedPrefix S N) (i : Fin N) :
    (P.castSystem h).tile i = P.tile i := by
  subst T
  rfl

/-- Prove a forced prefix in coordinates shifted by `-v`, then return the
same execution to the original system. -/
def unnormalize (v : Position d) {S : System d Label} {N : ℕ}
    (P : ForcedPrefix (translateSystem (-v) S) N) : ForcedPrefix S N :=
  (P.translate v).castSystem (translateSystem_translateSystem_neg v S)

@[simp] theorem unnormalize_raw
    (v : Position d) {S : System d Label} {N : ℕ}
    (P : ForcedPrefix (translateSystem (-v) S) N)
    (i : Fin (N + 1)) :
    ((P.unnormalize v).state i).1 =
      (P.state i).1.translate v := by
  simp [unnormalize, translateState]

@[simp] theorem unnormalize_pos
    (v : Position d) {S : System d Label} {N : ℕ}
    (P : ForcedPrefix (translateSystem (-v) S) N)
    (i : Fin N) :
    (P.unnormalize v).pos i =
      Position.translate v (P.pos i) := by
  simp [unnormalize]

@[simp] theorem unnormalize_tile
    (v : Position d) {S : System d Label} {N : ℕ}
    (P : ForcedPrefix (translateSystem (-v) S) N)
    (i : Fin N) :
    (P.unnormalize v).tile i = P.tile i := by
  simp [unnormalize]

#print axioms castSystem_raw
#print axioms castSystem_pos
#print axioms castSystem_tile
#print axioms unnormalize_raw
#print axioms unnormalize_pos
#print axioms unnormalize_tile

end ForcedPrefix
end Tile.ATAM
