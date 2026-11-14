/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.ForcedPrefix
public import Tile.ATAM.TranslateRun

@[expose] public section


/-!
# Forced prefixes commute with lattice translation

`PlacementRun.translate` transports one chosen chronology.  A
`ForcedPrefix` carries the stronger fact that the recorded attachment is the
only attachment at every cut.  Translation preserves that fact as well: the
inventory and glue physics are unchanged, while candidate positions move by a
bijection of the integer lattice.

This is useful for right-anchored word gadgets.  They can be proved once in a
local coordinate frame and then placed at the word-dependent launch offset
without restating their frontier certificate.
-/

set_option autoImplicit false

namespace Tile.ATAM

open Tile.Geometry
open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A legal attachment in a translated state is exactly the corresponding
attachment in the source state. -/
theorem System.canAttach_translate_iff
    (v : Position d) (S : System d Label) (before : S.State)
    (p : Position d) (tile : TileType d (GluePort Label)) :
    (translateSystem v S).CanAttach (translateState v S before)
        (Position.translate v p) tile ↔
      S.CanAttach before p tile := by
  simp only [System.CanAttach, translateSystem_tileSet,
    translateSystem_temperature, translateSystem_glue, translateState]
  exact and_congr Iff.rfl
    (enabledAt_translate_iff S.temperature S.glue.interactionLaw before.1 v p tile)

namespace ForcedPrefix

variable {S : System d Label} {N : ℕ}

/-- Translate every state and placement of a forced prefix.  Global
uniqueness is reflected through the inverse lattice translation. -/
def translate (v : Position d) (P : ForcedPrefix S N) :
    ForcedPrefix (translateSystem v S) N where
  state i := translateState v S (P.state i)
  pos i := Position.translate v (P.pos i)
  tile i := P.tile i
  legal i := System.canAttach_translateState v S (P.legal i)
  next i := by
    rw [← System.translateState_attachState v S (P.legal i)]
    exact congrArg (translateState v S) (P.next i)
  unique i p tile := by
    have hcan :
        (translateSystem v S).CanAttach
            (translateState v S (P.state i.castSucc)) p tile ↔
          S.CanAttach (P.state i.castSucc)
            (Position.translate (-v) p) tile := by
      simpa using System.canAttach_translate_iff v S
        (P.state i.castSucc) (Position.translate (-v) p) tile
    rw [hcan, P.unique i]
    constructor
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      have := congrArg (Position.translate v) hp
      simpa using this
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      rw [hp, Position.translate_neg]

@[simp] theorem translate_state
    (v : Position d) (P : ForcedPrefix S N) (i : Fin (N + 1)) :
    (P.translate v).state i = translateState v S (P.state i) := rfl

@[simp] theorem translate_pos
    (v : Position d) (P : ForcedPrefix S N) (i : Fin N) :
    (P.translate v).pos i = Position.translate v (P.pos i) := rfl

@[simp] theorem translate_tile
    (v : Position d) (P : ForcedPrefix S N) (i : Fin N) :
    (P.translate v).tile i = P.tile i := rfl

#print axioms System.canAttach_translate_iff
#print axioms ForcedPrefix.translate
#print axioms translate_state
#print axioms translate_pos
#print axioms translate_tile

end ForcedPrefix
end Tile.ATAM
