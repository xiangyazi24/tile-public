/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.TranslateForcedPrefix
public import Tile.ATAM.Frontier

@[expose] public section


/-! # Exact frontiers commute with lattice translation

`EnabledFrontier` packages the complete finite set of legal attachments at a
state.  Translation changes only their positions.  This file records that
equivalence so a local gadget certificate can be placed at a word-dependent
absolute offset without re-proving its whole-inventory frontier.
-/

set_option autoImplicit false

namespace Tile.ATAM

open Tile.Geometry
open Tile.ATAM.TranslationDynamics

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Position d)]

namespace EnabledFrontier

/-- Move every enabled attachment with the assembly. -/
def translate {S : System d Label} {state : S.State}
    (v : Position d) (frontier : EnabledFrontier S state) :
    EnabledFrontier (translateSystem v S) (translateState v S state) where
  moves := frontier.moves.image fun move =>
    (Position.translate v move.1, move.2)
  exact := by
    intro p tile
    constructor
    · intro hmem
      obtain ⟨move, hmove, heq⟩ := Finset.mem_image.mp hmem
      rcases move with ⟨sourcePosition, sourceTile⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hsource : S.CanAttach state sourcePosition sourceTile :=
        (frontier.exact sourcePosition sourceTile).mp hmove
      exact System.canAttach_translateState v S hsource
    · intro htarget
      let sourcePosition := Position.translate (-v) p
      have hsource : S.CanAttach state sourcePosition tile := by
        apply (System.canAttach_translate_iff v S state sourcePosition tile).mp
        simpa [sourcePosition]
      apply Finset.mem_image.mpr
      refine ⟨(sourcePosition, tile),
        (frontier.exact sourcePosition tile).mpr hsource, ?_⟩
      apply Prod.ext
      · simp [sourcePosition]
      · rfl

@[simp]
theorem translate_moves {S : System d Label} {state : S.State}
    (v : Position d) (frontier : EnabledFrontier S state) :
    (frontier.translate v).moves = frontier.moves.image (fun move =>
      (Position.translate v move.1, move.2)) := rfl

/-- A singleton exact frontier remains singleton at the translated cell. -/
theorem translate_moves_singleton {S : System d Label} {state : S.State}
    (v : Position d) (frontier : EnabledFrontier S state)
    (position : Position d) (tile : TileType d (GluePort Label))
    (hmoves : frontier.moves = {(position, tile)}) :
    (frontier.translate v).moves =
      {((Position.translate v position), tile)} := by
  rw [translate_moves, hmoves]
  simp

#print axioms translate
#print axioms translate_moves
#print axioms translate_moves_singleton

end EnabledFrontier
end Tile.ATAM
