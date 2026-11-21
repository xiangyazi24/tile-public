/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Frontier

/-!
# Frontier updates for a route tile with one occupied side branch

Some temperature-one route tiles expose three nonblank faces. One face meets
the predecessor, a second meets an already occupied blocker, and only the third
may create a new attachment. This file gives that geometry its own interface,
so such stages cannot be passed through the two-face serial theorem.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

/-- Exactly three designated nonblank faces, pairwise distinct. -/
structure ThreeNonblankFaces
    (u : TileType d (GluePort Label))
    (inD blockedD outD : Geometry.Direction d) : Prop where
  in_ne_blocked : inD ≠ blockedD
  in_ne_out : inD ≠ outD
  blocked_ne_out : blockedD ≠ outD
  in_nonblank : u inD ≠ none
  blocked_nonblank : u blockedD ≠ none
  out_nonblank : u outD ≠ none
  blank_other : ∀ e,
    e ≠ inD → e ≠ blockedD → e ≠ outD → u e = none

/-- With predecessor and side-branch neighbours occupied, only the designated
outward face can contribute a new move. -/
theorem mem_newMoves_of_three_nonblank
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n : Geometry.Position d}
    {u : TileType d (GluePort Label)}
    {inD blockedD outD : Geometry.Direction d}
    (hfaces : ThreeNonblankFaces u inD blockedD outD)
    (hinOcc : ¬ Configuration.Vacant A (nbr n inD))
    (hblockedOcc : ¬ Configuration.Vacant A (nbr n blockedD))
    (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    (p, t) ∈ newMoves S A n u ↔
      p = nbr n outD ∧
        Configuration.Vacant A p ∧
        t ∈ incomingTiles S u outD := by
  simp only [newMoves, Finset.mem_biUnion, Finset.mem_image,
    mem_vacantOutDirs, Prod.mk.injEq]
  constructor
  · rintro ⟨e, hvac, t', ht', hp, rfl⟩
    by_cases hout : e = outD
    · subst hout
      exact ⟨hp.symm, hp ▸ hvac, ht'⟩
    · by_cases hin : e = inD
      · subst hin
        exact absurd hvac hinOcc
      · by_cases hblocked : e = blockedD
        · subst hblocked
          exact absurd hvac hblockedOcc
        · rw [incomingTiles_of_blank
            (hfaces.blank_other e hin hblocked hout)] at ht'
          exact absurd ht' (by simp)
  · rintro ⟨rfl, hvac, ht⟩
    exact ⟨outD, hvac, t, ht, rfl, rfl⟩

/-- A three-face route cell with one open receiver creates exactly one move. -/
theorem newMoves_three_nonblank_eq_singleton
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n : Geometry.Position d}
    {u u' : TileType d (GluePort Label)}
    {inD blockedD outD : Geometry.Direction d}
    (hfaces : ThreeNonblankFaces u inD blockedD outD)
    (hinOcc : ¬ Configuration.Vacant A (nbr n inD))
    (hblockedOcc : ¬ Configuration.Vacant A (nbr n blockedD))
    (houtVac : Configuration.Vacant A (nbr n outD))
    (hincoming : incomingTiles S u outD = {u'}) :
    newMoves S A n u = {(nbr n outD, u')} := by
  ext ⟨p, t⟩
  rw [mem_newMoves_of_three_nonblank hfaces hinOcc hblockedOcc,
    Finset.mem_singleton, Prod.mk.injEq,
    hincoming, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, -, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, houtVac, rfl⟩

/-- Consuming a singleton three-face frontier yields the singleton outward
receiver frontier. -/
theorem EnabledFrontier.advance_moves_three_nonblank_singleton
    {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st)
    (hτ : S.temperature = 1)
    {n : Geometry.Position d}
    {u u' : TileType d (GluePort Label)}
    (hF : F.moves = {(n, u)})
    (hu : S.CanAttach st n u)
    {inD blockedD outD : Geometry.Direction d}
    (hfaces : ThreeNonblankFaces u inD blockedD outD)
    (hinOcc : ¬ Configuration.Vacant st.1 (nbr n inD))
    (hblockedOcc : ¬ Configuration.Vacant st.1 (nbr n blockedD))
    (houtVac : Configuration.Vacant st.1 (nbr n outD))
    (huniq : UniqueIncomingTile S outD.opposite (u outD) u') :
    (F.advance hτ hu).moves = {(nbr n outD, u')} := by
  show (F.moves.filter fun m => m.1 ≠ n) ∪
      newMoves S st.1 n u = _
  rw [advance_moves_eq F hF,
    newMoves_three_nonblank_eq_singleton
      hfaces hinOcc hblockedOcc houtVac
      (incomingTiles_eq_singleton huniq)]

/-- Global attachment classification after a forced three-face placement. -/
theorem EnabledFrontier.canAttach_three_nonblank_iff
    {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st)
    (hτ : S.temperature = 1)
    {n : Geometry.Position d}
    {u u' : TileType d (GluePort Label)}
    (hF : F.moves = {(n, u)})
    (hu : S.CanAttach st n u)
    {inD blockedD outD : Geometry.Direction d}
    (hfaces : ThreeNonblankFaces u inD blockedD outD)
    (hinOcc : ¬ Configuration.Vacant st.1 (nbr n inD))
    (hblockedOcc : ¬ Configuration.Vacant st.1 (nbr n blockedD))
    (houtVac : Configuration.Vacant st.1 (nbr n outD))
    (huniq : UniqueIncomingTile S outD.opposite (u outD) u')
    (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (S.attachState st n u hu) p t ↔
      p = nbr n outD ∧ t = u' :=
  (F.advance hτ hu).canAttach_iff_of_singleton
    (F.advance_moves_three_nonblank_singleton
      hτ hF hu hfaces hinOcc hblockedOcc houtVac huniq)
    p t

#print axioms mem_newMoves_of_three_nonblank
#print axioms newMoves_three_nonblank_eq_singleton
#print axioms EnabledFrontier.advance_moves_three_nonblank_singleton
#print axioms EnabledFrontier.canAttach_three_nonblank_iff

end ATAM
end Tile
