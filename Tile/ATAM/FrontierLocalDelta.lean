/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Frontier

@[expose] public section


/-!
# Local singleton frontier deltas

Generated routes often certify one placement by classifying each outward
direction. One direction is vacant and has one receiving inventory tile;
every other direction is either occupied or has no receiving tile. This file
turns that local certificate into the exact `newMoves` singleton used by
`EnabledFrontier.advance`.

The certificate concerns the move set, which deduplicates multiple supporting
faces. It does not claim that the advertised move has a unique supporting
face.
-/

set_option autoImplicit false

namespace Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

/-- Exact local direction data for a placement that creates one new move. -/
structure LocalNewMovesSingleton
    (S : System d Label)
    (A : RawAssembly d (GluePort Label))
    (n : Geometry.Position d)
    (u : TileType d (GluePort Label))
    (out : Geometry.Direction d)
    (pNext : Geometry.Position d)
    (tNext : TileType d (GluePort Label)) : Prop where
  nextPosition : nbr n out = pNext
  nextVacant : Configuration.Vacant A pNext
  nextIncoming : incomingTiles S u out = {tNext}
  other : ∀ e, e ≠ out →
    (¬ Configuration.Vacant A (nbr n e)) ∨
      (Configuration.Vacant A (nbr n e) ∧ incomingTiles S u e = ∅)

/-- A complete local direction certificate computes the new-move set exactly. -/
theorem LocalNewMovesSingleton.newMoves_eq_singleton
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n pNext : Geometry.Position d}
    {u tNext : TileType d (GluePort Label)}
    {out : Geometry.Direction d}
    (h : LocalNewMovesSingleton S A n u out pNext tNext) :
    newMoves S A n u = {(pNext, tNext)} := by
  ext ⟨p, t⟩
  rw [mem_newMoves, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨htile, hvacant, hsupport⟩
    rcases
        (newSupport_iff_outward S.glue.interactionLaw n u p t).1 hsupport with
      ⟨e, hposition, hbond⟩
    by_cases he : e = out
    · subst e
      have hp : p = pNext := hposition.symm.trans h.nextPosition
      have hincoming : t ∈ incomingTiles S u out :=
        (mem_incomingTiles).2 ⟨htile, hbond⟩
      rw [h.nextIncoming, Finset.mem_singleton] at hincoming
      exact ⟨hp, hincoming⟩
    · rcases h.other e he with hoccupied | ⟨_hsideVacant, hempty⟩
      · apply False.elim
        apply hoccupied
        rw [hposition]
        exact hvacant
      · have hincoming : t ∈ incomingTiles S u e :=
          (mem_incomingTiles).2 ⟨htile, hbond⟩
        rw [hempty] at hincoming
        simp at hincoming
  · rintro ⟨hp, ht⟩
    subst p
    subst t
    have hincoming : tNext ∈ incomingTiles S u out := by
      rw [h.nextIncoming]
      simp
    have hreceiver := (mem_incomingTiles).1 hincoming
    refine ⟨hreceiver.1, h.nextVacant, ?_⟩
    exact
      (newSupport_iff_outward S.glue.interactionLaw n u pNext tNext).2
        ⟨out, h.nextPosition, hreceiver.2⟩

/-- Consuming a singleton frontier with a locally certified placement leaves
the advertised singleton frontier. -/
theorem EnabledFrontier.advance_moves_localSingleton
    {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st)
    (hτ : S.temperature = 1)
    {n pNext : Geometry.Position d}
    {u tNext : TileType d (GluePort Label)}
    (hF : F.moves = {(n, u)})
    (hu : S.CanAttach st n u)
    {out : Geometry.Direction d}
    (hlocal : LocalNewMovesSingleton S st.1 n u out pNext tNext) :
    (F.advance hτ hu).moves = {(pNext, tNext)} := by
  show (F.moves.filter fun m => m.1 ≠ n) ∪ newMoves S st.1 n u = _
  rw [advance_moves_eq F hF,
    LocalNewMovesSingleton.newMoves_eq_singleton hlocal]

#print axioms LocalNewMovesSingleton.newMoves_eq_singleton
#print axioms EnabledFrontier.advance_moves_localSingleton

end Tile.ATAM
