/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Candidates

@[expose] public section


/-!
# What one placement changes

The frame lemma says an attachment question reads only radius one.  This file
draws the consequence for a *step*: placing a tile at `n` changes the attachment
situation at `n` itself and at `n`'s six face-neighbours, and nowhere else.

The statement worth having is exact, not merely a containment:

    CanAttach (place A n u) p t ↔ p ≠ n ∧ (CanAttach A p t ∨ NewSupport A n u p t)

read as: at temperature one an attachment is never *lost* by a placement, only
gained.  The target `n` stops being available because it is now occupied;
everywhere else, whatever could attach still can, plus whatever the newly
exposed faces of `u` now admit.

That monotonicity is a fact about this model and not about this construction,
and it is worth naming where it comes from: bond strengths are natural numbers
and attachment is a threshold on their sum, so adding a neighbour can only
increase the sum.  It fails as soon as the model has repulsive glues, mismatch
rejection, an exact-strength rule, or detachment — and at temperature above one
the *statement* survives but `NewSupport` is no longer the right gain term,
because one new bond may have to combine with old subthreshold bonds.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-! ## 1. Adjacency is symmetric -/

/-- The neighbour of a cell in a direction. -/
def nbr (q : Geometry.Position d) (e : Geometry.Direction d) : Geometry.Position d :=
  Geometry.Position.translate e.step q

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

/-- **`p` has `n` as a neighbour exactly when `n` has `p` as one**, along the
opposite direction.  This is the whole of why a placement's blast radius is the
six cells around it. -/
theorem nbr_opposite_nbr (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e.opposite) e = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

theorem nbr_eq_iff (p n : Geometry.Position d) (e : Geometry.Direction d) :
    nbr p e = n ↔ p = nbr n e.opposite := by
  constructor
  · rintro rfl
    rw [nbr_nbr_opposite]
  · rintro rfl
    exact nbr_opposite_nbr n e

/-! ## 2. What a placement does to one direction's contribution -/

/-- At a face that points *at* the newly placed cell, the contribution becomes
the bond with the tile just placed. -/
theorem contribution_place_of_eq [DecidableEq (Geometry.Position d)]
    (law : Model.InteractionLaw PortState)
    (A : RawAssembly d PortState) (n p : Geometry.Position d)
    (u t : TileType d PortState) {e : Geometry.Direction d} (he : nbr p e = n) :
    contribution law (A.place n u) p t e = law.strength (t e) (u e.opposite) := by
  simp only [contribution, nbr] at he ⊢
  rw [he]
  simp only [Configuration.place_same]
  rfl

/-- At every other face, the placement is invisible. -/
theorem contribution_place_of_ne [DecidableEq (Geometry.Position d)]
    (law : Model.InteractionLaw PortState)
    (A : RawAssembly d PortState) (n p : Geometry.Position d)
    (u t : TileType d PortState) {e : Geometry.Direction d} (he : nbr p e ≠ n) :
    contribution law (A.place n u) p t e = contribution law A p t e := by
  simp only [contribution, nbr] at he ⊢
  rw [Configuration.place_of_ne _ _ he]

/-- And a face pointing at a cell that *was* vacant contributes nothing before
the placement.  This is what makes the gain term disjoint from the old support
rather than overlapping it. -/
theorem contribution_of_vacant (law : Model.InteractionLaw PortState)
    (A : RawAssembly d PortState) (n p : Geometry.Position d)
    (t : TileType d PortState) {e : Geometry.Direction d} (he : nbr p e = n)
    (hn : Configuration.Vacant A n) :
    contribution law A p t e = 0 := by
  simp only [contribution, nbr] at he ⊢
  rw [he]
  have : A n = none := hn
  rw [this]

/-! ## 3. The gain term -/

/-- **A face newly exposed by the placement supports `t` at `p`.**

`p` is a face-neighbour of the placed cell, along some direction whose opposite
face of the placed tile bonds positively with `t`. -/
def NewSupport (law : Model.InteractionLaw PortState) (n : Geometry.Position d)
    (u : TileType d PortState) (p : Geometry.Position d) (t : TileType d PortState) :
    Prop :=
  ∃ e : Geometry.Direction d, nbr p e = n ∧ 0 < law.strength (t e) (u e.opposite)

/-! ## 4. The exact effect of one placement -/

/-- **Support after a placement is old support or new support.**

Neither disjunct is redundant and neither can be dropped: the old support
survives because the placement changes no cell it reads, and the new support is
genuinely new because the placed cell was vacant and so contributed nothing. -/
theorem attachmentStrength_place_pos_iff [DecidableEq (Geometry.Position d)]
    (law : Model.InteractionLaw PortState)
    (A : RawAssembly d PortState) (n p : Geometry.Position d)
    (u t : TileType d PortState) (hn : Configuration.Vacant A n) :
    0 < attachmentStrength law (A.place n u) p t ↔
      0 < attachmentStrength law A p t ∨ NewSupport law n u p t := by
  rw [attachmentStrength_pos_iff_supportDirs, attachmentStrength_pos_iff_supportDirs]
  constructor
  · rintro ⟨e, he⟩
    rw [mem_supportDirs] at he
    by_cases hen : nbr p e = n
    · rw [contribution_place_of_eq law A n p u t hen] at he
      exact Or.inr ⟨e, hen, he⟩
    · rw [contribution_place_of_ne law A n p u t hen] at he
      exact Or.inl ⟨e, mem_supportDirs.mpr he⟩
  · rintro (⟨e, he⟩ | ⟨e, hen, he⟩)
    · rw [mem_supportDirs] at he
      have hen : nbr p e ≠ n := by
        intro hc
        rw [contribution_of_vacant law A n p t hc hn] at he
        exact absurd he (lt_irrefl 0)
      exact ⟨e, mem_supportDirs.mpr
        (by rw [contribution_place_of_ne law A n p u t hen]; exact he)⟩
    · exact ⟨e, mem_supportDirs.mpr
        (by rw [contribution_place_of_eq law A n p u t hen]; exact he)⟩

variable {Label : Type*} [DecidableEq Label]

/-- **The exact effect of one attachment on what else can attach.**

The placed cell drops out, because it is occupied.  Everywhere else nothing is
lost and the gain is exactly `NewSupport`.  This is the equation an incrementally
maintained frontier is updated by, and it is stated so that both directions are
usable: the forward one says an unexpected attachment must be a new support, and
the backward one says the intended one survives. -/
theorem canAttach_place_iff (S : System d Label) (hτ : S.temperature = 1)
    (A : S.State) {n : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hn : Configuration.Vacant A.1 n) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    (t ∈ S.tileSet ∧ Configuration.Vacant (A.1.place n u) p ∧
        1 ≤ attachmentStrength S.glue.interactionLaw (A.1.place n u) p t) ↔
      p ≠ n ∧ (S.CanAttach A p t ∨
        (t ∈ S.tileSet ∧ Configuration.Vacant A.1 p ∧
          NewSupport S.glue.interactionLaw n u p t)) := by
  constructor
  · rintro ⟨hmem, hvac, hstr⟩
    have hpn : p ≠ n := by
      intro hc
      subst hc
      have h1 : (A.1.place p u) p = some u := Configuration.place_same _ _ _
      rw [show (A.1.place p u) p = none from hvac] at h1
      simp at h1
    have hvac' : Configuration.Vacant A.1 p := by
      show A.1 p = none
      rw [← Configuration.place_of_ne A.1 (p := n) u hpn]
      exact hvac
    refine ⟨hpn, ?_⟩
    rcases (attachmentStrength_place_pos_iff S.glue.interactionLaw A.1 n p u t hn).mp
      hstr with hold | hnew
    · exact Or.inl ⟨hmem, hvac', by rw [hτ]; exact hold⟩
    · exact Or.inr ⟨hmem, hvac', hnew⟩
  · rintro ⟨hpn, hcase⟩
    have hplace : (A.1.place n u) p = A.1 p := Configuration.place_of_ne _ _ hpn
    have hvac' : Configuration.Vacant (A.1.place n u) p := by
      show (A.1.place n u) p = none
      rw [hplace]
      rcases hcase with ⟨_, hv, _⟩ | ⟨_, hv, _⟩ <;> exact hv
    rcases hcase with ⟨hmem, _, hstr⟩ | ⟨hmem, _, hnew⟩
    · refine ⟨hmem, hvac', ?_⟩
      rw [hτ] at hstr
      exact (attachmentStrength_place_pos_iff S.glue.interactionLaw A.1 n p u t hn).mpr
        (Or.inl hstr)
    · refine ⟨hmem, hvac', ?_⟩
      exact (attachmentStrength_place_pos_iff S.glue.interactionLaw A.1 n p u t hn).mpr
        (Or.inr hnew)

/-- **The same, stated on the state a step actually produces.**

`canAttach_place_iff` talks about `place`, which is what the arithmetic sees;
this is what a protocol proof holds — the state after an attachment — and it is
the form the frontier update is built from.  Its content is entirely
`attachState_val`: the state a step produces has `place` underneath it. -/
theorem canAttach_attachState_iff (S : System d Label) (hτ : S.temperature = 1)
    (A : S.State) {n : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hu : S.CanAttach A n u) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (S.attachState A n u hu) p t ↔
      p ≠ n ∧ (S.CanAttach A p t ∨
        (t ∈ S.tileSet ∧ Configuration.Vacant A.1 p ∧
          NewSupport S.glue.interactionLaw n u p t)) := by
  rw [← canAttach_place_iff S hτ A hu.2.1 p t]
  simp only [System.CanAttach, EnabledAt, S.attachState_val, hτ]

/-- **Nothing outside the placed cell and its neighbours changes.**  The
contrapositive form, which is the one a separation argument wants: if a cell is
neither the target nor adjacent to it, its attachments are exactly what they
were. -/
theorem canAttach_attachState_of_far (S : System d Label) (hτ : S.temperature = 1)
    (A : S.State) {n : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hu : S.CanAttach A n u) {p : Geometry.Position d} (hpn : p ≠ n)
    (hfar : ∀ e : Geometry.Direction d, nbr p e ≠ n)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (S.attachState A n u hu) p t ↔ S.CanAttach A p t := by
  rw [canAttach_attachState_iff S hτ A hu p t]
  constructor
  · rintro ⟨-, hold | ⟨-, -, e, he, -⟩⟩
    · exact hold
    · exact absurd he (hfar e)
  · exact fun h => ⟨hpn, Or.inl h⟩

end ATAM
end Tile
