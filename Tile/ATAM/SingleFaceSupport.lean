/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.LocalAttachment
public import Tile.ATAM.System

@[expose] public section


/-!
# A tile with one glued face is placed by that face or not at all

At temperature one a placement needs a single positive bond, and
`enabledAt_one_iff` says exactly that.  The other half of the statement is the
one a design gets wrong: a tile whose faces are null everywhere but one can form
a positive bond *only* across that one face, so the cell it points at decides
whether the tile can ever be placed at all.

That makes a one-faced tile a strong commitment.  It is the right shape for a
source -- a tile meant to be read and never to read -- only when something else
has already filled the cell its face points at.  If the protocol that uses it
also requires that cell to be vacant at the moment the tile is wanted, the tile
is inert: its total attachment strength is zero in every assembly, so it can
enter a producible assembly only from the seed.

`not_enabledAt_one_of_lone_face` is that observation, stated once so a design
can be tested against it instead of being argued about.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Tile.Geometry

variable {d : ℕ} {PortState : Type*}

/-! ## 1. A null face contributes nothing -/

/-- A direction whose own face is null forms no bond, whatever the neighbour. -/
theorem contribution_eq_zero_of_null (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (assembly : RawAssembly d PortState) (p : Position d)
    (tile : TileType d PortState) (e : Direction d) (h : tile e = null) :
    contribution law assembly p tile e = 0 := by
  unfold contribution
  cases hcell : assembly (Position.translate e.step p) with
  | none => rfl
  | some neighbor =>
      show bondStrength law tile neighbor e = 0
      rw [bondStrength, h, hnull]

/-- A direction pointing at a vacant cell forms no bond, whatever the face. -/
theorem contribution_eq_zero_of_vacant (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (p : Position d)
    (tile : TileType d PortState) (e : Direction d)
    (h : Configuration.Vacant assembly (Position.translate e.step p)) :
    contribution law assembly p tile e = 0 := by
  unfold contribution
  rw [show assembly (Position.translate e.step p) = none from h]

/-! ## 2. The lone face decides -/

/-- **A one-faced tile is supported only across its one face.** -/
theorem supportingSide_eq_of_lone_face (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (assembly : RawAssembly d PortState) (p : Position d)
    (tile : TileType d PortState) (e0 : Direction d)
    (hother : ∀ e, e ≠ e0 → tile e = null)
    {e : Direction d} (he : SupportingSide law assembly p tile e) :
    e = e0 := by
  by_contra hne
  have h0 : contribution law assembly p tile e = 0 :=
    contribution_eq_zero_of_null law null hnull assembly p tile e (hother e hne)
  unfold SupportingSide at he
  omega

/-- **A one-faced tile whose face points at a vacant cell cannot be placed.**
Its attachment strength is zero, so no temperature reaches it. -/
theorem not_enabledAt_one_of_lone_face (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (assembly : RawAssembly d PortState) (p : Position d)
    (tile : TileType d PortState) (e0 : Direction d)
    (hother : ∀ e, e ≠ e0 → tile e = null)
    (hvac : Configuration.Vacant assembly (Position.translate e0.step p)) :
    ¬ EnabledAt 1 law assembly p tile := by
  intro henabled
  obtain ⟨_, e, he⟩ := (enabledAt_one_iff law assembly p tile).mp henabled
  have hEq : e = e0 :=
    supportingSide_eq_of_lone_face law null hnull assembly p tile e0 hother he
  subst hEq
  have h0 : contribution law assembly p tile e = 0 :=
    contribution_eq_zero_of_vacant law assembly p tile e hvac
  unfold SupportingSide at he
  omega

/-- The same statement as a strength computation, for consumers that do not go
through `enabledAt_one_iff`. -/
theorem attachmentStrength_eq_zero_of_lone_face
    (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (assembly : RawAssembly d PortState) (p : Position d)
    (tile : TileType d PortState) (e0 : Direction d)
    (hother : ∀ e, e ≠ e0 → tile e = null)
    (hvac : Configuration.Vacant assembly (Position.translate e0.step p)) :
    attachmentStrength law assembly p tile = 0 := by
  by_contra hne
  obtain ⟨e, he⟩ := (attachmentStrength_pos_iff law assembly p tile).mp
    (Nat.pos_of_ne_zero hne)
  have hEq : e = e0 :=
    supportingSide_eq_of_lone_face law null hnull assembly p tile e0 hother he
  subst hEq
  have h0 : contribution law assembly p tile e = 0 :=
    contribution_eq_zero_of_vacant law assembly p tile e hvac
  unfold SupportingSide at he
  omega


/-! ## 4. The other direction: one occupied neighbour is enough

At temperature one a placement needs one positive bond and nothing else, so the
cheapest sufficient condition names a single neighbour.  Every rung of a
publication ladder is placed this way -- the tile below it is the only thing
that has to be looked at -- and stating it once spares each rung the detour
through the whole attachment sum. -/

/-- One occupied neighbour forming a positive bond already reaches temperature
one. -/
theorem enabledAt_one_of_neighbour (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (p : Position d)
    (tile neighbour : TileType d PortState) (e : Direction d)
    (hvac : Configuration.Vacant assembly p)
    (hnbr : assembly (Position.translate e.step p) = some neighbour)
    (hbond : 0 < bondStrength law tile neighbour e) :
    EnabledAt 1 law assembly p tile := by
  refine (enabledAt_one_iff law assembly p tile).mpr ⟨hvac, e, ?_⟩
  show 0 < contribution law assembly p tile e
  unfold contribution
  rw [hnbr]
  exact hbond

variable {Label : Type*} [DecidableEq Label]

/-- **A rung is placed by the rung below it.**  Stock, temperature, one
occupied neighbour and a positive bond across the shared face: that is the whole
of a temperature-one attachment. -/
theorem canAttach_of_neighbour {S : System d Label} (before : S.State)
    (p : Position d) (tile neighbour : TileType d (GluePort Label))
    (e : Direction d)
    (hstock : tile ∈ S.tileSet)
    (htemperature : S.temperature = 1)
    (hvac : Configuration.Vacant before.1 p)
    (hnbr : before.1 (Position.translate e.step p) = some neighbour)
    (hbond : 0 < bondStrength S.glue.interactionLaw tile neighbour e) :
    S.CanAttach before p tile := by
  refine ⟨hstock, ?_⟩
  rw [htemperature]
  exact enabledAt_one_of_neighbour S.glue.interactionLaw before.1 p tile
    neighbour e hvac hnbr hbond

/-- The same, with the bond given as matching glue on the shared face. -/
theorem canAttach_of_neighbour_glue {S : System d Label} (before : S.State)
    (p : Position d) (tile neighbour : TileType d (GluePort Label))
    (e : Direction d) (g : Label)
    (hstock : tile ∈ S.tileSet)
    (htemperature : S.temperature = 1)
    (hvac : Configuration.Vacant before.1 p)
    (hnbr : before.1 (Position.translate e.step p) = some neighbour)
    (hface : tile e = some g)
    (hmatch : neighbour e.opposite = some g)
    (hstrength : 0 < S.glue.strength g) :
    S.CanAttach before p tile := by
  refine canAttach_of_neighbour before p tile neighbour e hstock htemperature
    hvac hnbr ?_
  show 0 < S.glue.bond (tile e) (neighbour e.opposite)
  rw [hface, hmatch, GluePhysics.bond_same]
  exact hstrength

end ATAM
end Tile
