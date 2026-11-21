/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.ProgramRestrict

/-!
# A closed class of glues never grows

Some tiles of a system form a *fixture*: their faces carry only glues from one
class `G`, and no other tile of the inventory carries a glue of that class at
all.  If the seed already presents every `G`-face at an occupied cell, then no
`G`-face is ever exposed at a vacant cell, no fixture tile is ever enabled, and
the fixture never grows.

That is what makes a socket patch legal.  The tile being replaced is a fixture
tile, so `SocketPatch`'s one dynamic obligation, that the original tile is never
enabled at a vacant cell of a production, follows from two censuses: the seed
saturates the class, and a tile carrying one glue of the class carries nothing
else.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A tile whose every non-blank face carries a glue of the class. -/
def PureGlue (G : Label → Prop) (t : TileType d (GluePort Label)) : Prop :=
  ∀ (e : Geometry.Direction d) (g : Label), t e = some g → G g

/-- No tile of the configuration exposes a face of the class at a vacant
cell. -/
def GlueSaturated (G : Label → Prop) (A : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p u, A p = some u → ∀ (e : Geometry.Direction d) (g : Label),
    u e = some g → G g → A (nbr p e) ≠ none

/-- The two censuses that confine a class of glues to the seed. -/
structure GlueConfinement (S : System d Label) (G : Label → Prop) : Prop where
  /-- The seed already presents every face of the class at an occupied cell. -/
  seed_saturated : GlueSaturated G S.seed
  /-- A tile carrying one glue of the class carries nothing else. -/
  dichotomy : ∀ t ∈ S.tileSet, ∀ (e : Geometry.Direction d) (g : Label),
    t e = some g → G g → PureGlue G t

/-- **A fixture tile is not enabled where the class is saturated.** -/
theorem pure_not_enabled {S : System d Label} {G : Label → Prop}
    {A : RawAssembly d (GluePort Label)} (hA : GlueSaturated G A)
    {p : Geometry.Position d} (hvac : A p = none)
    {t : TileType d (GluePort Label)} (ht : PureGlue G t) :
    attachmentStrength S.glue.interactionLaw A p t = 0 := by
  unfold attachmentStrength
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold contribution
  cases hw : A (Geometry.Position.translate e.step p) with
  | none => rfl
  | some w =>
    by_contra hne
    have hpos : 0 < bondStrength S.glue.interactionLaw t w e := Nat.pos_of_ne_zero hne
    change 0 < S.glue.bond (t e) (w e.opposite) at hpos
    obtain ⟨g, hte, hwe, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hpos
    have hg : G g := ht e g hte
    have hback : nbr (Geometry.Position.translate e.step p) e.opposite = p :=
      nbr_nbr_opposite p e
    have hocc := hA _ w hw e.opposite g hwe hg
    rw [hback] at hocc
    exact hocc hvac

namespace GlueConfinement

/-- **The class stays saturated along every production.** -/
theorem saturated_of_produces {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G) {A : S.State}
    (hA : S.FiniteProduces S.seedState A) : GlueSaturated G A.1 := by
  change Relation.ReflTransGen _ _ _ at hA
  induction hA with
  | refl => exact C.seed_saturated
  | @tail m f _ hstep ih =>
    obtain ⟨p, t, hc, rfl⟩ := (S.oneStep_iff_exists_canAttach m f).mp hstep
    intro x u hx e g hue hg
    rw [attachState_val] at hx ⊢
    have hocc : ∀ y, m.1 y ≠ none → (m.1.place p t) y ≠ none := by
      intro y hy
      by_cases hyp : y = p
      · subst hyp; rw [Configuration.place_same]; exact Option.some_ne_none _
      · rw [Configuration.place_of_ne _ _ hyp]; exact hy
    by_cases hxp : x = p
    · subst hxp
      rw [Configuration.place_same] at hx
      obtain rfl := Option.some.inj hx
      exfalso
      have hpure : PureGlue G t := C.dichotomy t hc.1 e g hue hg
      have hzero := pure_not_enabled (S := S) ih hc.2.1 hpure
      have hstr := hc.2.2
      rw [hzero] at hstr
      have := S.temperature_pos
      omega
    · rw [Configuration.place_of_ne _ _ hxp] at hx
      exact hocc _ (ih x u hx e g hue hg)

/-- **A fixture tile is never enabled at a vacant cell of a production.** -/
theorem not_enabled_of_produces {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G) {A : S.State} (hA : S.FiniteProduces S.seedState A)
    {p : Geometry.Position d} (hvac : A.1 p = none)
    {t : TileType d (GluePort Label)} (ht : PureGlue G t) :
    attachmentStrength S.glue.interactionLaw A.1 p t = 0 :=
  pure_not_enabled (C.saturated_of_produces hA) hvac ht

end GlueConfinement
end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms PureGlue
#print axioms GlueSaturated
#print axioms pure_not_enabled
#print axioms GlueConfinement.saturated_of_produces
#print axioms GlueConfinement.not_enabled_of_produces
end Tile.ATAM.System
