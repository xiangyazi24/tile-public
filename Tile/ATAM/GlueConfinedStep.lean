/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SocketFamilyPatch

/-!
# Confinement without purity

`GlueConfinement` asks that a tile carrying one glue of the class carry nothing
else.  For the selector row's fixture glue that is false: the feed tile mixes
the fixture glue with a seam, and the two identity cells mix it with an identity
output, so the class is not pure and the interface as stated cannot be
instantiated there.

What the induction actually needs is weaker, and it is stated here directly: at
every stage, a tile that attaches must leave no face of the class looking at a
vacant cell.  For a pure tile that is automatic, since a pure tile can only
attach by seeing a face of the class, which the invariant forbids; for the few
mixed tiles it is a separate obligation about them alone.

`ofDichotomy` recovers the old interface, so nothing already proved is lost.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The confinement hypothesis the induction actually uses. -/
structure GlueStepConfinement (S : System d Label) (G : Label → Prop) : Prop where
  /-- The seed presents every face of the class at an occupied cell. -/
  seed_saturated : GlueSaturated G S.seed
  /-- A tile that attaches leaves no face of the class looking at a vacant
  cell. -/
  step_safe : ∀ (A : RawAssembly d (GluePort Label)) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)), t ∈ S.tileSet → GlueSaturated G A →
    A p = none → S.temperature ≤ attachmentStrength S.glue.interactionLaw A p t →
    ∀ (e : Geometry.Direction d) (g : Label), t e = some g → G g →
      A (Geometry.Position.translate e.step p) ≠ none

namespace GlueStepConfinement

variable {S : System d Label} {G : Label → Prop}

/-- **The class stays saturated along every production.** -/
theorem saturated_of_produces (C : GlueStepConfinement S G) {A : S.State}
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
    · rw [hxp] at hx ⊢
      rw [Configuration.place_same] at hx
      have hut : u = t := (Option.some.inj hx).symm
      rw [hut] at hue
      exact hocc _ (C.step_safe m.1 p t hc.1 ih hc.2.1 hc.2.2 e g hue hg)
    · rw [Configuration.place_of_ne _ _ hxp] at hx
      exact hocc _ (ih x u hx e g hue hg)

/-- **A pure tile is never enabled at a vacant cell of a production.** -/
theorem not_enabled_of_produces (C : GlueStepConfinement S G) {A : S.State}
    (hA : S.FiniteProduces S.seedState A) {p : Geometry.Position d}
    (hvac : A.1 p = none) {t : TileType d (GluePort Label)} (ht : PureGlue G t) :
    attachmentStrength S.glue.interactionLaw A.1 p t = 0 :=
  pure_not_enabled (C.saturated_of_produces hA) hvac ht

end GlueStepConfinement

/-- The old interface implies the new one: a pure tile cannot attach at all, and
a tile with no face of the class has nothing to check. -/
theorem GlueConfinement.toStep {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G) : GlueStepConfinement S G where
  seed_saturated := C.seed_saturated
  step_safe := by
    intro A p t ht hsat hvac hstr e g hte hg
    exfalso
    have hpure : PureGlue G t := C.dichotomy t ht e g hte hg
    have hzero := pure_not_enabled (S := S) hsat hvac hpure
    rw [hzero] at hstr
    have := S.temperature_pos
    omega

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms GlueStepConfinement.saturated_of_produces
#print axioms GlueStepConfinement.not_enabled_of_produces
#print axioms GlueConfinement.toStep
end Tile.ATAM.System
