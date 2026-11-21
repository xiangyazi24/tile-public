/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SeedPatchExtension

/-!
# Seed patches whose dynamic hypotheses only speak about productions

`Tile.ATAM.SeedPatch` states its two dynamic hypotheses for **every**
configuration built from the inventory that contains the seed.  That is too
strong to be satisfiable by any interesting patch.  A patched tile carries the
old faces of the tile it replaces, so if the old faces carry any glue that some
inventory tile presents in the opposite direction -- and the seed neighbours of
the patched cell do exactly that, or the seed would not be connected there --
one may place that inventory tile at an arbitrary far cell and the patched tile
is enabled beside it.  The configuration so built is not producible, but the
hypothesis quantifies over it all the same.

The repair is to quantify over seed-rooted finite productions of the base
system, which is all the proofs ever use: in `SeedPatch.projection` the
hypothesis is applied to a state carrying `S.FiniteProduces S.seedState`, and
in `SeedPatch.lift` to the state at the current stage of the induction.  The
obligation then reads: *in every production of the base system, at every vacant
cell, the replaced tile is not enabled* -- a statement about the system's
dynamics rather than about arbitrary configurations, and one that the reachable
support characterizations can discharge.

Everything else is unchanged, and `ofPatch` records that this interface is
weaker than the old one.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Replacements for finitely many seed tiles, leaving the dynamics unchanged. -/
structure SeedPatchRun (S : System d Label) where
  /-- The replacement tiles, defined exactly on the patched seed cells. -/
  patch : RawAssembly d (GluePort Label)
  /-- Their tile types. -/
  patchTiles : Finset (TileType d (GluePort Label))
  patch_finite : patch.support.Finite
  patch_usesOnly : UsesOnly patchTiles patch
  /-- Only seed cells are patched. -/
  patch_in_seed : ∀ p, patch p ≠ none → S.seed p ≠ none
  /-- The patched seed is a legal stable assembly. -/
  seed_isAssembly : IsAssembly (overlay patch S.seed)
  seed_stable : Stable S.temperature S.glue.interactionLaw (overlay patch S.seed)
  /-- The patch does not change the strength offered to inventory tiles at a
  vacant cell of a **seed-rooted finite production**. -/
  strength_eq : ∀ A : S.State, S.FiniteProduces S.seedState A →
    ∀ p, overlay patch A.1 p = none →
    ∀ t ∈ S.tileSet, attachmentStrength S.glue.interactionLaw (overlay patch A.1) p t =
      attachmentStrength S.glue.interactionLaw A.1 p t
  /-- A patched tile type outside the old inventory is never enabled at a vacant
  cell of a **seed-rooted finite production**. -/
  fresh_not_enabled : ∀ A : S.State, S.FiniteProduces S.seedState A →
    ∀ p, overlay patch A.1 p = none →
    ∀ u ∈ patchTiles, u ∉ S.tileSet →
      attachmentStrength S.glue.interactionLaw (overlay patch A.1) p u < S.temperature

namespace SeedPatchRun

variable {S : System d Label} (I : SeedPatchRun S)

theorem support_overlay_seed :
    (overlay I.patch S.seed).support = I.patch.support ∪ S.seed.support :=
  InertSeed.support_overlay I.patch S.seed

/-- The patched system: the old inventory together with the patch tile types,
seeded by the patched seed. -/
def system : System d Label where
  glue := S.glue
  tileSet := S.tileSet ∪ I.patchTiles
  seed := overlay I.patch S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := by
    rw [I.support_overlay_seed]
    exact I.patch_finite.union S.seed_finite
  seed_isAssembly := I.seed_isAssembly
  seed_usesOnly := by
    intro p t hp
    cases hx : I.patch p with
    | none =>
      rw [overlay_of_none hx] at hp
      exact Finset.mem_union_left _ (S.seed_usesOnly p t hp)
    | some u =>
      rw [overlay_of_some hx] at hp
      obtain rfl := Option.some.inj hp
      exact Finset.mem_union_right _ (I.patch_usesOnly p u hx)
  seed_stable := I.seed_stable

theorem system_tileSet : I.system.tileSet = S.tileSet ∪ I.patchTiles := rfl
theorem system_seed : I.system.seed = overlay I.patch S.seed := rfl
theorem system_glue : I.system.glue = S.glue := rfl
theorem system_temperature : I.system.temperature = S.temperature := rfl

/-- Seed-rooted base states contain the seed. -/
theorem seed_le {A : S.State} (hA : S.FiniteProduces S.seedState A) :
    ∀ q, S.seed q ≠ none → A.1 q ≠ none := by
  intro q hq
  have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hq
  rw [hsub q u hu]
  exact Option.some_ne_none _

/-- A vacant cell of the patched state is unpatched and vacant below. -/
theorem vacant_split {A : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    (hvac : overlay I.patch A p = none) : I.patch p = none ∧ A p = none := by
  cases hx : I.patch p with
  | some u =>
    exfalso
    rw [overlay_of_some hx] at hvac
    cases hvac
  | none =>
    rw [overlay_of_none hx] at hvac
    exact ⟨rfl, hvac⟩

/-- **Projection.**  Every seed-rooted finite production of the patched system
is the patch overlaid on a seed-rooted finite production of the base system. -/
theorem projection {B : I.system.State}
    (hB : I.system.FiniteProduces I.system.seedState B) :
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧ B.1 = overlay I.patch A.1 := by
  change Relation.ReflTransGen _ _ _ at hB
  induction hB with
  | refl => exact ⟨S.seedState, Relation.ReflTransGen.refl, rfl⟩
  | @tail m f _ hstep ih =>
    obtain ⟨A, hA, hmA⟩ := ih
    obtain ⟨p, t, hc, rfl⟩ := (I.system.oneStep_iff_exists_canAttach m f).mp hstep
    have hvac : overlay I.patch A.1 p = none := by rw [← hmA]; exact hc.2.1
    obtain ⟨hpx, hvacA⟩ := I.vacant_split hvac
    have hstr : S.temperature ≤ attachmentStrength S.glue.interactionLaw m.1 p t := hc.2.2
    by_cases ht : t ∈ S.tileSet
    · rw [hmA, I.strength_eq A hA p hvac t ht] at hstr
      have hcS : S.CanAttach A p t := ⟨ht, hvacA, hstr⟩
      refine ⟨S.attachState A p t hcS, Relation.ReflTransGen.tail hA
        (S.canAttach_oneStep A p t hcS), ?_⟩
      rw [attachState_val, attachState_val, hmA, overlay_place hpx]
    · exfalso
      have hu : t ∈ I.patchTiles := by
        rcases Finset.mem_union.mp hc.1 with h | h
        · exact absurd h ht
        · exact h
      have hfresh := I.fresh_not_enabled A hA p hvac t hu ht
      rw [hmA] at hstr
      omega

/-- **Lift.**  Every seed-rooted finite production of the base system lifts to
the patched system as the patch overlaid on it. -/
theorem lift {A : S.State} (hA : S.FiniteProduces S.seedState A) :
    ∃ B : I.system.State, I.system.FiniteProduces I.system.seedState B ∧
      B.1 = overlay I.patch A.1 := by
  change Relation.ReflTransGen _ _ _ at hA
  induction hA with
  | refl => exact ⟨I.system.seedState, Relation.ReflTransGen.refl, rfl⟩
  | @tail m f hmfin hstep ih =>
    obtain ⟨B, hB, hBm⟩ := ih
    obtain ⟨p, t, hc, rfl⟩ := (S.oneStep_iff_exists_canAttach m f).mp hstep
    have hpx : I.patch p = none := by
      by_contra h
      have hne : m.1 p ≠ none := seed_le hmfin p (I.patch_in_seed p h)
      exact hne hc.2.1
    have hvac : overlay I.patch m.1 p = none := by
      rw [overlay_of_none hpx]
      exact hc.2.1
    have hcT : I.system.CanAttach B p t := by
      refine ⟨Finset.mem_union_left _ hc.1, ?_, ?_⟩
      · change B.1 p = none
        rw [hBm]
        exact hvac
      · change S.temperature ≤ attachmentStrength S.glue.interactionLaw B.1 p t
        rw [hBm, I.strength_eq m hmfin p hvac t hc.1]
        exact hc.2.2
    refine ⟨I.system.attachState B p t hcT, Relation.ReflTransGen.tail hB
      (I.system.canAttach_oneStep B p t hcT), ?_⟩
    rw [attachState_val, attachState_val, hBm, overlay_place hpx]

/-! ## All producible states under a finite base bound -/

/-- Every seed-rooted finite production of the patched system stays inside the
base bound plus the patched cells. -/
theorem support_of_finite {F : Set (Geometry.Position d)}
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.FiniteProduces I.system.seedState B) :
    B.1.support ⊆ I.patch.support ∪ F := by
  obtain ⟨A, hA, hBA⟩ := I.projection hB
  rw [hBA, InertSeed.support_overlay]
  exact Set.union_subset_union_right _ (hbound A hA)

/-- **Omega collapse.**  Under a finite base bound every producible state of the
patched system is a seed-rooted finite production. -/
theorem finiteProduces_of_bounded {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.Producible B) :
    I.system.FiniteProduces I.system.seedState B := by
  apply Produces.toFiniteProduces_of_finite_result _ hB
  apply (I.patch_finite.union hF).subset
  rcases hB with hfin | ⟨run, rfl⟩
  · exact I.support_of_finite hbound hfin
  · intro p hp
    rw [run.limitState_val _, Configuration.mem_support] at hp
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ p t).mp ht
    apply I.support_of_finite hbound (run.finiteProduces_state n)
    rw [Configuration.mem_support, hn]
    exact Option.some_ne_none _

/-- **Projection of every producible state** under a finite base bound. -/
theorem projection_of_producible {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.Producible B) :
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧ B.1 = overlay I.patch A.1 :=
  I.projection (I.finiteProduces_of_bounded hF hbound hB)

end SeedPatchRun

/-- The old interface implies the new one: its hypotheses are stated for every
inventory configuration containing the seed, and a seed-rooted finite
production is one of those. -/
def SeedPatch.toRun {S : System d Label} (I : SeedPatch S) : SeedPatchRun S where
  patch := I.patch
  patchTiles := I.patchTiles
  patch_finite := I.patch_finite
  patch_usesOnly := I.patch_usesOnly
  patch_in_seed := I.patch_in_seed
  seed_isAssembly := I.seed_isAssembly
  seed_stable := I.seed_stable
  strength_eq := fun A hA p hp t ht =>
    I.strength_eq A.1 A.2.1 (SeedPatch.seed_le hA) p hp t ht
  fresh_not_enabled := fun A hA p hp u hu ht =>
    I.fresh_not_enabled A.1 A.2.1 (SeedPatch.seed_le hA) p hp u hu ht

theorem SeedPatch.toRun_system {S : System d Label} (I : SeedPatch S) :
    I.toRun.system = I.system := rfl

end System
end ATAM
end Tile

namespace Tile.ATAM.System.SeedPatchRun
#print axioms system
#print axioms projection
#print axioms lift
#print axioms finiteProduces_of_bounded
#print axioms projection_of_producible
end Tile.ATAM.System.SeedPatchRun
