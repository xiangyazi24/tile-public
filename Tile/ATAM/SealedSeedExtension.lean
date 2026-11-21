/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.InertSeedExtensionOmega

/-!
# Sealed seed extensions: static program tiles bonded to the seed

`Tile.ATAM.InertSeedExtension` adds static tiles that have **zero bond with
every inventory tile in both orientations**.  At temperature one that
hypothesis is incompatible with a nonempty extension: `stable_one_iff_bindingConnected`
turns `Stable 1` into positive-binding connectivity of the whole extended seed,
so a nonempty inert extension disjoint from a nonempty seed can never be
stable.  The inert interface is therefore usable only for extensions that are
already bonded to the seed by some inventory glue, which the inertness
hypothesis forbids.

A **sealed** extension replaces the type-level inertness by two weaker
conditions that a concrete scaffold can discharge and that permit sealed
interface bonds with the seed:

* `saturated`: every non-blank face of a placed extra tile faces an occupied
  cell of the extended seed.  Since the seed lies below every seed-rooted
  production, this already forces extra neighbours to contribute nothing at a
  *vacant* cell, which is the only place attachment strengths are tested.
* `fresh_not_enabled`: a tile type that is new to the inventory never reaches
  the temperature threshold at a vacant cell of an overlaid runtime
  configuration.

The conclusions are the ones of the inert interface: `projection`, `lift`, and
under a finite base bound `finiteProduces_of_bounded` and
`projection_of_producible`.  `SealedSeed.ofInertSeed` shows the sealed
interface generalizes the inert one.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A finite set of static tiles added to the seed, saturated inside the
extended seed, whose fresh tile types are never enabled, with the extended seed
legal.  Unlike `InertSeed`, an extra tile may bond the seed, so the extended
seed can be binding-connected. -/
structure SealedSeed (S : System d Label) where
  /-- The extra static tiles. -/
  extra : RawAssembly d (GluePort Label)
  /-- Their tile types. -/
  extraTiles : Finset (TileType d (GluePort Label))
  extra_finite : extra.support.Finite
  extra_usesOnly : UsesOnly extraTiles extra
  /-- The extra tiles occupy cells outside the seed. -/
  disjoint : ∀ p, S.seed p ≠ none → extra p = none
  /-- Every non-blank face of an extra seed tile faces an occupied
  extended-seed cell. -/
  saturated : ∀ p u, extra p = some u → ∀ e : Geometry.Direction d, u e ≠ none →
    overlay extra S.seed (nbr p e) ≠ none
  /-- The extended seed is a legal stable assembly. -/
  seed_isAssembly : IsAssembly (overlay extra S.seed)
  seed_stable : Stable S.temperature S.glue.interactionLaw (overlay extra S.seed)
  /-- A tile type outside the base inventory never reaches the threshold at a
  vacant cell of an overlaid runtime configuration. -/
  fresh_not_enabled : ∀ A : RawAssembly d (GluePort Label), UsesOnly S.tileSet A →
    (∀ q, S.seed q ≠ none → A q ≠ none) → (∀ q, extra q ≠ none → A q = none) →
    ∀ p, overlay extra A p = none → ∀ u ∈ extraTiles, u ∉ S.tileSet →
      attachmentStrength S.glue.interactionLaw (overlay extra A) p u < S.temperature

namespace SealedSeed

variable {S : System d Label} (I : SealedSeed S)

theorem support_overlay_seed :
    (overlay I.extra S.seed).support = I.extra.support ∪ S.seed.support :=
  InertSeed.support_overlay I.extra S.seed

/-- The extended system: the base inventory together with the extra tile types,
seeded by the extended seed. -/
def system : System d Label where
  glue := S.glue
  tileSet := S.tileSet ∪ I.extraTiles
  seed := overlay I.extra S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := by
    rw [I.support_overlay_seed]
    exact I.extra_finite.union S.seed_finite
  seed_isAssembly := I.seed_isAssembly
  seed_usesOnly := by
    intro p t hp
    cases hx : I.extra p with
    | none =>
      rw [overlay_of_none hx] at hp
      exact Finset.mem_union_left _ (S.seed_usesOnly p t hp)
    | some u =>
      rw [overlay_of_some hx] at hp
      obtain rfl := Option.some.inj hp
      exact Finset.mem_union_right _ (I.extra_usesOnly p u hx)
  seed_stable := I.seed_stable

theorem system_tileSet : I.system.tileSet = S.tileSet ∪ I.extraTiles := rfl
theorem system_seed : I.system.seed = overlay I.extra S.seed := rfl
theorem system_glue : I.system.glue = S.glue := rfl
theorem system_temperature : I.system.temperature = S.temperature := rfl

/-- A base configuration avoiding the extra cells. -/
def Apart (A : RawAssembly d (GluePort Label)) : Prop := ∀ p, I.extra p ≠ none → A p = none

theorem apart_seed : I.Apart S.seed := by
  intro p hp
  by_contra h
  exact hp (I.disjoint p h)

theorem apart_place {A : RawAssembly d (GluePort Label)} (hA : I.Apart A) {p : Geometry.Position d}
    (hp : I.extra p = none) (t : TileType d (GluePort Label)) : I.Apart (A.place p t) := by
  intro q hq
  have hqp : q ≠ p := by
    intro h
    subst h
    exact hq hp
  rw [Configuration.place_of_ne _ _ hqp]
  exact hA q hq

/-- The extended seed lies below every overlay of a seed-rooted base state. -/
theorem seed_le_overlay {A : S.State} (hA : S.FiniteProduces S.seedState A) :
    ∀ q, overlay I.extra S.seed q ≠ none → overlay I.extra A.1 q ≠ none := by
  intro q hq
  have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
  cases hx : I.extra q with
  | none =>
    rw [overlay_of_none hx] at hq ⊢
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hq
    rw [hsub q u hu]
    exact Option.some_ne_none _
  | some u =>
    rw [overlay_of_some hx]
    exact Option.some_ne_none _

/-- At a vacant cell the extra tiles contribute nothing: a non-blank extra face
pointing at that cell would make it occupied in the extended seed, hence in the
overlaid state. -/
theorem contribution_overlay {A : RawAssembly d (GluePort Label)} (hA : I.Apart A)
    (hsub : ∀ q, overlay I.extra S.seed q ≠ none → overlay I.extra A q ≠ none)
    {p : Geometry.Position d} (hvac : overlay I.extra A p = none)
    (t : TileType d (GluePort Label)) (e : Geometry.Direction d) :
    contribution S.glue.interactionLaw (overlay I.extra A) p t e =
      contribution S.glue.interactionLaw A p t e := by
  unfold contribution
  cases hx : I.extra (Geometry.Position.translate e.step p) with
  | none => rw [overlay_of_none hx]
  | some u =>
    rw [overlay_of_some hx, hA _ (by rw [hx]; exact Option.some_ne_none _)]
    by_contra hpos
    have hpos' : 0 < bondStrength S.glue.interactionLaw t u e := Nat.pos_of_ne_zero hpos
    change 0 < S.glue.bond (t e) (u e.opposite) at hpos'
    obtain ⟨g, -, hu, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hpos'
    have hsat := I.saturated _ u hx e.opposite (by rw [hu]; exact Option.some_ne_none _)
    have hback : nbr (Geometry.Position.translate e.step p) e.opposite = p :=
      nbr_nbr_opposite p e
    rw [hback] at hsat
    exact hsub p hsat hvac

theorem attachmentStrength_overlay {A : RawAssembly d (GluePort Label)} (hA : I.Apart A)
    (hsub : ∀ q, overlay I.extra S.seed q ≠ none → overlay I.extra A q ≠ none)
    {p : Geometry.Position d} (hvac : overlay I.extra A p = none)
    (t : TileType d (GluePort Label)) :
    attachmentStrength S.glue.interactionLaw (overlay I.extra A) p t =
      attachmentStrength S.glue.interactionLaw A p t := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl fun e _ => I.contribution_overlay hA hsub hvac t e

/-- **Projection.**  Every seed-rooted finite production of the extended system
is the overlay of the extra tiles on a seed-rooted finite production of the
base system, which avoids the extra cells. -/
theorem projection {B : I.system.State}
    (hB : I.system.FiniteProduces I.system.seedState B) :
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧ I.Apart A.1 ∧
      B.1 = overlay I.extra A.1 := by
  change Relation.ReflTransGen _ _ _ at hB
  induction hB with
  | refl => exact ⟨S.seedState, Relation.ReflTransGen.refl, I.apart_seed, rfl⟩
  | @tail m f _ hstep ih =>
    obtain ⟨A, hA, hap, hmA⟩ := ih
    obtain ⟨p, t, hc, rfl⟩ := (I.system.oneStep_iff_exists_canAttach m f).mp hstep
    have hvac : m.1 p = none := hc.2.1
    have hvac' : overlay I.extra A.1 p = none := by rw [← hmA]; exact hvac
    have hpx : I.extra p = none := by
      by_contra h
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
      rw [overlay_of_some hu] at hvac'
      cases hvac'
    have hvacA : A.1 p = none := by
      rw [overlay_of_none hpx] at hvac'
      exact hvac'
    have hstr : S.temperature ≤ attachmentStrength S.glue.interactionLaw m.1 p t := hc.2.2
    by_cases ht : t ∈ S.tileSet
    · rw [hmA, I.attachmentStrength_overlay hap (I.seed_le_overlay hA) hvac' t] at hstr
      have hcS : S.CanAttach A p t := ⟨ht, hvacA, hstr⟩
      refine ⟨S.attachState A p t hcS, Relation.ReflTransGen.tail hA
        (S.canAttach_oneStep A p t hcS), ?_, ?_⟩
      · rw [attachState_val]
        exact I.apart_place hap hpx t
      rw [attachState_val, attachState_val, hmA, overlay_place hpx]
    · exfalso
      have hu : t ∈ I.extraTiles := by
        rcases Finset.mem_union.mp hc.1 with h | h
        · exact absurd h ht
        · exact h
      have hfresh := I.fresh_not_enabled A.1 A.2.1
        (fun q hq => by
          have hsub := Produces.isSubconfiguration S (FiniteProduces.toProduces S hA)
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hq
          rw [hsub q w hw]
          exact Option.some_ne_none _)
        hap p hvac' t hu ht
      rw [hmA] at hstr
      omega

/-- **Lift.**  A seed-rooted finite production of the base system that avoids
the extra cells lifts to the extended system as its overlay. -/
theorem lift {A : S.State} (hA : S.FiniteProduces S.seedState A) (hap : I.Apart A.1) :
    ∃ B : I.system.State, I.system.FiniteProduces I.system.seedState B ∧
      B.1 = overlay I.extra A.1 := by
  change Relation.ReflTransGen _ _ _ at hA
  revert hap
  induction hA with
  | refl =>
    intro _
    exact ⟨I.system.seedState, Relation.ReflTransGen.refl, rfl⟩
  | @tail m f hmfin hstep ih =>
    intro hap
    have hmf : Configuration.IsSubconfiguration m.1 f.1 := hstep.isSubconfiguration S
    have hapm : I.Apart m.1 := by
      intro q hq
      by_contra h
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
      have := hap q hq
      rw [hmf q u hu] at this
      cases this
    obtain ⟨B, hB, hBm⟩ := ih hapm
    obtain ⟨p, t, hc, rfl⟩ := (S.oneStep_iff_exists_canAttach m f).mp hstep
    have hpx : I.extra p = none := by
      by_contra h
      have := hap p h
      rw [attachState_val, Configuration.place_same] at this
      cases this
    have hvac' : overlay I.extra m.1 p = none := by
      rw [overlay_of_none hpx]
      exact hc.2.1
    have hcT : I.system.CanAttach B p t := by
      refine ⟨Finset.mem_union_left _ hc.1, ?_, ?_⟩
      · change B.1 p = none
        rw [hBm]
        exact hvac'
      · change S.temperature ≤ attachmentStrength S.glue.interactionLaw B.1 p t
        rw [hBm, I.attachmentStrength_overlay hapm (I.seed_le_overlay hmfin) hvac' t]
        exact hc.2.2
    refine ⟨I.system.attachState B p t hcT, Relation.ReflTransGen.tail hB
      (I.system.canAttach_oneStep B p t hcT), ?_⟩
    rw [attachState_val, attachState_val, hBm, overlay_place hpx]

/-! ## All producible states under a finite base bound -/

/-- Every seed-rooted finite production of the extended system stays inside the
base bound plus the extra cells. -/
theorem support_of_finite {F : Set (Geometry.Position d)}
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.FiniteProduces I.system.seedState B) :
    B.1.support ⊆ I.extra.support ∪ F := by
  obtain ⟨A, hA, -, hBA⟩ := I.projection hB
  rw [hBA, InertSeed.support_overlay]
  exact Set.union_subset_union_right _ (hbound A hA)

/-- **Omega collapse.**  Under a finite base bound every producible state of the
extended system is a seed-rooted finite production. -/
theorem finiteProduces_of_bounded {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : S.State, S.FiniteProduces S.seedState A → A.1.support ⊆ F)
    {B : I.system.State} (hB : I.system.Producible B) :
    I.system.FiniteProduces I.system.seedState B := by
  apply Produces.toFiniteProduces_of_finite_result _ hB
  apply (I.extra_finite.union hF).subset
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
    ∃ A : S.State, S.FiniteProduces S.seedState A ∧ I.Apart A.1 ∧
      B.1 = overlay I.extra A.1 :=
  I.projection (I.finiteProduces_of_bounded hF hbound hB)

end SealedSeed

/-- Every inert extension is sealed: inertness gives the fresh-tile bound
through `InertSeed.attachmentStrength_extra`. -/
def InertSeed.toSealedSeed {S : System d Label} (I : InertSeed S) : SealedSeed S where
  extra := I.extra
  extraTiles := I.extraTiles
  extra_finite := I.extra_finite
  extra_usesOnly := I.extra_usesOnly
  disjoint := I.disjoint
  saturated := I.saturated
  seed_isAssembly := I.seed_isAssembly
  seed_stable := I.seed_stable
  fresh_not_enabled := by
    intro A huses hseed _ p hvac u hu _
    have hsub : ∀ q, overlay I.extra S.seed q ≠ none → overlay I.extra A q ≠ none := by
      intro q hq
      cases hx : I.extra q with
      | none =>
        rw [overlay_of_none hx] at hq ⊢
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hq
        exact hseed q (by rw [hw]; exact Option.some_ne_none _)
      | some w =>
        rw [overlay_of_some hx]
        exact Option.some_ne_none _
    rw [I.attachmentStrength_extra hsub huses p hvac hu]
    exact S.temperature_pos

end System
end ATAM
end Tile

namespace Tile.ATAM.System.SealedSeed
#print axioms system
#print axioms contribution_overlay
#print axioms attachmentStrength_overlay
#print axioms projection
#print axioms lift
#print axioms finiteProduces_of_bounded
#print axioms projection_of_producible
end Tile.ATAM.System.SealedSeed

namespace Tile.ATAM.System
#print axioms InertSeed.toSealedSeed
end Tile.ATAM.System
