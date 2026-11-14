/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Transitivity
public import Tile.ATAM.Advance
public import Tile.ATAM.Replay

@[expose] public section


/-!
# Inert seed extensions: static program tiles

A program-seed extension adds finitely many static tiles to a system's seed
(steric doors, corridor floors, scaffolds).  The extension is **inert** when
no extra tile type has a positive bond with any inventory tile, and
**saturated** when every non-blank face of every extra seed tile faces an
occupied seed cell.  Under these hypotheses the extended system behaves like
the old one on the old cells:

* an extra-type tile never attaches dynamically (its only possible partners
  are inventory tiles, with which it is inert, or saturated seed tiles, whose
  non-blank faces all face occupied cells);
* an inventory tile attaches at a cell exactly as before, because extra
  neighbours contribute nothing;

so every finite production of the extended system is the overlay of the extra
tiles on a finite production of the old system (`projection`), and every finite
production of the old system that never enters an extra cell lifts (`lift`).
Legality of the extended seed (connectivity and stability) is a hypothesis of
the extension, supplied by the concrete scaffold.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. Overlays -/

/-- Overlay `X` on `Y`: the tile of `X` where `X` is occupied, otherwise the tile of `Y`. -/
def overlay (X Y : RawAssembly d (GluePort Label)) : RawAssembly d (GluePort Label) :=
  fun p => match X p with
    | some t => some t
    | none => Y p

omit [DecidableEq Label] in
theorem overlay_of_some {X Y : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (h : X p = some t) : overlay X Y p = some t := by
  unfold overlay
  rw [h]

omit [DecidableEq Label] in
theorem overlay_of_none {X Y : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    (h : X p = none) : overlay X Y p = Y p := by
  unfold overlay
  rw [h]

omit [DecidableEq Label] in
theorem overlay_place {X Y : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    (h : X p = none) (t : TileType d (GluePort Label)) :
    overlay X (Y.place p t) = (overlay X Y).place p t := by
  funext q
  by_cases hq : q = p
  · subst hq
    rw [overlay_of_none h, Configuration.place_same, Configuration.place_same]
  · rw [Configuration.place_of_ne _ _ hq]
    cases hx : X q with
    | none => rw [overlay_of_none hx, overlay_of_none hx, Configuration.place_of_ne _ _ hq]
    | some u => rw [overlay_of_some hx, overlay_of_some hx]

/-! ## 2. Inert saturated extensions -/

/-- A finite set of static tiles added to the seed, inert against the inventory
and saturated inside the extended seed, with the extended seed legal. -/
structure InertSeed (S : System d Label) where
  /-- The extra static tiles. -/
  extra : RawAssembly d (GluePort Label)
  /-- Their tile types. -/
  extraTiles : Finset (TileType d (GluePort Label))
  extra_finite : extra.support.Finite
  extra_usesOnly : UsesOnly extraTiles extra
  /-- The extra tiles occupy cells outside the seed. -/
  disjoint : ∀ p, S.seed p ≠ none → extra p = none
  /-- No extra tile type bonds an inventory tile, in either orientation. -/
  inert : ∀ u ∈ extraTiles, ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d,
    bondStrength S.glue.interactionLaw t u e = 0 ∧ bondStrength S.glue.interactionLaw u t e = 0
  /-- Every non-blank face of an extra seed tile faces an occupied extended-seed cell. -/
  saturated : ∀ p u, extra p = some u → ∀ e : Geometry.Direction d, u e ≠ none →
    overlay extra S.seed (nbr p e) ≠ none
  /-- The extended seed is a legal stable assembly. -/
  seed_isAssembly : IsAssembly (overlay extra S.seed)
  seed_stable : Stable S.temperature S.glue.interactionLaw (overlay extra S.seed)

namespace InertSeed

variable {S : System d Label} (I : InertSeed S)

theorem support_overlay_seed :
    (overlay I.extra S.seed).support = I.extra.support ∪ S.seed.support := by
  ext p
  simp only [Configuration.mem_support, Set.mem_union]
  cases hx : I.extra p with
  | none => rw [overlay_of_none hx]; simp
  | some u => rw [overlay_of_some hx]; simp

/-- The extended system. -/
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

/-- An overlaid configuration whose base avoids the extra cells. -/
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

/-- Inventory tiles see the same local strength through the overlay. -/
theorem contribution_overlay {A : RawAssembly d (GluePort Label)} (hA : I.Apart A)
    (p : Geometry.Position d) {t : TileType d (GluePort Label)} (ht : t ∈ S.tileSet)
    (e : Geometry.Direction d) :
    contribution S.glue.interactionLaw (overlay I.extra A) p t e =
      contribution S.glue.interactionLaw A p t e := by
  unfold contribution
  cases hx : I.extra (Geometry.Position.translate e.step p) with
  | none => rw [overlay_of_none hx]
  | some u =>
    rw [overlay_of_some hx, hA _ (by rw [hx]; exact Option.some_ne_none _)]
    exact (I.inert u (I.extra_usesOnly _ u hx) t ht e).1

theorem attachmentStrength_overlay {A : RawAssembly d (GluePort Label)} (hA : I.Apart A)
    (p : Geometry.Position d) {t : TileType d (GluePort Label)} (ht : t ∈ S.tileSet) :
    attachmentStrength S.glue.interactionLaw (overlay I.extra A) p t =
      attachmentStrength S.glue.interactionLaw A p t := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl fun e _ => I.contribution_overlay hA p ht e

/-- An extra-type tile has no support at a vacant cell of an overlaid state. -/
theorem attachmentStrength_extra {A : RawAssembly d (GluePort Label)}
    (hsub : ∀ q, overlay I.extra S.seed q ≠ none → overlay I.extra A q ≠ none)
    (huses : UsesOnly S.tileSet A) (p : Geometry.Position d)
    (hvac : overlay I.extra A p = none) {u : TileType d (GluePort Label)}
    (hu : u ∈ I.extraTiles) :
    attachmentStrength S.glue.interactionLaw (overlay I.extra A) p u = 0 := by
  unfold attachmentStrength
  apply Finset.sum_eq_zero
  intro e _
  unfold contribution
  cases hx : I.extra (Geometry.Position.translate e.step p) with
  | none =>
    rw [overlay_of_none hx]
    cases hy : A (Geometry.Position.translate e.step p) with
    | none => rfl
    | some w => exact (I.inert u hu w (huses _ w hy) e).2
  | some v =>
    rw [overlay_of_some hx]
    by_contra hpos
    have hpos' : 0 < bondStrength S.glue.interactionLaw u v e := Nat.pos_of_ne_zero hpos
    change 0 < S.glue.bond (u e) (v e.opposite) at hpos'
    obtain ⟨g, -, hv, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hpos'
    have hsat := I.saturated _ v hx e.opposite (by rw [hv]; exact Option.some_ne_none _)
    have hback : nbr (Geometry.Position.translate e.step p) e.opposite = p :=
      nbr_nbr_opposite p e
    rw [hback] at hsat
    exact hsub p hsat hvac

/-! ## 3. Projection and lift -/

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
    have hpx : I.extra p = none := by
      by_contra h
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
      have : m.1 p = some u := by rw [hmA]; exact overlay_of_some hu
      rw [hvac] at this
      cases this
    have hvacA : A.1 p = none := by
      rw [hmA, overlay_of_none hpx] at hvac
      exact hvac
    rcases Finset.mem_union.mp hc.1 with ht | hu
    · have hstr : S.temperature ≤ attachmentStrength S.glue.interactionLaw m.1 p t := hc.2.2
      rw [hmA, I.attachmentStrength_overlay hap p ht] at hstr
      have hcS : S.CanAttach A p t := ⟨ht, hvacA, hstr⟩
      refine ⟨S.attachState A p t hcS, Relation.ReflTransGen.tail hA
        (S.canAttach_oneStep A p t hcS), ?_, ?_⟩
      · rw [attachState_val]
        exact I.apart_place hap hpx t
      rw [attachState_val, attachState_val, hmA, overlay_place hpx]
    · exfalso
      have hstr : S.temperature ≤ attachmentStrength S.glue.interactionLaw m.1 p t := hc.2.2
      rw [hmA, I.attachmentStrength_extra (I.seed_le_overlay hA) A.2.1 p
        (by rw [← hmA]; exact hvac) hu] at hstr
      have := S.temperature_pos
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
  | @tail m f _ hstep ih =>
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
    have hcT : I.system.CanAttach B p t := by
      refine ⟨Finset.mem_union_left _ hc.1, ?_, ?_⟩
      · change B.1 p = none
        rw [hBm, overlay_of_none hpx]
        exact hc.2.1
      · change S.temperature ≤ attachmentStrength S.glue.interactionLaw B.1 p t
        rw [hBm, I.attachmentStrength_overlay hapm p hc.1]
        exact hc.2.2
    refine ⟨I.system.attachState B p t hcT, Relation.ReflTransGen.tail hB
      (I.system.canAttach_oneStep B p t hcT), ?_⟩
    rw [attachState_val, attachState_val, hBm, overlay_place hpx]

end InertSeed

end System
end ATAM
end Tile

namespace Tile.ATAM.System.InertSeed
#print axioms system
#print axioms attachmentStrength_overlay
#print axioms attachmentStrength_extra
#print axioms projection
#print axioms lift
end Tile.ATAM.System.InertSeed
