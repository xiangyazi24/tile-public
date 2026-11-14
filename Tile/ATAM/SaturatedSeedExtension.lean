/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.InertSeedExtension

@[expose] public section


/-!
# Saturated seed extensions: static gadgets bonded to the seed

`InertSeedExtension` adds static tiles that never bond an inventory tile.  At
temperature one that hypothesis excludes every *stable* nonempty extension: the
extra tiles must be binding-connected to the old seed, whose tiles are inventory
tiles.  This module keeps the two consequences of inertness that the dynamics
actually use, but derives them from saturation and a reachability-restricted
"no support" law instead:

* every non-blank face of an extra seed tile faces an occupied cell of the
  extended seed (`saturated`), so an extra tile contributes nothing to any
  inventory tile at a vacant cell;
* at every seed-rooted finite production of the base system, no extra tile type
  gains support from a base tile at a vacant cell outside the extra cells
  (`unsupported`).

Under these hypotheses the extended system behaves like the old one on the old
cells: `projection`, `lift`, and the exact attachment law `canAttach_iff`.
Legality of the extended seed is a hypothesis, supplied by the concrete gadget.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A finite set of static tiles added to the seed.  Their non-blank faces are
consumed inside the extended seed, and no reachable base state supports one of
them at a vacant non-extra cell.  The extended seed is legal. -/
structure SaturatedSeed (S : System d Label) where
  /-- The extra static tiles. -/
  extra : RawAssembly d (GluePort Label)
  /-- Their tile types. -/
  extraTiles : Finset (TileType d (GluePort Label))
  extra_finite : extra.support.Finite
  extra_usesOnly : UsesOnly extraTiles extra
  /-- The extra tiles occupy cells outside the seed. -/
  disjoint : ∀ p, S.seed p ≠ none → extra p = none
  /-- Every non-blank face of an extra seed tile faces an occupied extended-seed cell. -/
  saturated : ∀ p u, extra p = some u → ∀ e : Geometry.Direction d, u e ≠ none →
    overlay extra S.seed (nbr p e) ≠ none
  /-- At a seed-rooted base state, an extra tile type at a vacant non-extra cell
  gets no bond from any base neighbour. -/
  unsupported : ∀ (A : S.State), S.FiniteProduces S.seedState A →
    ∀ p, A.1 p = none → extra p = none →
      ∀ u ∈ extraTiles, ∀ (e : Geometry.Direction d) (w : TileType d (GluePort Label)),
        A.1 (nbr p e) = some w → bondStrength S.glue.interactionLaw u w e = 0
  /-- The extended seed is a legal stable assembly. -/
  seed_isAssembly : IsAssembly (overlay extra S.seed)
  seed_stable : Stable S.temperature S.glue.interactionLaw (overlay extra S.seed)

namespace SaturatedSeed

variable {S : System d Label} (I : SaturatedSeed S)

theorem support_overlay_seed :
    (overlay I.extra S.seed).support = I.extra.support ∪ S.seed.support := by
  ext p
  simp only [Configuration.mem_support, Set.mem_union]
  cases hx : I.extra p with
  | none => rw [overlay_of_none hx]; simp
  | some u => rw [overlay_of_some hx]; simp

/-- The extended system: the old inventory plus the extra tile types, the old
seed overlaid by the extra tiles. -/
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

/-- At a vacant cell of an overlaid state, an extra neighbour contributes
nothing to any tile: its face toward the cell is blank, or else the cell would
be occupied by saturation. -/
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
    by_cases hface : u e.opposite = none
    · show S.glue.bond (t e) (u e.opposite) = 0
      rw [hface]
      exact GluePhysics.bond_none_right _ _
    · exfalso
      have hsat := I.saturated _ u hx e.opposite hface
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

/-- An extra-type tile has no support at a vacant cell of an overlaid
seed-rooted state. -/
theorem attachmentStrength_extra {A : S.State} (hA : S.FiniteProduces S.seedState A)
    (p : Geometry.Position d) (hvac : overlay I.extra A.1 p = none)
    {u : TileType d (GluePort Label)} (hu : u ∈ I.extraTiles) :
    attachmentStrength S.glue.interactionLaw (overlay I.extra A.1) p u = 0 := by
  have hxp : I.extra p = none := by
    cases hxp : I.extra p with
    | none => rfl
    | some v =>
      rw [overlay_of_some hxp] at hvac
      cases hvac
  have hAp : A.1 p = none := by
    rw [overlay_of_none hxp] at hvac
    exact hvac
  unfold attachmentStrength
  apply Finset.sum_eq_zero
  intro e _
  unfold contribution
  cases hx : I.extra (Geometry.Position.translate e.step p) with
  | none =>
    rw [overlay_of_none hx]
    cases hy : A.1 (Geometry.Position.translate e.step p) with
    | none => rfl
    | some w => exact I.unsupported A hA p hAp hxp u hu e w hy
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
    exact I.seed_le_overlay hA p hsat hvac

/-! ## Exact attachment law, projection and lift -/

/-- **Attachment in the extended system at an overlaid seed-rooted state.**
Exactly the base inventory's attachments at the base state, at cells outside
the extra tiles; an extra tile type never attaches. -/
theorem canAttach_iff {A : S.State} (hA : S.FiniteProduces S.seedState A)
    (hap : I.Apart A.1) {B : I.system.State} (hB : B.1 = overlay I.extra A.1)
    (p : Geometry.Position d) (t : TileType d (GluePort Label)) :
    I.system.CanAttach B p t ↔
      t ∈ S.tileSet ∧ I.extra p = none ∧ S.CanAttach A p t := by
  constructor
  · rintro ⟨hmem, hvac, hstr⟩
    change B.1 p = none at hvac
    rw [hB] at hvac
    have hxp : I.extra p = none := by
      cases hxp : I.extra p with
      | none => rfl
      | some v =>
        rw [overlay_of_some hxp] at hvac
        cases hvac
    have hAp : A.1 p = none := by
      rw [overlay_of_none hxp] at hvac
      exact hvac
    change S.temperature ≤ attachmentStrength S.glue.interactionLaw B.1 p t at hstr
    rw [hB] at hstr
    rcases Finset.mem_union.mp hmem with ht | hu
    · rw [I.attachmentStrength_overlay hap (I.seed_le_overlay hA) hvac] at hstr
      exact ⟨ht, hxp, ht, hAp, hstr⟩
    · exfalso
      rw [I.attachmentStrength_extra hA p hvac hu] at hstr
      have := S.temperature_pos
      omega
  · rintro ⟨ht, hxp, hmem, hAp, hstr⟩
    refine ⟨Finset.mem_union_left _ ht, ?_, ?_⟩
    · change B.1 p = none
      rw [hB, overlay_of_none hxp]
      exact hAp
    · change S.temperature ≤ attachmentStrength S.glue.interactionLaw B.1 p t
      have hvac : overlay I.extra A.1 p = none := by
        rw [overlay_of_none hxp]
        exact hAp
      rw [hB, I.attachmentStrength_overlay hap (I.seed_le_overlay hA) hvac]
      exact hstr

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
    obtain ⟨-, hpx, hcS⟩ := (I.canAttach_iff hA hap hmA p t).mp hc
    refine ⟨S.attachState A p t hcS, Relation.ReflTransGen.tail hA
      (S.canAttach_oneStep A p t hcS), ?_, ?_⟩
    · rw [attachState_val]
      exact I.apart_place hap hpx t
    rw [attachState_val, attachState_val, hmA, overlay_place hpx]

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
  | @tail m f hm hstep ih =>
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
    have hcT : I.system.CanAttach B p t :=
      (I.canAttach_iff hm hapm hBm p t).mpr ⟨hc.1, hpx, hc⟩
    refine ⟨I.system.attachState B p t hcT, Relation.ReflTransGen.tail hB
      (I.system.canAttach_oneStep B p t hcT), ?_⟩
    rw [attachState_val, attachState_val, hBm, overlay_place hpx]

/-- A base placement run that stays off the extra cells is a placement run of
the extended system between the overlaid states. -/
theorem placementRun_overlay {A A' : S.State} {placements : List S.Placement}
    (run : S.PlacementRun A placements A') :
    S.FiniteProduces S.seedState A → I.Apart A.1 →
    (∀ placement ∈ placements, I.extra placement.position = none) →
    ∀ B : I.system.State, B.1 = overlay I.extra A.1 →
    ∃ B' : I.system.State, B'.1 = overlay I.extra A'.1 ∧
      I.system.PlacementRun B
        (placements.map fun placement => (⟨placement.position, placement.tile⟩ :
          I.system.Placement)) B' := by
  induction run with
  | nil state =>
    intro _ _ _ B hB
    exact ⟨B, hB, System.PlacementRun.nil B⟩
  | @cons before finish placement rest enabled tail ih =>
    intro hA hap hoff B hB
    have hpx : I.extra placement.position = none :=
      hoff placement (List.mem_cons.mpr (Or.inl rfl))
    have hcT : I.system.CanAttach B placement.position placement.tile :=
      (I.canAttach_iff hA hap hB _ _).mpr ⟨enabled.1, hpx, enabled⟩
    have hA' : S.FiniteProduces S.seedState
        (S.attachState before placement.position placement.tile enabled) :=
      Relation.ReflTransGen.tail hA (S.canAttach_oneStep _ _ _ enabled)
    have hap' : I.Apart (S.attachState before placement.position placement.tile enabled).1 := by
      rw [attachState_val]
      exact I.apart_place hap hpx _
    have hB' : (I.system.attachState B placement.position placement.tile hcT).1 =
        overlay I.extra (S.attachState before placement.position placement.tile enabled).1 := by
      rw [attachState_val, attachState_val, hB, overlay_place hpx]
    obtain ⟨B', hB'', hrun⟩ := ih hA' hap'
      (fun q hq => hoff q (List.mem_cons.mpr (Or.inr hq))) _ hB'
    exact ⟨B', hB'', System.PlacementRun.cons
      (placement := (⟨placement.position, placement.tile⟩ : I.system.Placement)) hcT hrun⟩

end SaturatedSeed

end System
end ATAM
end Tile

#print axioms Tile.ATAM.System.SaturatedSeed.canAttach_iff
#print axioms Tile.ATAM.System.SaturatedSeed.projection
#print axioms Tile.ATAM.System.SaturatedSeed.lift
#print axioms Tile.ATAM.System.SaturatedSeed.placementRun_overlay
