/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.InventoryExtension
import Tile.ATAM.Terminal
import Tile.ATAM.Advance
import Tile.ATAM.PointwiseInvariant

/-!
# Conservative receiver extensions

A **receiver stock** over a system `S` is a finite set of fresh tiles, each
reading its *parent* through one designated face `pred r`, such that

* a receiver can only be enabled when its parent cell is occupied
  (`needs_parent`), and
* an old tile can bond a receiver only through the face pointing at the
  receiver's parent cell (`no_reverse`).

Under these two bond-census facts the extended system `S.extendInventory added`
is **conservative**: in every seed-rooted finite production every receiver has
its parent present (`Closed`), a receiver never supports an old attachment at a
vacant cell, old attachments transport in both directions between a state and
its projection `drop`, and every finite production projects, pointwise, onto an
actual seed-rooted finite production of `S` (`finite_projection`).  The
predecessor closure also holds for every finite-or-omega producible state, and
an omega collapse is provided once receiver positions are bounded.

The concrete selected-signal and copied-bit receivers of the paper
formalization are instances; this file isolates the reusable kernel so that
further receiver stocks only need their bond census.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A finite stock of fresh receivers, each reading its parent through `pred`. -/
structure ReceiverStock (S : System d Label) where
  /-- The added tiles. -/
  added : Finset (TileType d (GluePort Label))
  /-- The face through which a receiver reads its parent. -/
  pred : TileType d (GluePort Label) → Geometry.Direction d
  /-- Receivers are not old tiles. -/
  fresh : ∀ r ∈ added, r ∉ S.tileSet
  /-- A receiver is enabled only when its parent cell is occupied. -/
  needs_parent : ∀ (X : RawAssembly d (GluePort Label)),
    UsesOnly (S.tileSet ∪ added) X → ∀ (p : Geometry.Position d) (r : TileType d (GluePort Label)),
      r ∈ added → EnabledAt S.temperature S.glue.interactionLaw X p r →
        ∃ u, X (nbr p (pred r)) = some u
  /-- An old tile bonds a receiver only through the face at the receiver's parent cell. -/
  no_reverse : ∀ t ∈ S.tileSet, ∀ r ∈ added, ∀ e : Geometry.Direction d,
    0 < bondStrength S.glue.interactionLaw t r e → e = (pred r).opposite

namespace ReceiverStock

variable {S : System d Label} (R : ReceiverStock S)

/-- The extended system. -/
def system : System d Label := S.extendInventory R.added

theorem system_tileSet : R.system.tileSet = S.tileSet ∪ R.added := rfl
theorem system_glue : R.system.glue = S.glue := rfl
theorem system_seed : R.system.seed = S.seed := rfl
theorem system_temperature : R.system.temperature = S.temperature := rfl

theorem liftState_seedState : S.liftState R.added S.seedState = R.system.seedState :=
  Subtype.ext rfl

/-! ## 1. Dropping the receivers -/

open Classical in
/-- Erase exactly the receiver values. -/
noncomputable def drop (X : RawAssembly d (GluePort Label)) : RawAssembly d (GluePort Label) :=
  fun p => (X p).bind fun t => if t ∈ R.added then none else some t

theorem drop_none (X : RawAssembly d (GluePort Label)) (p : Geometry.Position d)
    (h : X p = none) : R.drop X p = none := by
  unfold drop
  rw [h]
  rfl

theorem drop_of_added (X : RawAssembly d (GluePort Label)) (p : Geometry.Position d)
    {r : TileType d (GluePort Label)} (hr : r ∈ R.added) (h : X p = some r) :
    R.drop X p = none := by
  unfold drop
  rw [h]
  exact if_pos hr

theorem drop_of_old (X : RawAssembly d (GluePort Label)) (p : Geometry.Position d)
    {t : TileType d (GluePort Label)} (h : X p = some t) (ht : t ∉ R.added) :
    R.drop X p = some t := by
  unfold drop
  rw [h]
  exact if_neg ht

theorem drop_eq_some (X : RawAssembly d (GluePort Label)) (p : Geometry.Position d)
    {t : TileType d (GluePort Label)} (h : R.drop X p = some t) :
    X p = some t ∧ t ∉ R.added := by
  unfold drop at h
  cases hx : X p with
  | none =>
    rw [hx] at h
    cases h
  | some u =>
    rw [hx] at h
    by_cases hu : u ∈ R.added
    · rw [Option.bind_some, if_pos hu] at h
      cases h
    · rw [Option.bind_some, if_neg hu] at h
      exact ⟨by rw [Option.some.inj h], by rw [← Option.some.inj h]; exact hu⟩

theorem drop_place_old (X : RawAssembly d (GluePort Label)) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) (ht : t ∉ R.added) :
    R.drop (X.place p t) = (R.drop X).place p t := by
  funext q
  by_cases hq : q = p
  · subst hq
    rw [Configuration.place_same]
    exact R.drop_of_old _ _ (Configuration.place_same _ _ _) ht
  · rw [Configuration.place_of_ne _ _ hq]
    unfold drop
    rw [Configuration.place_of_ne _ _ hq]

theorem drop_place_added (X : RawAssembly d (GluePort Label)) (p : Geometry.Position d)
    {r : TileType d (GluePort Label)} (hr : r ∈ R.added) (hv : X p = none) :
    R.drop (X.place p r) = R.drop X := by
  funext q
  by_cases hq : q = p
  · subst hq
    rw [R.drop_of_added _ _ hr (Configuration.place_same _ _ _), R.drop_none _ _ hv]
  · unfold drop
    rw [Configuration.place_of_ne _ _ hq]

theorem not_added_of_old {t : TileType d (GluePort Label)} (ht : t ∈ S.tileSet) :
    t ∉ R.added := fun h => R.fresh t h ht

theorem drop_seed : R.drop S.seed = S.seed := by
  funext p
  cases h : S.seed p with
  | none => exact R.drop_none _ _ h
  | some t => exact R.drop_of_old _ _ h (R.not_added_of_old (S.seed_usesOnly p t h))

/-! ## 2. Predecessor closure -/

/-- Every receiver has its parent cell occupied. -/
def Closed (X : RawAssembly d (GluePort Label)) : Prop :=
  ∀ (p : Geometry.Position d) (r : TileType d (GluePort Label)), r ∈ R.added → X p = some r →
    ∃ u, X (nbr p (R.pred r)) = some u

theorem closed_seed : R.Closed S.seed := by
  intro p r hr h
  exact absurd (S.seed_usesOnly p r h) (R.fresh r hr)

theorem closed_place {X : RawAssembly d (GluePort Label)} (hX : R.Closed X)
    {p : Geometry.Position d} (hv : X p = none) {t : TileType d (GluePort Label)}
    (ht : t ∈ R.added → ∃ u, X (nbr p (R.pred t)) = some u) :
    R.Closed (X.place p t) := by
  intro q r hr hq
  by_cases hqp : q = p
  · subst hqp
    rw [Configuration.place_same] at hq
    obtain rfl := Option.some.inj hq
    obtain ⟨u, hu⟩ := ht hr
    refine ⟨u, ?_⟩
    have hne : nbr q (R.pred t) ≠ q := by
      intro he
      rw [he, hv] at hu
      cases hu
    rw [Configuration.place_of_ne _ _ hne]
    exact hu
  · rw [Configuration.place_of_ne _ _ hqp] at hq
    obtain ⟨u, hu⟩ := hX q r hr hq
    refine ⟨u, ?_⟩
    have hne : nbr q (R.pred r) ≠ p := by
      intro he
      rw [he, hv] at hu
      cases hu
    rw [Configuration.place_of_ne _ _ hne]
    exact hu

theorem closed_step {A B : R.system.State} (hA : R.Closed A.1) (h : R.system.OneStep A B) :
    R.Closed B.1 := by
  obtain ⟨p, t, hc, rfl⟩ := (R.system.oneStep_iff_exists_canAttach A B).mp h
  rw [attachState_val]
  have hv : A.1 p = none := hc.2.1
  refine R.closed_place hA hv fun ht => ?_
  exact R.needs_parent A.1 A.2.1 p t ht hc.2

theorem closed_of_finiteProduces {A : R.system.State}
    (h : R.system.FiniteProduces R.system.seedState A) : R.Closed A.1 := by
  change Relation.ReflTransGen _ _ _ at h
  induction h with
  | refl => exact R.closed_seed
  | tail _ hstep ih => exact R.closed_step ih hstep

/-- Predecessor closure for every finite-or-omega producible state. -/
theorem closed_of_producible {A : R.system.State} (h : R.system.Producible A) :
    R.Closed A.1 := by
  rcases h with hfin | ⟨run, rfl⟩
  · exact R.closed_of_finiteProduces hfin
  · intro p r hr hp
    rw [run.limitState_val _] at hp ⊢
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ p r).mp hp
    obtain ⟨u, hu⟩ := R.closed_of_finiteProduces (omega_stage_finiteProduces _ run n) p r hr hn
    exact ⟨u, run.stage_le_limitRaw _ n _ u hu⟩

/-! ## 3. Receivers never support an old attachment -/

theorem contribution_eq_of_some {X : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {t u : TileType d (GluePort Label)} {e : Geometry.Direction d} (h : X (nbr p e) = some u) :
    contribution S.glue.interactionLaw X p t e = bondStrength S.glue.interactionLaw t u e := by
  unfold contribution
  rw [show Geometry.Position.translate e.step p = nbr p e from rfl, h]

theorem contribution_eq_zero_of_none {X : RawAssembly d (GluePort Label)}
    {p : Geometry.Position d} {t : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (h : X (nbr p e) = none) : contribution S.glue.interactionLaw X p t e = 0 := by
  unfold contribution
  rw [show Geometry.Position.translate e.step p = nbr p e from rfl, h]

theorem no_reverse_support {X : RawAssembly d (GluePort Label)} (hX : R.Closed X)
    (p : Geometry.Position d) (hp : X p = none) {t : TileType d (GluePort Label)}
    (ht : t ∈ S.tileSet) (e : Geometry.Direction d) {r : TileType d (GluePort Label)}
    (hr : r ∈ R.added) (hx : X (nbr p e) = some r) :
    bondStrength S.glue.interactionLaw t r e = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hb
  have he := R.no_reverse t ht r hr e hb
  obtain ⟨u, hu⟩ := hX (nbr p e) r hr hx
  rw [he, nbr_opposite_nbr, hp] at hu
  cases hu

theorem contribution_drop {X : RawAssembly d (GluePort Label)} (hX : R.Closed X)
    (p : Geometry.Position d) (hp : X p = none) {t : TileType d (GluePort Label)}
    (ht : t ∈ S.tileSet) (e : Geometry.Direction d) :
    contribution S.glue.interactionLaw (R.drop X) p t e =
      contribution S.glue.interactionLaw X p t e := by
  cases hx : X (nbr p e) with
  | none =>
    rw [contribution_eq_zero_of_none (S := S) (R.drop_none _ _ hx),
      contribution_eq_zero_of_none (S := S) hx]
  | some u =>
    by_cases hu : u ∈ R.added
    · rw [contribution_eq_zero_of_none (S := S) (R.drop_of_added _ _ hu hx),
        contribution_eq_of_some (S := S) hx]
      exact (R.no_reverse_support hX p hp ht e hu hx).symm
    · rw [contribution_eq_of_some (S := S) (R.drop_of_old _ _ hx hu),
        contribution_eq_of_some (S := S) hx]

theorem strength_drop {X : RawAssembly d (GluePort Label)} (hX : R.Closed X)
    (p : Geometry.Position d) (hp : X p = none) {t : TileType d (GluePort Label)}
    (ht : t ∈ S.tileSet) :
    attachmentStrength S.glue.interactionLaw (R.drop X) p t =
      attachmentStrength S.glue.interactionLaw X p t := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl fun e _ => R.contribution_drop hX p hp ht e

theorem enabled_drop {X : RawAssembly d (GluePort Label)} (hX : R.Closed X)
    (p : Geometry.Position d) (hp : X p = none) {t : TileType d (GluePort Label)}
    (ht : t ∈ S.tileSet) :
    EnabledAt S.temperature S.glue.interactionLaw (R.drop X) p t ↔
      EnabledAt S.temperature S.glue.interactionLaw X p t := by
  unfold EnabledAt
  rw [R.strength_drop hX p hp ht]
  constructor
  · rintro ⟨-, hs⟩
    exact ⟨hp, hs⟩
  · rintro ⟨-, hs⟩
    exact ⟨R.drop_none _ _ hp, hs⟩

/-! ## 4. Attachment transport -/

/-- Forward transport: an old attachment of the extended system is an attachment of
`S` at any state whose raw is the projection. -/
theorem canAttach_drop {A : R.system.State} (hA : R.Closed A.1) {B : S.State}
    (hB : B.1 = R.drop A.1) (p : Geometry.Position d) {t : TileType d (GluePort Label)}
    (ht : t ∈ S.tileSet) (hc : R.system.CanAttach A p t) : S.CanAttach B p t := by
  have h := hc.2
  have hp : A.1 p = none := h.1
  refine ⟨ht, ?_⟩
  rw [hB]
  exact (R.enabled_drop hA p hp ht).mpr h

/-- Reverse transport at a cell vacant in the extended state. -/
theorem canAttach_of_drop {A : R.system.State} (hA : R.Closed A.1) {B : S.State}
    (hB : B.1 = R.drop A.1) (p : Geometry.Position d) (hp : A.1 p = none)
    {t : TileType d (GluePort Label)} (hc : S.CanAttach B p t) : R.system.CanAttach A p t := by
  have ht : t ∈ S.tileSet := hc.1
  have h := hc.2
  rw [hB] at h
  exact ⟨Finset.mem_union_left _ ht, (R.enabled_drop hA p hp ht).mp h⟩

/-! ## 5. Finite projection -/

/-- **Finite projection.** Every seed-rooted finite production of the extended
system projects pointwise onto a seed-rooted finite production of `S`. -/
theorem finite_projection {A : R.system.State}
    (hA : R.system.FiniteProduces R.system.seedState A) :
    ∃ B : S.State, S.FiniteProduces S.seedState B ∧ B.1 = R.drop A.1 := by
  change Relation.ReflTransGen _ _ _ at hA
  induction hA with
  | refl =>
    refine ⟨S.seedState, Relation.ReflTransGen.refl, ?_⟩
    change S.seed = R.drop S.seed
    rw [R.drop_seed]
  | @tail m f hm hstep ih =>
    obtain ⟨B, hB, hBm⟩ := ih
    obtain ⟨p, t, hc, rfl⟩ := (R.system.oneStep_iff_exists_canAttach m f).mp hstep
    have hclosed : R.Closed m.1 := R.closed_of_finiteProduces hm
    have hv : m.1 p = none := hc.2.1
    have hmem : t ∈ S.tileSet ∪ R.added := hc.1
    rcases Finset.mem_union.mp hmem with ht | ht
    · have hc' := R.canAttach_drop hclosed hBm p ht hc
      refine ⟨S.attachState B p t hc', hB.tail (S.canAttach_oneStep B p t hc'), ?_⟩
      rw [attachState_val, attachState_val, hBm, R.drop_place_old _ _ _ (R.not_added_of_old ht)]
    · refine ⟨B, hB, ?_⟩
      rw [attachState_val, R.drop_place_added _ _ ht hv, hBm]

/-- Old projection of the projection: composition with any further projection of `S`
is immediate; recorded for reuse. -/
theorem finite_projection_produces {A : R.system.State}
    (hA : R.system.FiniteProduces R.system.seedState A) :
    ∃ B : S.State, S.Producible B ∧ B.1 = R.drop A.1 := by
  obtain ⟨B, hB, hBA⟩ := R.finite_projection hA
  exact ⟨B, FiniteProduces.toProduces _ hB, hBA⟩

/-! ## 6. Omega collapse under a support bound -/

/-- If every seed-rooted finite production stays inside one finite set, every
finite-or-omega producible state is a finite production. -/
theorem finiteProduces_of_bounded {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : R.system.State, R.system.FiniteProduces R.system.seedState A →
      A.1.support ⊆ F)
    {A : R.system.State} (hA : R.system.Producible A) :
    R.system.FiniteProduces R.system.seedState A := by
  apply Produces.toFiniteProduces_of_finite_result _ hA
  apply hF.subset
  rcases hA with hfin | ⟨run, rfl⟩
  · exact hbound A hfin
  · intro p hp
    rw [run.limitState_val _, Configuration.mem_support] at hp
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ p t).mp ht
    apply hbound _ (omega_stage_finiteProduces _ run n)
    rw [Configuration.mem_support, hn]
    exact Option.some_ne_none _

/-- All-state projection under a support bound. -/
theorem projection_of_bounded {F : Set (Geometry.Position d)} (hF : F.Finite)
    (hbound : ∀ A : R.system.State, R.system.FiniteProduces R.system.seedState A →
      A.1.support ⊆ F)
    {A : R.system.State} (hA : R.system.Producible A) :
    ∃ B : S.State, S.FiniteProduces S.seedState B ∧ B.1 = R.drop A.1 :=
  R.finite_projection (R.finiteProduces_of_bounded hF hbound hA)

end ReceiverStock
end System
end ATAM
end Tile

#print axioms Tile.ATAM.System.ReceiverStock
#print axioms Tile.ATAM.System.ReceiverStock.mk
#print axioms Tile.ATAM.System.ReceiverStock.added
#print axioms Tile.ATAM.System.ReceiverStock.pred
#print axioms Tile.ATAM.System.ReceiverStock.fresh
#print axioms Tile.ATAM.System.ReceiverStock.needs_parent
#print axioms Tile.ATAM.System.ReceiverStock.no_reverse
#print axioms Tile.ATAM.System.ReceiverStock.system
#print axioms Tile.ATAM.System.ReceiverStock.system_tileSet
#print axioms Tile.ATAM.System.ReceiverStock.system_glue
#print axioms Tile.ATAM.System.ReceiverStock.system_seed
#print axioms Tile.ATAM.System.ReceiverStock.system_temperature
#print axioms Tile.ATAM.System.ReceiverStock.liftState_seedState
#print axioms Tile.ATAM.System.ReceiverStock.drop
#print axioms Tile.ATAM.System.ReceiverStock.drop_none
#print axioms Tile.ATAM.System.ReceiverStock.drop_of_added
#print axioms Tile.ATAM.System.ReceiverStock.drop_of_old
#print axioms Tile.ATAM.System.ReceiverStock.drop_eq_some
#print axioms Tile.ATAM.System.ReceiverStock.drop_place_old
#print axioms Tile.ATAM.System.ReceiverStock.drop_place_added
#print axioms Tile.ATAM.System.ReceiverStock.not_added_of_old
#print axioms Tile.ATAM.System.ReceiverStock.drop_seed
#print axioms Tile.ATAM.System.ReceiverStock.Closed
#print axioms Tile.ATAM.System.ReceiverStock.closed_seed
#print axioms Tile.ATAM.System.ReceiverStock.closed_place
#print axioms Tile.ATAM.System.ReceiverStock.closed_step
#print axioms Tile.ATAM.System.ReceiverStock.closed_of_finiteProduces
#print axioms Tile.ATAM.System.ReceiverStock.closed_of_producible
#print axioms Tile.ATAM.System.ReceiverStock.contribution_eq_of_some
#print axioms Tile.ATAM.System.ReceiverStock.contribution_eq_zero_of_none
#print axioms Tile.ATAM.System.ReceiverStock.no_reverse_support
#print axioms Tile.ATAM.System.ReceiverStock.contribution_drop
#print axioms Tile.ATAM.System.ReceiverStock.strength_drop
#print axioms Tile.ATAM.System.ReceiverStock.enabled_drop
#print axioms Tile.ATAM.System.ReceiverStock.canAttach_drop
#print axioms Tile.ATAM.System.ReceiverStock.canAttach_of_drop
#print axioms Tile.ATAM.System.ReceiverStock.finite_projection
#print axioms Tile.ATAM.System.ReceiverStock.finite_projection_produces
#print axioms Tile.ATAM.System.ReceiverStock.finiteProduces_of_bounded
#print axioms Tile.ATAM.System.ReceiverStock.projection_of_bounded
