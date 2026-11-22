/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Terminal
import Tile.ATAM.PointwiseInvariant

/-! # Confinement to a fixed region

A region `A` is *sealed* in an assembly when every occupied cell inside `A`
shows a blank face toward every neighbour outside `A`.  Together with support
containment that is enough to kill the census outside `A`, hence to keep an
aTAM system inside `A` for its entire production -- finite or omega.

Nothing here is specific to a dimension, an alphabet, a temperature or a
construction: `A` is arbitrary caller data, fixed before any dynamics.  The one
real obligation is `SealDiscipline`, which quantifies over EVERY legal candidate
tile, not over a named intended tile.

These statements were first proved for the §4 seed repair
(`archive/pre-prune-20261102:Tile/Construction/Seed/ContainedGrowth.lean`, task 062) and live here
so that a forwarding receiver, a payload-carrying carrier, or any later region argument
can reuse them instead of reproving the induction. -/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Pointwise induction with access to seed ancestry at each finite stage.
This strengthens `System.pointwise_of_producible` by handing the step rule the
producibility of the state it starts from, which a provenance classifier needs
in order to appeal to cells that were placed earlier.  Omega cells have a
finite birth stage, so the same rule covers the limit. -/
theorem System.pointwise_reachable (S : System d Label)
    (P : Position d → TileType d (GluePort Label) → Prop)
    (hseed : S.PointwiseHolds P S.seedState)
    (hstep : ∀ st p t, S.Producible st → S.PointwiseHolds P st →
      S.CanAttach st p t → P p t)
    (st : S.State) (hp : S.Producible st) : S.PointwiseHolds P st := by
  have hf : ∀ st, S.FiniteProduces S.seedState st → S.PointwiseHolds P st := by
    intro st hh
    induction hh with
    | refl => exact hseed
    | @tail b c hpath hone ih =>
      rcases (S.oneStep_iff_exists_canAttach b c).mp hone with ⟨p, t, ha, rfl⟩
      intro q u hu
      rw [S.attachState_val] at hu
      by_cases hq : q = p
      · subst q
        rw [Configuration.place_same] at hu
        cases hu
        exact hstep b p t (Or.inl hpath) ih ha
      · rw [Configuration.place_of_ne _ _ hq] at hu
        exact ih q u hu
  rcases hp with hfin | ⟨run, rfl⟩
  · exact hf _ hfin
  · intro p t ht
    obtain ⟨k, hk⟩ := (run.limitRaw_eq_some_iff S p t).mp ht
    exact hf _ (S.omega_stage_finiteProduces run k) p t hk

/-- All faces of `tile` at `p` that leave the fixed region `A` are blank. -/
def BoundaryBlank (A : Set (Position d)) (p : Position d)
    (tile : TileType d (GluePort Label)) : Prop :=
  ∀ e, Position.translate e.step p ∉ A → tile e = none

/-- Occupied cells inside `A` expose no glue outside `A`.  With support contained
in `A`, every such outside neighbour is vacant.  `A` is independent of dynamics. -/
def RegionSealed (A : Set (Position d)) (raw : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p tile, raw p = some tile → p ∈ A → BoundaryBlank A p tile

/-- A boundary-safe legal attachment preserves sealing.  The new cell's boundary
condition is essential; legality alone does not supply it. -/
theorem regionSealed_attach (S : System d Label) (A : Set (Position d))
    (st : S.State) (p : Position d) (tile : TileType d (GluePort Label))
    (ha : S.CanAttach st p tile) (hs : RegionSealed A st.1)
    (hb : BoundaryBlank A p tile) :
    RegionSealed A (S.attachState st p tile ha).1 := by
  intro q t ht hq
  rw [S.attachState_val] at ht
  by_cases he : q = p
  · subst q
    rw [Configuration.place_same] at ht
    cases ht
    exact hb
  · rw [Configuration.place_of_ne _ _ he] at ht
    exact hs q t ht hq

/-- Sealing plus support containment gives a universal outside-region census:
zero offered strength at every outside point, for EVERY candidate tile, whether
or not it is stocked. -/
theorem sealed_census (S : System d Label) (A : Set (Position d))
    (st : S.State) (hc : st.1.support ⊆ A) (hs : RegionSealed A st.1)
    (p : Position d) (hp : p ∉ A) (tile : TileType d (GluePort Label)) :
    attachmentStrength S.glue.interactionLaw st.1 p tile = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  unfold contribution
  cases ht : st.1 (Position.translate e.step p) with
  | none => rfl
  | some t =>
    have hn : Position.translate e.step p ∈ A := hc (by simp [Configuration.mem_support, ht])
    have hb := hs _ t ht hn e.opposite (by simpa [Direction.step_opposite] using hp)
    change S.glue.bond _ (t e.opposite) = 0
    rw [hb, GluePhysics.bond_none_right]

/-- The stock obligation quantifies over every legal candidate, never just a
named intended tile.  It is sufficient at every positive temperature. -/
def SealDiscipline (S : System d Label) (A : Set (Position d)) : Prop :=
  ∀ (st : S.State) (p : Position d) (tile : TileType d (GluePort Label)),
    st.1.support ⊆ A → RegionSealed A st.1 → S.CanAttach st p tile →
    p ∈ A → BoundaryBlank A p tile

/-- Arbitrary-region confinement through finite and omega production.  No
finiteness or shape assumption on `A`; in particular this applies at
temperature one. -/
theorem sealed_producible (S : System d Label) (A : Set (Position d))
    (hseed : S.seed.support ⊆ A) (hseal : RegionSealed A S.seed)
    (hd : SealDiscipline S A) (st : S.State) (hp : S.Producible st) :
    st.1.support ⊆ A ∧ RegionSealed A st.1 := by
  have hinv : S.PointwiseHolds (fun p t => p ∈ A ∧ BoundaryBlank A p t) st := by
    refine S.pointwise_of_producible
      (P := fun p t => p ∈ A ∧ BoundaryBlank A p t) ?_ ?_ hp
    · intro p t ht
      change S.seed p = some t at ht
      have hm : p ∈ A := hseed (by simp [Configuration.mem_support, ht])
      exact ⟨hm, hseal p t ht hm⟩
    · intro before p t hi ha
      have hc : before.1.support ⊆ A := by
        intro q hq
        cases ht : before.1 q with
        | none => exact (hq ht).elim
        | some u => exact (hi q u ht).1
      have hs : RegionSealed A before.1 := fun q u hu _ => (hi q u hu).2
      have hm : p ∈ A := by
        by_contra hh
        have hz := sealed_census S A before hc hs p hh t
        have hpos := lt_of_lt_of_le S.temperature_pos ha.2.2
        rw [hz] at hpos
        omega
      exact ⟨hm, hd before p t hc hs ha hm⟩
  constructor
  · intro p hm
    cases ht : st.1 p with
    | none => exact (hm ht).elim
    | some t => exact (hinv p t ht).1
  · exact fun p t ht _ => (hinv p t ht).2

/-- Reachability-aware form of the same rule.  A stock classifier may use
immutable seed ancestry, while still covering every legal attachment in every
producible state.  The boundary obligation is not a containment conclusion. -/
theorem reachable_sealed_producible (S : System d Label) (A : Set (Position d))
    (hseed : S.seed.support ⊆ A) (hseal : RegionSealed A S.seed)
    (hd : ∀ (st : S.State) (p : Position d) (t : TileType d (GluePort Label)),
      S.Producible st → st.1.support ⊆ A → RegionSealed A st.1 →
      S.CanAttach st p t → p ∈ A → BoundaryBlank A p t)
    (st : S.State) (hp : S.Producible st) :
    st.1.support ⊆ A ∧ RegionSealed A st.1 := by
  have hi : S.PointwiseHolds (fun p t => p ∈ A ∧ BoundaryBlank A p t) st := by
    refine System.pointwise_reachable S _ ?_ ?_ st hp
    · intro p t ht
      change S.seed p = some t at ht
      have hm : p ∈ A := hseed (by simp [Configuration.mem_support, ht])
      exact ⟨hm, hseal p t ht hm⟩
    · intro before p t hprod hbefore ha
      have hc : before.1.support ⊆ A := by
        intro q hq
        cases ht : before.1 q with
        | none => exact (hq ht).elim
        | some u => exact (hbefore q u ht).1
      have hs : RegionSealed A before.1 := fun q u hu _ => (hbefore q u hu).2
      have hm : p ∈ A := by
        by_contra hh
        have hz := sealed_census S A before hc hs p hh t
        have hpos := lt_of_lt_of_le S.temperature_pos ha.2.2
        rw [hz] at hpos
        omega
      exact ⟨hm, hd before p t hprod hc hs ha hm⟩
  constructor
  · intro p hm
    cases ht : st.1 p with
    | none => exact (hm ht).elim
    | some t => exact (hi p t ht).1
  · exact fun p t ht _ => (hi p t ht).2

#check @regionSealed_attach
#check @sealed_census
#check @sealed_producible
#check @reachable_sealed_producible
#print axioms System.pointwise_reachable
#print axioms regionSealed_attach
#print axioms sealed_census
#print axioms sealed_producible
#print axioms reachable_sealed_producible

end ATAM
end Tile
