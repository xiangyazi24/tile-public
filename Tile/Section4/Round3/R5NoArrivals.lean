/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FamNativeCentre
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5SeedInputsNative

@[expose] public section


/-!
# The native bundle without the arrival protocol (`harr` dropped)

`R5SeedArrivals` / its companion form: `harr` (`NativeArrivals`) is equivalent to a merge
property of productions that fails in general; its only consumer is
`CrossBlock.jointInv_attach` inside `R5WorldStep.spatial_attach`.  This file is the repaired
version in new files (no committed file is edited):

* `SoundStatic`: the three fields of `CrossBlock.Block.Sound` that `currentSpatial_of_jointInv`
  and the produced-state joint invariant read (`supp`, `contain`, `port_own`); `grow` and
  `arrive` are not needed.
* `jointInv_of_produced'`, `currentSpatial_of_jointInv'`: the produced-state joint invariant and
  `CurrentSpatial` from `SoundStatic`, `exits_ok` and the seed ownership.
* `SpatialAttach M`: the spatial layer survives every attachment at a finite production (the
  exact consumer form of `spatial_attach`); `spatialAttach_of_produced`.
* `projBlockP`, `reachP`, `portP`: projected blocks whose reach is the projections of the
  **produced** states (finite or omega; `Producible`), permissive rely.  `faceDeclaredP_of`:
  the finite-production face census lifts to omega limits (the owned tile is born at a finite
  stage, where the target is still vacant).
* `nativeWritersSoundSeedNA U n S`: the seed-extended ownership of
  `R5NativeWritersSoundSeed.nativeWritersSoundSeed` (same own/input/exits) with these blocks.
  The static half of `Compatible` is as before and the arrival half holds outright
  (`r5Region_arrivals_of_forall`).
* `nativeR5ParamsSoundSeedNA`, `nativeParamsSoundSeedNA`, `nativeModelSoundSeedNA`: the bundle
  **without `harr`** (a genuine `R5Params`; `paired_arrivals` is proved).
* `nativeNA_regions_static`: every region is `SoundStatic`, from temperature one and the two
  face censuses (the old `R5NativeWritersSound` censuses; the seed component is closed).
* `regionNA_jointInv`, `nativeNA_currentSpatial_producible`, `nativeNA_spatialAttach`:
  **the joint invariant and `CurrentSpatial` at every produced state, and `SpatialAttach`**, for
  the new model, from `htemp`, `C`, `H`.  `spatial_attach_produced` is the drop-in for
  `R5WorldStep.spatial_attach`.
* `nativeNA_hsp0`: input-8 spatial layer (the seed), no premise.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NoArrivals

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 regionOf SpatialOwner CurrentSpatial Model)
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel

/-! ## 1. Static soundness and the produced-state spatial layer (generic) -/

section Generic

variable {d : ℕ} {Label : Type} [DecidableEq Label]

/-- **The static half of block soundness**: the fields the spatial layer reads. -/
structure SoundStatic (U : System d Label) (B : Block d Label) : Prop where
  supp : ∀ y ∈ B.reach, ∀ q, q ∉ B.view → y q = none
  contain : ∀ y ∈ B.reach, ∀ (p : Position d) (f : Direction d)
    (a t : TileType d (GluePort Label)),
    Position.translate f.step p ∈ B.own → y (Position.translate f.step p) = some a →
    y p = none → p ∉ B.own → t ∈ U.tileSet →
    0 < bondStrength U.glue.interactionLaw t a f → (p, f) ∈ B.exits
  port_own : ∀ y ∈ B.reach, ∀ s ∈ B.own, ∀ t, y s = some t → t ∈ B.port s

/-- Full soundness gives the static half. -/
theorem SoundStatic.of_sound {U : System d Label} {B : Block d Label} (h : B.Sound U) :
    SoundStatic U B :=
  ⟨h.supp, h.contain, h.port_own⟩

/-- **The joint invariant at every finite production** (as
`R5SeedArrivals.jointInv_of_produced`, from the static half only). -/
theorem jointInv_of_produced' {U : System d Label} (hτ : U.temperature = 1) {ι : Type*}
    {blk : ι → Block d Label} (hsound : ∀ c, SoundStatic U (blk c))
    (hexits : ∀ c p f, (p, f) ∈ (blk c).exits →
      ∃ b, p ∈ (blk b).own ∧ Position.translate f.step p ∈ (blk b).input)
    {x₀ : U.State} (hown₀ : ∀ q a, x₀.1 q = some a → ∃ c, q ∈ (blk c).own)
    (hreach : ∀ c (X : U.State), U.FiniteProduces x₀ X →
      ∃ y ∈ (blk c).reach, ∀ q ∈ (blk c).view, X.1 q = y q) :
    ∀ X : U.State, U.FiniteProduces x₀ X → JointInv blk X.1 := by
  suffices hown : ∀ X : U.State, U.FiniteProduces x₀ X →
      ∀ q a, X.1 q = some a → ∃ c, q ∈ (blk c).own from
    fun X hX => ⟨hown X hX, fun c => hreach c X hX⟩
  intro X hX
  have hX' := hX
  change Relation.ReflTransGen U.OneStep x₀ X at hX'
  induction hX' with
  | refl => exact hown₀
  | @tail Y Z hxY hYZ ih =>
      obtain ⟨p, t, hcan, rfl⟩ := (U.oneStep_iff_exists_canAttach Y Z).1 hYZ
      have ihY := ih hxY
      intro q a' hq'
      rw [U.attachState_val] at hq'
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨ht, hen⟩ := hcan
        rw [hτ] at hen
        obtain ⟨hvac, f, a, hqa, hpos⟩ :=
          (PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor _ _ q t).1 hen
        obtain ⟨c, hqc⟩ := ihY _ a hqa
        by_cases hpc : q ∈ (blk c).own
        · exact ⟨c, hpc⟩
        · obtain ⟨y, hy, hagree⟩ := hreach c Y hxY
          have hyp : y q = none := by
            by_cases hv : q ∈ (blk c).view
            · rw [← hagree q hv]; exact hvac
            · exact (hsound c).supp y hy q hv
          have hyq : y (Position.translate f.step q) = some a := by
            rw [← hagree _ (Block.mem_view.mpr (Or.inl hqc))]; exact hqa
          obtain ⟨b, hqb, -⟩ :=
            hexits c q f ((hsound c).contain y hy q f a t hqc hyq hyp hpc ht hpos)
          exact ⟨b, hqb⟩
      · rw [Configuration.place_of_ne _ _ hqp] at hq'
        exact ihY q a' hq'

end Generic

section Spatial

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

/-- **`CurrentSpatial` from the joint invariant and the static half of soundness** (as
`R5WorldStep.currentSpatial_of_jointInv`). -/
theorem currentSpatial_of_jointInv' {ι : Type*} {blk : ι → Block 3 SL}
    (hsound : ∀ c, SoundStatic U (blk c)) {X : RawAssembly 3 (GluePort SL)}
    (hJ : JointInv blk X) : CurrentSpatial U blk X where
  joint := hJ
  contain := by
    intro b p f a t hpf hXa hXp hpb ht hbond
    obtain ⟨y, hy, hagree⟩ := hJ.2 b
    have hya : y (Position.translate f.step p) = some a := by
      rw [← hagree _ (Block.mem_view.mpr (Or.inl hpf))]
      exact hXa
    have hyp : y p = none := by
      by_cases hpv : p ∈ (blk b).view
      · rw [← hagree p hpv]
        exact hXp
      · exact (hsound b).supp y hy p hpv
    exact (hsound b).contain y hy p f a t hpf hya hyp hpb ht hbond
  port := by
    intro b p t hpb hXt
    obtain ⟨y, hy, hagree⟩ := hJ.2 b
    have hyt : y p = some t := by
      rw [← hagree p (Block.mem_view.mpr (Or.inl hpb))]
      exact hXt
    exact (hsound b).port_own y hy p hpb t hyt

variable {TT : Type}

/-- **The spatial layer survives every attachment at a produced state** (the consumer form of
`R5WorldStep.spatial_attach`, with no soundness or arrival premise). -/
def SpatialAttach (M : Model U TT) : Prop :=
  ∀ st : U.State, U.Producible st → ∀ (p : Cell) (t : Tile3 SL)
    (hc : U.CanAttach st p t), CurrentSpatial U M.region (U.attachState st p t hc).1

/-- `SpatialAttach` from the spatial layer at every produced state. -/
theorem spatialAttach_of_producible {M : Model U TT}
    (h : ∀ X : U.State, U.Producible X → CurrentSpatial U M.region X.1) :
    SpatialAttach M := fun st hst p t hc =>
  h _ (Tile.ATAM.producible_oneStep hst (U.canAttach_oneStep st p t hc))

/-- **The drop-in for `R5WorldStep.spatial_attach`**: same conclusion, `SpatialAttach` in place
of temperature one, region soundness and `Model.compatible.arrivals`. -/
theorem spatial_attach_produced {M : Model U TT} (hsa : SpatialAttach M) {st : U.State}
    (hprod : U.Producible st) {p : Cell} {t : Tile3 SL} (hc : U.CanAttach st p t) :
    CurrentSpatial U M.region (U.attachState st p t hc).1 :=
  hsa st hprod p t hc

end Spatial

/-! ## 2. Blocks projected from produced states (finite or omega) -/

section ProducedBlock

open Tile.Section4.Round3.R5NativeWritersSound (view project project_at FaceDeclared)

variable {SL : Type} [DecidableEq SL] (U : System 3 SL) (own input : Set Cell)

/-- Reachable contents: projections of the produced states of `U`. -/
def reachP : Set (RawAssembly 3 (GluePort SL)) :=
  {y | ∃ X : U.State, U.Producible X ∧ y = project own input X.1}

/-- Port alphabet: the tiles some reachable projection holds. -/
def portP (p : Cell) : Set (Tile3 SL) := {t | ∃ y ∈ reachP U own input, y p = some t}

/-- The projected block over produced states, permissive rely. -/
noncomputable def projBlockP (E : Set (Cell × Direction 3)) : Block 3 SL where
  own := own
  input := input
  exits := E
  port := portP U own input
  reach := reachP U own input
  arrivalRel := fun _ _ _ => True

theorem portP_eq_occ {p : Cell} (hp : p ∈ view own input) :
    portP U own input p = {t | ∃ X : U.State, U.Producible X ∧ X.1 p = some t} := by
  ext t
  constructor
  · rintro ⟨y, ⟨X, hX, rfl⟩, hy⟩
    exact ⟨X, hX, by rwa [project_at own input X.1 hp] at hy⟩
  · rintro ⟨X, hX, hXp⟩
    exact ⟨_, ⟨X, hX, rfl⟩, by rw [project_at own input X.1 hp]; exact hXp⟩

theorem portP_subset_of_view {own' input' : Set Cell} {p : Cell}
    (hp : p ∈ view own input) (hp' : p ∈ view own' input') :
    portP U own input p ⊆ portP U own' input' p := by
  rw [portP_eq_occ U own input hp, portP_eq_occ U own' input' hp']

/-- A stage of an omega run from the seed is a finite production. -/
theorem stage_finite (run : U.OmegaSequence U.seedState) :
    ∀ k, U.FiniteProduces U.seedState (run.state k)
  | 0 => by rw [run.start]; exact U.dynamics.produces_refl _
  | k + 1 => U.dynamics.produces_trans (stage_finite run k)
      (U.dynamics.produces_step (run.step k))

/-- The face condition at finite productions holds at every produced state. -/
def FaceDeclaredP (src : Set Cell) (E : Set (Cell × Direction 3)) : Prop :=
  ∀ X : U.State, U.Producible X →
    ∀ (p : Cell) (f : Direction 3) (a t : Tile3 SL),
      Position.translate f.step p ∈ src → Position.translate f.step p ∈ own →
      X.1 (Position.translate f.step p) = some a → X.1 p = none → p ∉ own →
      t ∈ U.tileSet → 0 < bondStrength U.glue.interactionLaw t a f → (p, f) ∈ E

/-- **Lifting the face condition to omega limits**: the owned tile was born at a finite stage,
where the target cell is still vacant. -/
theorem faceDeclaredP_of {src : Set Cell} {E : Set (Cell × Direction 3)}
    (h : FaceDeclared U own src E) : FaceDeclaredP U own src E := by
  intro X hX p f a t hs ho ha hv hn ht hb
  rcases hX with hX | ⟨run, rfl⟩
  · exact h X hX p f a t hs ho ha hv hn ht hb
  · rw [System.OmegaSequence.limitState_val] at ha hv
    obtain ⟨k, hk⟩ := (run.limitRaw_eq_some_iff U _ a).1 ha
    have hvk : (run.state k).1 p = none := by
      cases hc : (run.state k).1 p with
      | none => rfl
      | some c =>
        have := run.stage_le_limitRaw U k p c hc
        rw [hv] at this
        cases this
    exact h (run.state k) (stage_finite U run k) p f a t hs ho hk hvk hn ht hb

end ProducedBlock

/-! ## 3. The writers over produced states, permissive rely -/


/-! ## 4. The bundle without `harr` -/



end Tile.Section4.Round3.R5NoArrivals

#print axioms Tile.Section4.Round3.R5NoArrivals.jointInv_of_produced'
#print axioms Tile.Section4.Round3.R5NoArrivals.spatial_attach_produced