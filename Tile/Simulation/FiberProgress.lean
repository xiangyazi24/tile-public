/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CleanConfinement
import Tile.ATAM.RegionForcedPrefix
import Tile.Simulation.FrontierLiveness

/-!
# Leaving a fibre: liveness plus confinement is progress

`Simulation.OpenFrontierIsLive` looks almost contentless.  Its conclusion is
"the simulator can attach *somewhere*, by *any* tile" -- no locality, no
relation to the target cell whose attachment triggered it.  Read on its own it
says only that a simulator whose decoded image still has room is not stuck.

This file shows that, combined with **confinement** -- while the decoded image
does not change, every legal attachment lands in one fixed finite region -- that
is enough to force the image to change, within a bound.  The region is finite,
every attachment fills one of its vacant cells, and liveness keeps supplying
attachments; so the supply of unchanged-image steps runs out.

Nothing here mentions macroblocks, anchors, probes or the paper.  The statement
is about an arbitrary system, an arbitrary map `img` from states to anything,
and one finite region:

* `holes` -- the vacant cells of the region, in a given state;
* `fuel` -- how many there are;
* `fuel_attachState` -- an attachment inside the region burns exactly one;
* `exists_img_change` -- the induction.

`Blocks.Representation.SupportConfined` (`Tile/Simulation/CleanConfinement.lean`)
is where the finite region comes from in the intended application:
`finite_support_of_supportConfined` already bounds the occupied set of a
confined state by the represented image.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

section Fibre

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The vacant cells of `Omega`, in the state `c`. -/
noncomputable def holes (S : System d Label) (Omega : Finset (Geometry.Position d))
    (c : S.State) : Finset (Geometry.Position d) :=
  @Finset.filter _ (fun p => c.1 p = none) (fun _ => Classical.dec _) Omega

theorem mem_holes {S : System d Label} {Omega : Finset (Geometry.Position d)}
    {c : S.State} {p : Geometry.Position d} :
    p ∈ holes S Omega c ↔ p ∈ Omega ∧ c.1 p = none := by
  simp [holes, Finset.mem_filter]

/-- How many vacant cells of `Omega` the state still has. -/
noncomputable def fuel (S : System d Label) (Omega : Finset (Geometry.Position d))
    (c : S.State) : ℕ :=
  (holes S Omega c).card

/-- **An attachment inside the region burns exactly one unit of fuel.** -/
theorem fuel_attachState (S : System d Label) (Omega : Finset (Geometry.Position d))
    {c : S.State} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (h : S.CanAttach c p t)
    (hp : p ∈ Omega) :
    fuel S Omega (S.attachState c p t h) + 1 = fuel S Omega c := by
  have hvac : c.1 p = none := h.2.1
  have hmem : p ∈ holes S Omega c := mem_holes.mpr ⟨hp, hvac⟩
  have herase : holes S Omega (S.attachState c p t h)
      = (holes S Omega c).erase p := by
    ext q
    rw [Finset.mem_erase, mem_holes, mem_holes]
    constructor
    · rintro ⟨hq, hqv⟩
      rw [S.attachState_val] at hqv
      by_cases hqp : q = p
      · subst hqp; rw [Configuration.place_same] at hqv
        exact absurd hqv (Option.some_ne_none _)
      · rw [Configuration.place_of_ne _ _ hqp] at hqv
        exact ⟨hqp, hq, hqv⟩
    · rintro ⟨hqp, hq, hqv⟩
      refine ⟨hq, ?_⟩
      rw [S.attachState_val, Configuration.place_of_ne _ _ hqp]
      exact hqv
  have hpos : 0 < (holes S Omega c).card := Finset.card_pos.mpr ⟨p, hmem⟩
  simp only [fuel, herase, Finset.card_erase_of_mem hmem]
  omega

/-- **Liveness plus confinement is progress.**

`img` is any observation of a state; `alpha` is one of its values.  Suppose that
from every producible state whose observation is `alpha`

* some attachment is legal (**liveness**), and
* every legal attachment lands in the finite region `Omega` (**confinement**).

Then the observation must change: there is a finite production out of `source`
whose last state observes something other than `alpha`.

The bound is implicit in the proof: the number of unchanged-image steps is at
most `fuel S Omega source`, the number of vacant cells of the region. -/
theorem exists_img_change {β : Type*} (S : System d Label)
    (Omega : Finset (Geometry.Position d)) (img : S.State → β) (alpha : β)
    (hlive : ∀ c : S.State, S.Producible c → img c = alpha →
      ∃ (p : Geometry.Position d) (u : TileType d (GluePort Label)),
        S.CanAttach c p u)
    (hconf : ∀ c : S.State, S.Producible c → img c = alpha →
      ∀ (p : Geometry.Position d) (u : TileType d (GluePort Label))
        (h : S.CanAttach c p u), img (S.attachState c p u h) = alpha → p ∈ Omega)
    (source : S.State) (hsrc : S.Producible source) (hD : img source = alpha) :
    ∃ finish : S.State, S.FiniteProduces source finish ∧ img finish ≠ alpha := by
  suffices H : ∀ n : ℕ, ∀ c : S.State, S.Producible c → img c = alpha →
      fuel S Omega c ≤ n →
      ∃ finish : S.State, S.FiniteProduces c finish ∧ img finish ≠ alpha by
    exact H (fuel S Omega source) source hsrc hD le_rfl
  intro n
  induction n with
  | zero =>
      intro c hc hDc hfuel
      obtain ⟨p, u, hattach⟩ := hlive c hc hDc
      by_cases hchange : img (S.attachState c p u hattach) = alpha
      · exfalso
        have hp := hconf c hc hDc p u hattach hchange
        have hmem : p ∈ holes S Omega c := mem_holes.mpr ⟨hp, hattach.2.1⟩
        have : 0 < fuel S Omega c := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      · exact ⟨S.attachState c p u hattach,
          Relation.ReflTransGen.single (S.canAttach_oneStep c p u hattach), hchange⟩
  | succ n ih =>
      intro c hc hDc hfuel
      obtain ⟨p, u, hattach⟩ := hlive c hc hDc
      by_cases hchange : img (S.attachState c p u hattach) = alpha
      · have hp := hconf c hc hDc p u hattach hchange
        have hburn := fuel_attachState S Omega hattach hp
        obtain ⟨fin, hfin, hne⟩ :=
          ih (S.attachState c p u hattach)
            (producible_attachState hattach hc) hchange (by omega)
        exact ⟨fin,
          Relation.ReflTransGen.head (S.canAttach_oneStep c p u hattach) hfin, hne⟩
      · exact ⟨S.attachState c p u hattach,
          Relation.ReflTransGen.single (S.canAttach_oneStep c p u hattach), hchange⟩

end Fibre

section Decoded

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- **The liveness residual really does force decoded progress.**

`OpenFrontierIsLive` on its own says only "somewhere, by some tile".  Give it a
finite region that every attachment lands in while the decoded image is
unchanged, and it forces the decoded image to change.

The region is the only input the residual does not supply.  In the intended
application it comes from `Blocks.Representation.SupportConfined`, whose
`finite_support_of_supportConfined` already bounds a confined state's occupied
set by its represented image. -/
theorem exists_represented_change
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    (hlive : OpenFrontierIsLive R slice simulator target)
    (Omega : Finset (Geometry.Position simulatorDim))
    (alpha : target.State) (halpha : target.Producible alpha)
    {y : Geometry.Position targetDim}
    {t : TileType targetDim (GluePort TargetLabel)}
    (hattach : target.CanAttach alpha y t)
    (hconf : ∀ c : simulator.State, simulator.Producible c →
      R.represented slice c.1 = alpha.1 →
      ∀ (p : Geometry.Position simulatorDim)
        (u : TileType simulatorDim (GluePort SimulatorLabel))
        (h : simulator.CanAttach c p u),
        R.represented slice (simulator.attachState c p u h).1 = alpha.1 →
          p ∈ Omega)
    (source : simulator.State) (hsrc : simulator.Producible source)
    (hD : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
      R.represented slice finish.1 ≠ alpha.1 :=
  exists_img_change simulator Omega (fun c => R.represented slice c.1) alpha.1
    (fun c hc hDc => hlive c hc alpha halpha hDc.symm y t hattach)
    hconf source hsrc hD

/-- **The region a confined state lives in.**  The physical cells of the
macroblocks within one face of a represented target cell -- a finite set
determined by the decoded image alone. -/
noncomputable def cleanRegion (scale : ℕ+)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    {alpha : Configuration (Geometry.Position targetDim)
      (TileType targetDim (GluePort TargetLabel))}
    (hfin : alpha.support.Finite) : Finset (Geometry.Position simulatorDim) :=
  Blocks.physicalCells scale (Blocks.nearBlocks slice hfin.toFinset)

omit [DecidableEq SimulatorLabel] [DecidableEq TargetLabel] in
/-- A confined state with decoded image `alpha` occupies only `cleanRegion`. -/
theorem mem_cleanRegion_of_supportConfined
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {cfg : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))}
    {alpha : Configuration (Geometry.Position targetDim)
      (TileType targetDim (GluePort TargetLabel))}
    (hconf : R.SupportConfined slice cfg)
    (hD : R.represented slice cfg = alpha) (hfin : alpha.support.Finite)
    {cell : Geometry.Position simulatorDim} (hcell : cell ∈ cfg.support) :
    cell ∈ cleanRegion scale slice hfin := by
  obtain ⟨q, hq, hface⟩ := hconf.nearRepresented_blockIndex hcell
  rw [hD] at hq
  refine (Blocks.mem_physicalCells_iff scale _ cell).mpr
    ⟨Blocks.blockIndex scale cell, ?_,
      (Blocks.mem_cells_iff scale (Blocks.blockIndex scale cell) cell).mpr rfl⟩
  exact (Blocks.mem_nearBlocks_iff slice _ _).mpr
    ⟨q, hfin.mem_toFinset.mpr hq, hface⟩

/-- **Liveness and clean confinement together are decoded progress.**

This is the residual's real content.  `OpenFrontierIsLive` supplies an
attachment; `SupportConfined` -- the clean-mapping obligation, stated for every
producible state -- keeps every attachment that leaves the image unchanged
inside one finite region determined by the image; so the image must change.

No region has to be supplied by hand: `cleanRegion` is built from the image. -/
theorem exists_represented_change_of_confined
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    (hlive : OpenFrontierIsLive R slice simulator target)
    (hconfined : ∀ c : simulator.State, simulator.Producible c →
      R.SupportConfined slice c.1)
    (alpha : target.State) (halpha : target.Producible alpha)
    (hfin : alpha.1.support.Finite)
    {y : Geometry.Position targetDim}
    {t : TileType targetDim (GluePort TargetLabel)}
    (hattach : target.CanAttach alpha y t)
    (source : simulator.State) (hsrc : simulator.Producible source)
    (hD : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
      R.represented slice finish.1 ≠ alpha.1 := by
  refine exists_represented_change hlive (cleanRegion scale slice hfin) alpha halpha
    hattach ?_ source hsrc hD
  intro c hc hDc p u hat hstay
  refine mem_cleanRegion_of_supportConfined
    (hconfined _ (producible_attachState hat hc)) hstay hfin ?_
  rw [Configuration.mem_support, simulator.attachState_val,
    Configuration.place_same]
  exact Option.some_ne_none _

/-- **Decoded progress is strict growth.**  The image does not merely change:
it gains a target cell and keeps every one it had, because a production only
extends a configuration and `Blocks.Representation.represented_mono` says an
already decoded block keeps its value. -/
theorem exists_represented_extension_of_confined
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    (hlive : OpenFrontierIsLive R slice simulator target)
    (hconfined : ∀ c : simulator.State, simulator.Producible c →
      R.SupportConfined slice c.1)
    (alpha : target.State) (halpha : target.Producible alpha)
    (hfin : alpha.1.support.Finite)
    {y : Geometry.Position targetDim}
    {t : TileType targetDim (GluePort TargetLabel)}
    (hattach : target.CanAttach alpha y t)
    (source : simulator.State) (hsrc : simulator.Producible source)
    (hD : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
      Configuration.IsSubconfiguration alpha.1
          (R.represented slice finish.1) ∧
        R.represented slice finish.1 ≠ alpha.1 := by
  obtain ⟨finish, hfp, hne⟩ :=
    exists_represented_change_of_confined hlive hconfined alpha halpha hfin
      hattach source hsrc hD
  refine ⟨finish, hfp, ?_, hne⟩
  have hsub := R.represented_mono slice
    (System.FiniteProduces.isSubconfiguration _ hfp)
  rwa [hD] at hsub

end Decoded


end Simulation
end Tile

namespace Tile.Simulation
#check @holes
#check @fuel
#check @fuel_attachState
#check @exists_img_change
#check @exists_represented_change
#check @cleanRegion
#check @mem_cleanRegion_of_supportConfined
#check @exists_represented_change_of_confined
#check @exists_represented_extension_of_confined

#print axioms fuel_attachState
#print axioms exists_img_change
#print axioms exists_represented_change
#print axioms exists_represented_change_of_confined
#print axioms exists_represented_extension_of_confined
end Tile.Simulation
