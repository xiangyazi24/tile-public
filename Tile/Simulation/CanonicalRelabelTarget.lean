/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.FiniteSeedLift
public import Tile.Simulation.RelabelTarget

@[expose] public section


/-!
# Transporting canonical tail bases along a target relabeling

`PointwiseSimulation.relabelTarget` moves an ordinary fixed-platform
simulation package to a relabeled packed target.  The finite-seed lift
(`finiteSeed_of_singleton`) consumes the stronger
`CanonicalPointwiseSimulation`, whose extra field is a hereditary canonical
tail basis at every producible target state.  This file transports that
field as well.

The simulator side never moves: a canonical tail basis is a family of
*simulator* states indexed by target states, and a `SystemRelabeling` is a
bijection on legal target states whose productions transport in both
directions.  The relabeled basis reindexes the same family through the
inverse relabeling; every clause pulls back a relabeled-target production
to the original target and reuses the original clause.  The decoding
equations move through `represented_relabelTarget` on the inventory-legal
boundary supplied by `Representation.RangeIn`.

With semantic coverage up to relabeling (`CoversUpTo`), canonical pointwise
simulations of the canonical decoded targets alone therefore yield canonical
pointwise universality for the covered class
(`CanonicalPointwiseUniversalAt.of_coversUpTo`), so the physical
construction only ever has to certify canonical codes.
-/

namespace Tile
namespace Simulation

open ATAM

universe u u₁ u₂ v w₁ w₂

/-! ## 1. Canonical tail bases -/

section Basis

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabelA : Type w₁} {TargetLabelB : Type w₂}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabelA]
  [DecidableEq TargetLabelB]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabelA))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {targetA : System targetDim TargetLabelA}
  {targetB : System targetDim TargetLabelB}

omit [DecidableEq SimulatorLabel] in
/-- A relabeled-target production from the relabeled root pulls back to the
original root and the inverse image of the endpoint. -/
theorem produces_relabelState_symm
    (rho : SystemRelabeling targetA targetB) {alpha : targetA.State}
    {beta : targetB.State} (h : targetB.Produces (rho.relabelState alpha) beta) :
    targetA.Produces alpha (rho.symm.relabelState beta) := by
  have hback := rho.symm.produces_relabelState h
  rwa [rho.symm_relabelState_relabelState] at hback

omit [DecidableEq SimulatorLabel] in
/-- A relabeled decoding equation converts to an original decoding equation
at the inverse image, by injectivity of the checked relabeling on the
inventory-legal represented images. -/
theorem represented_relabelTarget_eq_iff
    (rho : SystemRelabeling targetA targetB) (hrange : R.RangeIn targetA.tileSet)
    (config : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel)))
    (beta : targetB.State) :
    (R.relabelTarget rho.checkedTile).represented slice config = beta.1 ↔
      R.represented slice config = (rho.symm.relabelState beta).1 := by
  rw [represented_relabelTarget rho hrange config]
  constructor
  · intro h
    have himage := congrArg rho.symm.relabelAssembly h
    rw [rho.symm_relabelAssembly_relabelAssembly
      (usesOnly_represented_of_rangeIn hrange config)] at himage
    exact himage
  · intro h
    rw [h]
    exact congrArg Subtype.val (rho.relabelState_symm_relabelState beta)

/-- **Canonical tail bases transport along a target relabeling.**  The
simulator seed, the representative family, and every reachability fact are
reused verbatim; only the target index and the decoding equations move. -/
def CanonicalTailBasis.relabelTarget
    (rho : SystemRelabeling targetA targetB) (hrange : R.RangeIn targetA.tileSet)
    {alpha : targetA.State} {source : simulator.State}
    (basis : CanonicalTailBasis R slice simulator targetA alpha source) :
    CanonicalTailBasis (R.relabelTarget rho.checkedTile) slice simulator targetB
      (rho.relabelState alpha) source where
  source_producible := basis.source_producible
  source_decodes :=
    (represented_relabelTarget_eq_iff rho hrange source.1 _).mpr
      (by rw [rho.symm_relabelState_relabelState]; exact basis.source_decodes)
  reps := fun beta => basis.reps (rho.symm.relabelState beta)
  root_mem := by
    show source ∈ basis.reps (rho.symm.relabelState (rho.relabelState alpha))
    rw [rho.symm_relabelState_relabelState]
    exact basis.root_mem
  typed := by
    intro beta hbeta state hstate
    obtain ⟨hproduces, hdecode⟩ :=
      basis.typed (produces_relabelState_symm rho hbeta) state hstate
    exact ⟨hproduces, (represented_relabelTarget_eq_iff rho hrange state.1 beta).mpr hdecode⟩
  forward := by
    intro beta gamma hbeta hgamma state hstate
    exact basis.forward (produces_relabelState_symm rho hbeta)
      (rho.symm.produces_relabelState hgamma) state hstate
  cofinal := by
    intro beta realization hbeta hreal hdecode
    exact basis.cofinal (produces_relabelState_symm rho hbeta) hreal
      ((represented_relabelTarget_eq_iff rho hrange realization.1 beta).mp hdecode)

end Basis

/-! ## 2. Canonical pointwise packages -/

section Package

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel} {temperature : ℕ}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}

/-- **Canonical pointwise simulations transport along a target relabeling.**
The ordinary package moves by `PointwiseSimulation.relabelTarget`; every
producible relabeled-target state is the image of a producible original
state, whose canonical tail basis transports. -/
def CanonicalPointwiseSimulation.relabelTarget
    {targetA : PackedSystem.{u₁} targetDim} {targetB : PackedSystem.{u₂} targetDim}
    (cp : CanonicalPointwiseSimulation platform temperature slice targetA)
    (rho : SystemRelabeling targetA.system targetB.system)
    (hrange : cp.pointwise.representation.RangeIn targetA.system.tileSet) :
    CanonicalPointwiseSimulation platform temperature slice targetB where
  pointwise := cp.pointwise.relabelTarget rho hrange
  canonicalTail := by
    intro alphaB halphaB
    obtain ⟨⟨source, basis⟩⟩ := cp.canonicalTail (rho.symm.relabelState alphaB)
      (rho.symm.producible_relabelState halphaB)
    have h := basis.relabelTarget rho hrange
    rw [rho.relabelState_symm_relabelState] at h
    exact ⟨⟨source, h⟩⟩

@[simp]
theorem CanonicalPointwiseSimulation.relabelTarget_pointwise
    {targetA : PackedSystem.{u₁} targetDim} {targetB : PackedSystem.{u₂} targetDim}
    (cp : CanonicalPointwiseSimulation platform temperature slice targetA)
    (rho : SystemRelabeling targetA.system targetB.system)
    (hrange : cp.pointwise.representation.RangeIn targetA.system.tileSet) :
    (cp.relabelTarget rho hrange).pointwise = cp.pointwise.relabelTarget rho hrange := rfl

/-- **Canonical coverage.**  If every admissible valid canonical code has a
canonical pointwise simulation of its decoded target whose representation
ranges in that target's inventory, then every target covered up to
relabeling has one, with the same platform, temperature, and slice. -/
theorem CanonicalPointwiseUniversalAt.of_coversUpTo
    {admissible : CanonicalTargetCode targetDim → Prop}
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (hcovers : CoversUpTo admissible targetClass)
    (hcanonical : ∀ (code : CanonicalTargetCode targetDim) (hcode : code.Valid),
      admissible code →
        ∃ cp : CanonicalPointwiseSimulation platform temperature slice (code.packed hcode),
          cp.pointwise.representation.RangeIn (code.system hcode).tileSet) :
    CanonicalPointwiseUniversalAt platform temperature slice targetClass := by
  intro target htarget
  obtain ⟨code, hcode, hadmissible, ⟨rho⟩⟩ := hcovers target htarget
  obtain ⟨cp, hrange⟩ := hcanonical code hcode hadmissible
  exact ⟨cp.relabelTarget rho hrange⟩

end Package

#print axioms produces_relabelState_symm
#print axioms represented_relabelTarget_eq_iff
#print axioms CanonicalTailBasis.relabelTarget
#print axioms CanonicalPointwiseSimulation.relabelTarget
#print axioms CanonicalPointwiseSimulation.relabelTarget_pointwise
#print axioms CanonicalPointwiseUniversalAt.of_coversUpTo

end Simulation
end Tile
