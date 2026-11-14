/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SystemRelabeling
public import Tile.Blocks.RelabelTarget
public import Tile.Simulation.CanonicalProgram

@[expose] public section


/-!
# Transporting full simulation across a target relabeling

The compiler produces a simulation of the *decoded canonical* target, whose
glue alphabet is `Fin n`; a semantic target of the paper's class carries an
arbitrary ambient alphabet.  This module closes that gap: given a used-glue
`SystemRelabeling` from the decoded target onto the semantic target, every
clause of the source's Definition 2.4 transports — with the simulator, the
scale, the slice, the simulator seed, and the fixed platform left literally
untouched.  Only the representation changes, on its output side, through the
checked tile map `SystemRelabeling.checkedTile`.

The transports are proved clause by clause — `EquivalentProductions`,
`Follows`, `Models`, then full `Simulates` — and packaged as
`PointwiseSimulation.relabelTarget`.  All of them consume one legality input:
the representation must range in the decoded target's inventory
(`Blocks.Representation.RangeIn`), which the compiled table representation
satisfies by construction.  On that boundary the transported represented
configuration is *exactly* the checked relabeling of the old one, so image
equalities and decode fibers correspond one-to-one; the backward `Models`
clause additionally uses injectivity of checked relabeling on
inventory-legal configurations.

`CoversUpTo` is the resulting semantic coverage notion: a class of packed
targets is covered up to relabeling by an admissibility predicate on
canonical codes when every class member is the relabeled decode of some
admissible valid code.  It compares systems through `SystemRelabeling` data —
never through literal packed-system equality — and is universe-safe because
`SystemRelabeling` relates carriers in unrelated universes while ignoring all
unused labels.

Everything here is semantic; the executable compiler interface that consumes
it lives in `Tile.Simulation.ExecutableCompiler`.
-/

namespace Tile
namespace ATAM

universe u₁ u₂

namespace SystemRelabeling

variable {d : ℕ} {LabelA : Type u₁} {LabelB : Type u₂}
  [DecidableEq LabelA] [DecidableEq LabelB]
  {S : System d LabelA} {T : System d LabelB}

/-- Raw production transports: both witnessing legal states relabel, and
their values are the relabeled raw configurations. -/
theorem rawProduces_relabelAssembly (rho : SystemRelabeling S T)
    {before after : RawAssembly d (GluePort LabelA)}
    (h : S.RawProduces before after) :
    T.RawProduces (rho.relabelAssembly before)
      (rho.relabelAssembly after) := by
  rcases h with ⟨beforeState, afterState, hbefore, hafter, hproduces⟩
  refine ⟨rho.relabelState beforeState, rho.relabelState afterState, ?_, ?_,
    rho.produces_relabelState hproduces⟩
  · rw [relabelState_val, hbefore]
  · rw [relabelState_val, hafter]

/-- The producible-assembly set of the relabeled system is the exact checked
image of the original producible-assembly set.  Forward is transport;
backward pulls a legal target state through the inverse relabeling and uses
the state round trip. -/
theorem producibleAssemblies_relabel (rho : SystemRelabeling S T) :
    T.producibleAssemblies =
      rho.relabelAssembly '' S.producibleAssemblies := by
  ext c
  constructor
  · rintro ⟨stateB, hproducible, rfl⟩
    exact ⟨(rho.symm.relabelState stateB).1,
      ⟨rho.symm.relabelState stateB,
        rho.symm.producible_relabelState hproducible, rfl⟩,
      congrArg Subtype.val (rho.relabelState_symm_relabelState stateB)⟩
  · rintro ⟨c', ⟨stateA, hproducible, rfl⟩, rfl⟩
    exact ⟨rho.relabelState stateA,
      rho.producible_relabelState hproducible, rfl⟩

/-- The terminal-assembly set of the relabeled system is the exact checked
image of the original terminal-assembly set: producibility and terminality
both transport and reflect at the legal state boundary. -/
theorem terminalAssemblies_relabel (rho : SystemRelabeling S T) :
    T.terminalAssemblies =
      rho.relabelAssembly '' S.terminalAssemblies := by
  ext c
  constructor
  · rintro ⟨stateB, hproducible, hterminal, rfl⟩
    exact ⟨(rho.symm.relabelState stateB).1,
      ⟨rho.symm.relabelState stateB,
        rho.symm.producible_relabelState hproducible,
        (rho.symm.terminal_relabelState_iff stateB).mpr hterminal, rfl⟩,
      congrArg Subtype.val (rho.relabelState_symm_relabelState stateB)⟩
  · rintro ⟨c', ⟨stateA, hproducible, hterminal, rfl⟩, rfl⟩
    exact ⟨rho.relabelState stateA,
      rho.producible_relabelState hproducible,
      (rho.terminal_relabelState_iff stateA).mpr hterminal, rfl⟩

end SystemRelabeling
end ATAM

namespace Simulation

open ATAM

-- `u₁`/`u₂` are declared again here: the earlier declaration at line 48 is scoped to
-- `namespace ATAM`, which has closed, and the packed-target universes below must not
-- depend on `autoImplicit` binding them silently.
universe u v w₁ w₂ u₁ u₂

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

/-! ## 1. The represented image on the legal boundary -/

omit [DecidableEq SimulatorLabel] in
/-- A representation ranging in an inventory yields inventory-legal
represented configurations — for every simulator configuration, reachable or
not. -/
theorem usesOnly_represented_of_rangeIn
    {inventory : Finset (TileType targetDim (GluePort TargetLabelA))}
    (hrange : R.RangeIn inventory)
    (config : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))) :
    UsesOnly inventory (R.represented slice config) :=
  fun _ tile htile => hrange _ tile htile

omit [DecidableEq SimulatorLabel] in
/-- On the legal boundary the transported representation represents exactly
the checked relabeling of the old represented configuration.  This is the
single equation from which every clause transport below reads off its image
correspondence. -/
theorem represented_relabelTarget
    (rho : SystemRelabeling targetA targetB)
    (hrange : R.RangeIn targetA.tileSet)
    (config : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))) :
    (R.relabelTarget rho.checkedTile).represented slice config =
      rho.relabelAssembly (R.represented slice config) :=
  Blocks.Representation.relabelTarget_represented_map R hrange
    (fun _ htile => rho.checkedTile_of_mem htile) slice config

/-! ## 2. Clause-by-clause transport of Definition 2.4

Each clause is transported separately, holding the simulator, scale, slice,
seed, and platform fixed.  The target side moves along the relabeling and
its inverse; simulator states and representative sets are reused verbatim.
-/

/-- The producible raw target images of the transported representation are
the checked images of the old ones. -/
theorem representedProducible_relabelTarget
    (rho : SystemRelabeling targetA targetB)
    (hrange : R.RangeIn targetA.tileSet) :
    representedProducible (R.relabelTarget rho.checkedTile) slice simulator =
      rho.relabelAssembly '' representedProducible R slice simulator := by
  ext c
  constructor
  · rintro ⟨source, hproducible, rfl⟩
    exact ⟨R.represented slice source.1, ⟨source, hproducible, rfl⟩,
      (represented_relabelTarget rho hrange source.1).symm⟩
  · rintro ⟨c', ⟨source, hproducible, rfl⟩, rfl⟩
    exact ⟨source, hproducible,
      represented_relabelTarget rho hrange source.1⟩

/-- The terminal raw target images of the transported representation are the
checked images of the old ones. -/
theorem representedTerminal_relabelTarget
    (rho : SystemRelabeling targetA targetB)
    (hrange : R.RangeIn targetA.tileSet) :
    representedTerminal (R.relabelTarget rho.checkedTile) slice simulator =
      rho.relabelAssembly '' representedTerminal R slice simulator := by
  ext c
  constructor
  · rintro ⟨source, hproducible, hterminal, rfl⟩
    exact ⟨R.represented slice source.1,
      ⟨source, hproducible, hterminal, rfl⟩,
      (represented_relabelTarget rho hrange source.1).symm⟩
  · rintro ⟨c', ⟨source, hproducible, hterminal, rfl⟩, rfl⟩
    exact ⟨source, hproducible, hterminal,
      represented_relabelTarget rho hrange source.1⟩

/-- Definition 2.1 transports: producible and terminal image equalities move
along the checked image, and clean mapping is support-level, hence blind to
the relabeling. -/
theorem EquivalentProductions.relabelTarget
    (h : EquivalentProductions R slice simulator targetA)
    (rho : SystemRelabeling targetA targetB)
    (hrange : R.RangeIn targetA.tileSet) :
    EquivalentProductions (R.relabelTarget rho.checkedTile) slice simulator
      targetB where
  producible_images := by
    rw [representedProducible_relabelTarget rho hrange,
      h.producible_images, rho.producibleAssemblies_relabel]
  terminal_images := by
    rw [representedTerminal_relabelTarget rho hrange,
      h.terminal_images, rho.terminalAssemblies_relabel]
  clean := by
    intro source hproducible
    have hclean := h.clean source hproducible
    unfold Blocks.Representation.MapsCleanly at hclean ⊢
    rw [represented_relabelTarget rho hrange source.1]
    exact hclean.of_support_eq (rho.relabelAssembly_support _)

/-- Definition 2.2 transports: a simulator step whose old decoded images
rawly produce in the old target has relabeled decoded images that rawly
produce in the relabeled target. -/
theorem Follows.relabelTarget (hfollows : Follows R slice simulator targetA)
    (rho : SystemRelabeling targetA targetB)
    (hrange : R.RangeIn targetA.tileSet) :
    Follows (R.relabelTarget rho.checkedTile) slice simulator targetB := by
  intro before after hbefore hafter hproduces
  have hraw := rho.rawProduces_relabelAssembly
    (hfollows hbefore hafter hproduces)
  rwa [← represented_relabelTarget rho hrange before.1,
    ← represented_relabelTarget rho hrange after.1] at hraw

/-- Definition 2.3 transports.  A producible relabeled-target state pulls
back through the inverse relabeling; the old witness at the pulled-back state
is reused with its *exact* representative set of simulator states, since the
simulator side is untouched.  Forward continuations push forward along the
state round trip; the backward clause converts relabeled decode fibers to old
decode fibers by injectivity of checked relabeling on the inventory-legal
represented images. -/
theorem Models.relabelTarget (hmodels : Models R slice simulator targetA)
    (rho : SystemRelabeling targetA targetB)
    (hrange : R.RangeIn targetA.tileSet) :
    Models (R.relabelTarget rho.checkedTile) slice simulator targetB := by
  intro alphaB halphaB
  have halphaA : targetA.Producible (rho.symm.relabelState alphaB) :=
    rho.symm.producible_relabelState halphaB
  obtain ⟨w⟩ := hmodels (rho.symm.relabelState alphaB) halphaA
  have hconvert : ∀ (state : simulator.State) (gammaB : targetB.State),
      (R.relabelTarget rho.checkedTile).represented slice state.1 =
        gammaB.1 →
      R.represented slice state.1 = (rho.symm.relabelState gammaB).1 := by
    intro state gammaB hdecode
    rw [represented_relabelTarget rho hrange state.1] at hdecode
    have himage := congrArg rho.symm.relabelAssembly hdecode
    rw [rho.symm_relabelAssembly_relabelAssembly
      (usesOnly_represented_of_rangeIn hrange state.1)] at himage
    exact himage
  refine ⟨{ reps := w.reps, typed := ?_, forward := ?_, backward := ?_ }⟩
  · intro source hsource
    obtain ⟨hproducible, hdecode⟩ := w.typed source hsource
    refine ⟨hproducible, ?_⟩
    rw [represented_relabelTarget rho hrange source.1, hdecode]
    exact congrArg Subtype.val (rho.relabelState_symm_relabelState alphaB)
  · intro betaB hbetaB hproducesB source hsource
    have hbetaA : targetA.Producible (rho.symm.relabelState betaB) :=
      rho.symm.producible_relabelState hbetaB
    have hproducesA : targetA.Produces (rho.symm.relabelState alphaB)
        (rho.symm.relabelState betaB) :=
      rho.symm.produces_relabelState hproducesB
    obtain ⟨finish, hfinishProducible, hfinishDecode, hfinishProduces⟩ :=
      w.forward hbetaA hproducesA source hsource
    refine ⟨finish, hfinishProducible, ?_, hfinishProduces⟩
    rw [represented_relabelTarget rho hrange finish.1, hfinishDecode]
    exact congrArg Subtype.val (rho.relabelState_symm_relabelState betaB)
  · intro betaB hbetaB hproducesB before finish hbefore hfinish hproduces
      hdecodeBefore hdecodeFinish
    exact w.backward (rho.symm.producible_relabelState hbetaB)
      (rho.symm.produces_relabelState hproducesB) hbefore hfinish hproduces
      (hconvert before alphaB hdecodeBefore)
      (hconvert finish betaB hdecodeFinish)

/-- Full Definition 2.4 transports clause by clause.  The simulator, scale,
slice, simulator seed, and platform are literally unchanged; only the
representation's output side moves through the checked tile map. -/
theorem Simulates.relabelTarget (hsim : Simulates R slice simulator targetA)
    (rho : SystemRelabeling targetA targetB)
    (hrange : R.RangeIn targetA.tileSet) :
    Simulates (R.relabelTarget rho.checkedTile) slice simulator targetB where
  equivalentProductions :=
    hsim.equivalentProductions.relabelTarget rho hrange
  follows := hsim.follows.relabelTarget rho hrange
  models := hsim.models.relabelTarget rho hrange

/-! ## 3. Packaged transport and semantic coverage -/

variable {platform : TilePlatform simulatorDim SimulatorLabel}
  {temperature : ℕ}

/-- Transport a complete pointwise semantic package to a relabeled packed
target.  The scale, initialized simulator (hence its seed), and platform
certificate are the *same fields*; only the representation output side
changes.  The relabeling relates the two systems' used glues; no packed-
system equality and no whole-carrier equivalence is consumed. -/
def PointwiseSimulation.relabelTarget
    {targetA : PackedSystem.{u₁} targetDim}
    {targetB : PackedSystem.{u₂} targetDim}
    (pw : PointwiseSimulation platform temperature slice targetA)
    (rho : SystemRelabeling targetA.system targetB.system)
    (hrange : pw.representation.RangeIn targetA.system.tileSet) :
    PointwiseSimulation platform temperature slice targetB where
  scale := pw.scale
  simulator := pw.simulator
  programmed := pw.programmed
  representation := pw.representation.relabelTarget rho.checkedTile
  simulates := pw.simulates.relabelTarget rho hrange

@[simp]
theorem PointwiseSimulation.relabelTarget_scale
    {targetA : PackedSystem.{u₁} targetDim}
    {targetB : PackedSystem.{u₂} targetDim}
    (pw : PointwiseSimulation platform temperature slice targetA)
    (rho : SystemRelabeling targetA.system targetB.system)
    (hrange : pw.representation.RangeIn targetA.system.tileSet) :
    (pw.relabelTarget rho hrange).scale = pw.scale := rfl

/-- The simulator — and with it the fixed platform initialization and the
exact simulator seed — is unchanged by target relabeling. -/
@[simp]
theorem PointwiseSimulation.relabelTarget_simulator
    {targetA : PackedSystem.{u₁} targetDim}
    {targetB : PackedSystem.{u₂} targetDim}
    (pw : PointwiseSimulation platform temperature slice targetA)
    (rho : SystemRelabeling targetA.system targetB.system)
    (hrange : pw.representation.RangeIn targetA.system.tileSet) :
    (pw.relabelTarget rho hrange).simulator = pw.simulator := rfl

@[simp]
theorem PointwiseSimulation.relabelTarget_representation_decode
    {targetA : PackedSystem.{u₁} targetDim}
    {targetB : PackedSystem.{u₂} targetDim}
    (pw : PointwiseSimulation platform temperature slice targetA)
    (rho : SystemRelabeling targetA.system targetB.system)
    (hrange : pw.representation.RangeIn targetA.system.tileSet)
    (content : Blocks.Content simulatorDim pw.scale
      (TileType simulatorDim (GluePort SimulatorLabel))) :
    (pw.relabelTarget rho hrange).representation.decode content =
      (pw.representation.decode content).bind rho.checkedTile := rfl

/-- Semantic coverage up to relabeling: every packed target of the class is
the relabeled decode of some admissible valid canonical code.  The
comparison is `Nonempty (SystemRelabeling …)` — used-glue data only — so the
notion is universe-safe, ignores unused ambient labels on either side, and
never demands literal packed-system equality.  This is a semantic
proposition: no computability of a code-choosing function is asserted. -/
def CoversUpTo {targetDim : ℕ}
    (admissible : CanonicalTargetCode targetDim → Prop)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  ∀ target, targetClass target →
    ∃ (code : CanonicalTargetCode targetDim) (hcode : code.Valid),
      admissible code ∧
        Nonempty (SystemRelabeling (code.system hcode) target.system)

/-- Coverage is contravariant in the target class. -/
theorem CoversUpTo.mono {targetDim : ℕ}
    {admissible : CanonicalTargetCode targetDim → Prop}
    {larger smaller : PackedSystem.{u} targetDim → Prop}
    (hcovers : CoversUpTo admissible larger)
    (hsub : ∀ target, smaller target → larger target) :
    CoversUpTo admissible smaller :=
  fun target htarget => hcovers target (hsub target htarget)

/-- Coverage is monotone in the admissibility predicate. -/
theorem CoversUpTo.mono_admissible {targetDim : ℕ}
    {weaker stronger : CanonicalTargetCode targetDim → Prop}
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (hcovers : CoversUpTo stronger targetClass)
    (himp : ∀ code, stronger code → weaker code) :
    CoversUpTo weaker targetClass := by
  intro target htarget
  obtain ⟨code, hcode, hadmissible, hrelabel⟩ := hcovers target htarget
  exact ⟨code, hcode, himp code hadmissible, hrelabel⟩

end Simulation
end Tile
