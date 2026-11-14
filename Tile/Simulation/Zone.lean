/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.Dynamics
import Tile.Simulation.CleanConfinement
import Tile.ATAM.Replay

/-!
# Simulation zones: projections, the represented seed, and clean confinement

Plan §7.2 row `Simulation/Zone` and §7.10 row `Simulation/Zone` (contract: *SIM2 without
W5; generic origin-block exception kept*), nodes SIM1 and SIM2, plus the generic
clean-zone adapter of §7.3 ("Zone / clean confinement").  Paper proofs: P r07 C2.1,
D r07 C3.1, D r01 §4 (seed-image equality), P r06 C2.7.

* **SIM1.**  Full `Simulates` (Definition 2.4) projects to `EquivalentProductions` and to
  each of its five clauses: image soundness, image completeness, clean mapping, terminal
  soundness and terminal completeness.  No temperature or geometry hypothesis.
* **SIM2.**  From `EquivalentProductions` alone, the decoded simulator seed is the target
  seed: `R*(σ_S) = σ_T`.  Soundness at the simulator seed gives a target-producible state
  with value `R*(σ_S)`, which extends `σ_T` (production monotonicity); completeness at the
  target seed gives a simulator-producible `β` with `R*(β) = σ_T`, and `σ_S ⊆ β` with
  `represented_mono` gives `R*(σ_S) ⊆ σ_T`.  No W5 or target-specific premise.
* **Generic clean-zone adapter.**  For any dimensions, scale, slice and configurations
  `α`, `β` with `MapsCleanlyTo scale slice α β`, every occupied simulator macroblock is the
  origin block or within one full-grid face of the embedding of a cell of `supp β`; the
  origin exception is dropped exactly when the origin block is itself near `β`
  (in particular when the origin is represented, which yields the CleanConfinement
  invariant `Representation.SupportConfined`).  Physical support lies in the cells of
  those blocks, and a finite `β` support gives a finite physical support.

## Exported declarations (plan §7.10 row `Simulation/Zone`)

* `Tile.Simulation.simulates_toEquivalentProductions` — SIM1.
* `Tile.Simulation.represented_seed_eq` — SIM2.
* `Tile.Simulation.clean_occupiedBlock_neighborhood` — generic adapter, origin block kept.
* `Tile.Simulation.clean_occupiedBlock_neighborhood_of_origin` — generic adapter with the
  origin exception discharged by a near-origin witness.
* `Tile.Simulation.clean_supportConfined` — clean mapping plus a represented origin gives
  `Tile.Blocks.Representation.SupportConfined` (absorbs `Simulation/CleanConfinement`).
* `Tile.Simulation.clean_finiteSupport` — physical support inside the cells of the
  allowed blocks, and finite when `supp β` is finite.
-/

namespace Tile
namespace Simulation

open ATAM

section Projections

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}
  {T : System targetDim TargetLabel}

/-- **SIM1.**  Full simulation projects to equivalent productions and to each of its five
clauses: the production core (image soundness, image completeness, clean mapping),
terminal soundness and terminal completeness, each with its actual premises. -/
theorem simulates_toEquivalentProductions (h : Simulates R slice S T) :
    EquivalentProductions R slice S T ∧ ProductionCore R slice S T ∧
      (∀ source : S.State, S.Producible source → S.Terminal source →
        T.RawTerminal (R.represented slice source.1)) ∧
      (∀ targetState : T.State, T.Producible targetState → T.Terminal targetState →
        ∃ source : S.State, S.Producible source ∧ S.Terminal source ∧
          R.represented slice source.1 = targetState.1) :=
  ⟨h.equivalentProductions, h.equivalentProductions.productionCore,
    fun _ hsource hterminal => h.equivalentProductions.terminal_sound hsource hterminal,
    fun _ htarget hterminal => h.equivalentProductions.terminal_complete htarget hterminal⟩

/-- **SIM2.**  Under equivalent productions the decoded simulator seed is exactly the
target seed, as typed configurations.  No target-specific premise. -/
theorem represented_seed_eq (h : EquivalentProductions R slice S T) :
    R.represented slice S.seed = T.seed := by
  apply Configuration.IsSubconfiguration.antisymm
  · -- `R*(σ_S) ⊆ σ_T`: a simulator preimage of the target seed contains `σ_S`.
    obtain ⟨source, hsource, himage⟩ := h.image_complete T.seed_producible
    have hseed : Configuration.IsSubconfiguration S.seedState.1 source.1 :=
      System.Produces.isSubconfiguration S hsource
    have hmono := R.represented_mono slice hseed
    rw [himage] at hmono
    exact hmono
  · -- `σ_T ⊆ R*(σ_S)`: the image of the simulator seed is target-producible.
    obtain ⟨targetState, htarget, hvalue⟩ := h.image_sound S.seed_producible
    have hseed : Configuration.IsSubconfiguration T.seedState.1 targetState.1 :=
      System.Produces.isSubconfiguration T htarget
    rw [hvalue] at hseed
    exact hseed

end Projections

section CleanZone

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {α : Configuration (Geometry.Position simulatorDim) simulatorTile}
  {β : Configuration (Geometry.Position targetDim) targetTile}

/-- **Generic clean-zone adapter.**  Under clean mapping every occupied simulator
macroblock is the origin block or lies within one full-grid face of the embedding of a
cell of `supp β`.  The origin exception is kept. -/
theorem clean_occupiedBlock_neighborhood
    (hclean : Blocks.MapsCleanlyTo scale slice α β)
    {p : Geometry.Position simulatorDim} (hp : Blocks.OccupiedBlock scale α p) :
    p = Geometry.Position.origin ∨ Blocks.NearRepresented slice β p := by
  rcases hclean with horigin | hregular
  · exact Or.inl (horigin p hp)
  · exact Or.inr (hregular p hp)

/-- The generic adapter without the origin exception, once the origin block itself is
near `supp β`. -/
theorem clean_occupiedBlock_neighborhood_of_origin
    (hclean : Blocks.MapsCleanlyTo scale slice α β)
    (horigin : Blocks.NearRepresented slice β Geometry.Position.origin)
    {p : Geometry.Position simulatorDim} (hp : Blocks.OccupiedBlock scale α p) :
    Blocks.NearRepresented slice β p := by
  rcases clean_occupiedBlock_neighborhood hclean hp with rfl | hnear
  · exact horigin
  · exact hnear

/-- Clean mapping with a represented origin is the CleanConfinement invariant
`SupportConfined` (the origin-exception-free strengthening of clean mapping). -/
theorem clean_supportConfined
    {R : Blocks.Representation simulatorDim targetDim scale simulatorTile targetTile}
    (hclean : R.MapsCleanly slice α)
    (horigin : (Geometry.Position.origin : Geometry.Position targetDim) ∈
      (R.represented slice α).support) :
    R.SupportConfined slice α := by
  rcases hclean with hpinned | hregular
  · exact R.supportConfined_of_originPinned slice hpinned horigin
  · exact hregular

/-- **Generic clean-zone adapter, physical form.**  Under clean mapping to a finite
`supp β`, the physical support lies in the cells of the origin block and of the blocks
within one face of the embedded `supp β`; hence it is finite. -/
theorem clean_finiteSupport
    (hclean : Blocks.MapsCleanlyTo scale slice α β) (hβ : β.support.Finite) :
    α.support ⊆ ↑(Blocks.physicalCells scale
        (insert Geometry.Position.origin (Blocks.nearBlocks slice hβ.toFinset))) ∧
      α.support.Finite := by
  classical
  have hsub : α.support ⊆ ↑(Blocks.physicalCells scale
      (insert Geometry.Position.origin (Blocks.nearBlocks slice hβ.toFinset))) := by
    intro cell hcell
    have hoccupied : Blocks.OccupiedBlock scale α (Blocks.blockIndex scale cell) :=
      (Blocks.occupiedBlock_iff_exists_physical α (Blocks.blockIndex scale cell)).mpr
        ⟨cell, (Blocks.mem_cells_iff scale (Blocks.blockIndex scale cell) cell).mpr rfl,
          hcell⟩
    have hblock : Blocks.blockIndex scale cell ∈
        insert Geometry.Position.origin (Blocks.nearBlocks slice hβ.toFinset) := by
      rcases clean_occupiedBlock_neighborhood hclean hoccupied with horigin | ⟨q, hq, hface⟩
      · rw [horigin]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        exact (Blocks.mem_nearBlocks_iff slice hβ.toFinset _).mpr
          ⟨q, hβ.mem_toFinset.mpr hq, hface⟩
    exact (Blocks.mem_physicalCells_iff scale _ cell).mpr
      ⟨Blocks.blockIndex scale cell, hblock,
        (Blocks.mem_cells_iff scale (Blocks.blockIndex scale cell) cell).mpr rfl⟩
  exact ⟨hsub, (Finset.finite_toSet _).subset hsub⟩

end CleanZone

end Simulation
end Tile
