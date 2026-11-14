/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.AnchorMacrostep

/-!
# Liveness is the build obligation plus the gap

`OpenFrontierIsLive` asks that a producible simulator state whose decoded image
still admits a target attachment is not terminal.  Stated that way it looks like
a global no-deadlock theorem about every microscopic partial macrotile, which is
the kind of statement a construction paper never proves.

It is not one.  Split on the checkpoint predicate.

* At a checkpoint, `AnchorBuildOneBlock` already hands over a finite production
  that realizes the target attachment.  That production cannot be empty -- its
  endpoint decodes to a strictly larger target assembly -- so its first step is
  the attachment the liveness clause asks for.  Nothing new is needed.
* Away from a checkpoint, the image is irrelevant.  What remains is the much
  smaller obligation `AnchorGapIsLive`: a producible state with an occupied
  anchor whose block does not decode is not terminal.  For the paper's
  chronology that is exactly one phase -- the interval after a probe has claimed
  a centre and before its selection row has finished -- and it is a statement
  about that gadget alone, with no quantifier over target assemblies.

So the fifth residual is not independent: it costs the third residual, which is
owed anyway, plus one lemma about one phase.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM
open Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {anchor : Blocks.Offset simulatorDim scale}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-! ## 1. A nonempty finite production has a first attachment -/

/-- A finite production between distinct states begins with an attachment. -/
theorem exists_canAttach_of_finiteProduces_ne {source finish : simulator.State}
    (hproduces : simulator.FiniteProduces source finish) (hne : source ≠ finish) :
    ∃ (cell : Geometry.Position simulatorDim)
      (tile : TileType simulatorDim (GluePort SimulatorLabel)),
      simulator.CanAttach source cell tile := by
  change Relation.ReflTransGen simulator.OneStep source finish at hproduces
  rcases Relation.ReflTransGen.cases_head hproduces with rfl | ⟨middle, hstep, _⟩
  · exact absurd rfl hne
  · obtain ⟨cell, tile, hattach, _⟩ :=
      (simulator.oneStep_iff_exists_canAttach source middle).mp hstep
    exact ⟨cell, tile, hattach⟩

/-! ## 2. The residual that is left over -/

/-- **The gap phase is live.**  A producible state that is not a checkpoint --
some macroblock has claimed its anchor and still does not decode -- admits an
attachment.  No target assembly appears in the statement. -/
def AnchorGapIsLive
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (simulator : System simulatorDim SimulatorLabel) : Prop :=
  ∀ source : simulator.State, simulator.Producible source →
    ¬ R.AnchorDecoded slice anchor source.1 →
      ∃ (cell : Geometry.Position simulatorDim)
        (tile : TileType simulatorDim (GluePort SimulatorLabel)),
        simulator.CanAttach source cell tile

/-! ## 3. The reduction -/

/-- **Liveness from the build obligation and the gap.**  The liveness clause now
carries the producibility of the decoded target assembly that `build` asks for,
so image soundness is no longer needed here: this is exactly `build` plus the
gap. -/
theorem openFrontierIsLive_of_build
    (build : AnchorBuildOneBlock R slice anchor simulator target)
    (gap : AnchorGapIsLive R slice anchor simulator) :
    OpenFrontierIsLive R slice simulator target := by
  intro source hsource alpha halphaProducible halpha y t hattach
  by_cases hQ : R.AnchorDecoded slice anchor source.1
  · have hdecode : R.represented slice source.1 = alpha.1 := halpha.symm
    obtain ⟨finish, hproduces, _, hfinish⟩ :=
      build alpha halphaProducible y t hattach source hsource hQ hdecode
        (vacant_anchor_of_canAttach hattach hQ hdecode)
    refine exists_canAttach_of_finiteProduces_ne hproduces ?_
    intro hEq
    rw [hEq, hfinish] at hdecode
    have hy : alpha.1.place y t y = alpha.1 y := congrFun hdecode y
    rw [Configuration.place_same alpha.1 y t, hattach.2.1] at hy
    exact Option.some_ne_none t hy
  · exact gap source hsource hQ

/-- **The same, with image soundness taken from the commit clause.**  This is the
form the certificate can use: `macrostepAtAnchor` is already given `commit` and
`seed_decodes`, so adopting this reduction costs it nothing beyond `gap`. -/
theorem openFrontierIsLive_of_build_of_commit
    (build : AnchorBuildOneBlock R slice anchor simulator target)
    (gap : AnchorGapIsLive R slice anchor simulator) :
    OpenFrontierIsLive R slice simulator target :=
  openFrontierIsLive_of_build build gap

end Simulation
end Tile

namespace Tile.Simulation
#check exists_canAttach_of_finiteProduces_ne
#check AnchorGapIsLive
#check openFrontierIsLive_of_build
#check openFrontierIsLive_of_build_of_commit

#print axioms exists_canAttach_of_finiteProduces_ne
#print axioms openFrontierIsLive_of_build
#print axioms openFrontierIsLive_of_build_of_commit
end Tile.Simulation
