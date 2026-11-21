/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.TranslateCertificate
import Tile.Simulation.CanonicalReseed

/-!
# The reseed invariant transports

`CanonicalPointwiseSimulation.ofCertificate` consumes a certificate *and* its
reseed invariant, so the translation transport is not finished until the
invariant travels too.

Its single clause has the shape of `cofinal`: it reads a decoding equation
backwards and produces a representative in an interval.  The same three moves
work -- pull both endpoints back through the shift, use that translation of
configurations is a bijection to undo the decoding equation, and push the
resulting representative forward.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM
open Tile.Geometry

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- **The reseed invariant transports.** -/
theorem CanonicalReseedInvariant.translate (w : Geometry.Position targetDim)
    {F : CanonicalFiberFamily R slice simulator target}
    (inv : CanonicalReseedInvariant R slice simulator target F) :
    CanonicalReseedInvariant R slice
      (ATAM.TranslationDynamics.translateSystem
        (Blocks.blockShift scale (slice.embed w)) simulator)
      (ATAM.TranslationDynamics.translateSystem w target) (F.translate w) where
  interval_core := by
    rintro alpha beta source realization halpha ⟨s, hs, rfl⟩ hstep hprod hdecode
    have hbase :
        R.represented slice
            (ATAM.TranslationDynamics.untranslateState
              (Blocks.blockShift scale (slice.embed w)) simulator realization).1
          = (ATAM.TranslationDynamics.untranslateState w target beta).1 := by
      have key : Configuration.translate w
          (R.represented slice
            (ATAM.TranslationDynamics.untranslateState
              (Blocks.blockShift scale (slice.embed w)) simulator realization).1)
          = Configuration.translate w
            (ATAM.TranslationDynamics.untranslateState w target beta).1 := by
        rw [← represented_of_translated w realization, hdecode]
        exact (congrArg Subtype.val
          (ATAM.TranslationDynamics.translateState_untranslateState w target beta)).symm
      have hback := congrArg (Configuration.translate (-w)) key
      simpa using hback
    have hprod' : simulator.Produces s
        (ATAM.TranslationDynamics.untranslateState
          (Blocks.blockShift scale (slice.embed w)) simulator realization) := by
      have h := (ATAM.TranslationDynamics.produces_untranslate_iff
        (Blocks.blockShift scale (slice.embed w)) simulator
        (ATAM.TranslationDynamics.translateState
          (Blocks.blockShift scale (slice.embed w)) simulator s) realization).mpr hprod
      rwa [ATAM.TranslationDynamics.untranslateState_translateState] at h
    obtain ⟨core, hcore, hsc, hcr⟩ := inv.interval_core
      ((ATAM.TranslationDynamics.producible_untranslate_iff w target alpha).mpr halpha)
      hs
      ((ATAM.TranslationDynamics.produces_untranslate_iff w target alpha beta).mpr hstep)
      hprod'
      hbase
    exact ⟨_, ⟨core, hcore, rfl⟩,
      (ATAM.TranslationDynamics.produces_translate_iff _ simulator s core).mpr hsc,
      by
        have := (ATAM.TranslationDynamics.produces_translate_iff
          (Blocks.blockShift scale (slice.embed w)) simulator core
          (ATAM.TranslationDynamics.untranslateState
            (Blocks.blockShift scale (slice.embed w)) simulator realization)).mpr hcr
        rwa [ATAM.TranslationDynamics.translateState_untranslateState] at this⟩

end Simulation
end Tile

namespace Tile.Simulation
#check CanonicalReseedInvariant.translate
#print axioms CanonicalReseedInvariant.translate
end Tile.Simulation
