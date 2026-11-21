/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.TranslateClean
import Tile.Simulation.CanonicalSimulation

/-!
# The fiber family transports

The last of the certificate's five fields.  The representative family of the
shifted systems is the image of the original family under the shift: every
clause is a statement about producibility, production and decoding, and all
three transport.

The one step that is not immediate is `cofinal`, which reads a decoding
*equation* backwards.  Translation of configurations is a bijection
(`Configuration.translateEquiv`), so an equation between shifted images is an
equation between the originals, and the original family's cofinality applies.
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

/-- The decoded image of a shifted state, read through the pullback. -/
theorem represented_of_translated (w : Geometry.Position targetDim)
    (source : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).State) :
    R.represented slice source.1 =
      Configuration.translate w
        (R.represented slice
          (ATAM.TranslationDynamics.untranslateState
            (Blocks.blockShift scale (slice.embed w)) simulator source).1) := by
  conv_lhs =>
    rw [← ATAM.TranslationDynamics.translateState_untranslateState
      (Blocks.blockShift scale (slice.embed w)) simulator source]
  exact represented_translateState w _

/-- **The representative family transports.** -/
def CanonicalFiberFamily.translate (w : Geometry.Position targetDim)
    (F : CanonicalFiberFamily R slice simulator target) :
    CanonicalFiberFamily R slice
      (ATAM.TranslationDynamics.translateSystem
        (Blocks.blockShift scale (slice.embed w)) simulator)
      (ATAM.TranslationDynamics.translateSystem w target) where
  reps alpha :=
    (ATAM.TranslationDynamics.translateState
      (Blocks.blockShift scale (slice.embed w)) simulator) ''
      F.reps (ATAM.TranslationDynamics.untranslateState w target alpha)
  inhabited := by
    intro alpha halpha
    obtain ⟨s, hs⟩ := F.inhabited _
      ((ATAM.TranslationDynamics.producible_untranslate_iff w target alpha).mpr halpha)
    exact ⟨_, ⟨s, hs, rfl⟩⟩
  typed := by
    rintro alpha halpha _ ⟨s, hs, rfl⟩
    obtain ⟨hprod, hdec⟩ := F.typed
      ((ATAM.TranslationDynamics.producible_untranslate_iff w target alpha).mpr halpha)
      s hs
    refine ⟨(ATAM.TranslationDynamics.producible_translate_iff _ simulator s).mpr hprod, ?_⟩
    rw [represented_translateState w s, hdec]
    show Configuration.translate w
      (ATAM.TranslationDynamics.untranslateState w target alpha).1 = alpha.1
    exact congrArg Subtype.val
      (ATAM.TranslationDynamics.translateState_untranslateState w target alpha)
  forward := by
    rintro alpha beta halpha hstep _ ⟨s, hs, rfl⟩
    obtain ⟨finish, hfinish, hprod⟩ := F.forward
      ((ATAM.TranslationDynamics.producible_untranslate_iff w target alpha).mpr halpha)
      ((ATAM.TranslationDynamics.produces_untranslate_iff w target alpha beta).mpr hstep)
      s hs
    exact ⟨_, ⟨finish, hfinish, rfl⟩,
      (ATAM.TranslationDynamics.produces_translate_iff _ simulator s finish).mpr hprod⟩
  cofinal := by
    intro alpha realization halpha hreal hdecode
    have hbase :
        R.represented slice
            (ATAM.TranslationDynamics.untranslateState
              (Blocks.blockShift scale (slice.embed w)) simulator realization).1
          = (ATAM.TranslationDynamics.untranslateState w target alpha).1 := by
      have key : Configuration.translate w
          (R.represented slice
            (ATAM.TranslationDynamics.untranslateState
              (Blocks.blockShift scale (slice.embed w)) simulator realization).1)
          = Configuration.translate w
            (ATAM.TranslationDynamics.untranslateState w target alpha).1 := by
        rw [← represented_of_translated w realization, hdecode]
        exact (congrArg Subtype.val
          (ATAM.TranslationDynamics.translateState_untranslateState w target alpha)).symm
      have hback := congrArg (Configuration.translate (-w)) key
      simpa using hback
    obtain ⟨source, hsource, hprod⟩ := F.cofinal
      ((ATAM.TranslationDynamics.producible_untranslate_iff w target alpha).mpr halpha)
      ((ATAM.TranslationDynamics.producible_untranslate_iff _ simulator realization).mpr hreal)
      hbase
    refine ⟨_, ⟨source, hsource, rfl⟩, ?_⟩
    have := (ATAM.TranslationDynamics.produces_translate_iff
      (Blocks.blockShift scale (slice.embed w)) simulator source
      (ATAM.TranslationDynamics.untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator realization)).mpr hprod
    rwa [ATAM.TranslationDynamics.translateState_untranslateState] at this

end Simulation
end Tile

namespace Tile.Simulation
#check represented_of_translated
#check CanonicalFiberFamily.translate

#print axioms represented_of_translated
#print axioms CanonicalFiberFamily.translate
end Tile.Simulation
