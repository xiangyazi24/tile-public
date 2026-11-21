/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CanonicalCodeAtOrigin
import Tile.ATAM.TranslationDynamics
import Tile.Simulation.Productions

/-!
# Translating a simulation

`Tile/ATAM/TranslationDynamics.lean` transports every dynamic notion along a
translation: legality, one-step, finite and omega production, limits,
producibility, terminality.  Root 1685 transports the decoder: shifting an
assembly by whole macroblocks shifts its decoded image by the corresponding
target vector.

This file joins them.  For a simulator moved by the macroblocks of `w` and a
target moved by `w`, every statement of the form "the decoded image of this
producible state is a producible target assembly" transports, and so does its
terminal counterpart.  That is what the certificate's first two fields need.

The pairing `v = blockShift scale (slice.embed w)` is carried as a hypothesis
rather than baked in, so the lemmas read as statements about a shift of the
simulator and the matching shift of the target.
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

/-- The decoded image of a translated state is the translated decoded image. -/
theorem represented_translateState (w : Geometry.Position targetDim)
    (source : simulator.State) :
    R.represented slice
        (ATAM.TranslationDynamics.translateState (Blocks.blockShift scale (slice.embed w)) simulator
          source).1 =
      Configuration.translate w (R.represented slice source.1) :=
  Blocks.represented_translate_blockShift R slice source.1 w

/-- Raw producibility of a target assembly transports to its translate. -/
theorem rawProducible_translate (w : Geometry.Position targetDim)
    {raw : RawAssembly targetDim (GluePort TargetLabel)}
    (h : target.RawProducible raw) :
    (ATAM.TranslationDynamics.translateSystem w target).RawProducible
      (Configuration.translate w raw) := by
  obtain ⟨alpha, halpha, hraw⟩ := h
  refine ⟨ATAM.TranslationDynamics.translateState w target alpha, ?_, ?_⟩
  · exact (ATAM.TranslationDynamics.producible_translate_iff w target alpha).mpr halpha
  · show Configuration.translate w alpha.1 = Configuration.translate w raw
    rw [hraw]

/-- Raw terminality transports to the translate. -/
theorem rawTerminal_translate (w : Geometry.Position targetDim)
    {raw : RawAssembly targetDim (GluePort TargetLabel)}
    (h : target.RawTerminal raw) :
    (ATAM.TranslationDynamics.translateSystem w target).RawTerminal
      (Configuration.translate w raw) := by
  obtain ⟨alpha, halpha, hterminal, hraw⟩ := h
  refine ⟨ATAM.TranslationDynamics.translateState w target alpha, ?_, ?_, ?_⟩
  · exact (ATAM.TranslationDynamics.producible_translate_iff w target alpha).mpr halpha
  · exact (ATAM.TranslationDynamics.terminal_translate_iff w target alpha).mpr hterminal
  · show Configuration.translate w alpha.1 = Configuration.translate w raw
    rw [hraw]

/-- **Image soundness transports.** -/
theorem image_sound_translate (w : Geometry.Position targetDim)
    (himage : ∀ source : simulator.State, simulator.Producible source →
      target.RawProducible (R.represented slice source.1))
    (source : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).State)
    (hsource : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).Producible source) :
    (ATAM.TranslationDynamics.translateSystem w target).RawProducible
      (R.represented slice source.1) := by
  obtain ⟨base, hbase⟩ : ∃ base : simulator.State,
      ATAM.TranslationDynamics.translateState
        (Blocks.blockShift scale (slice.embed w)) simulator base = source :=
    ⟨ATAM.TranslationDynamics.untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator source,
      ATAM.TranslationDynamics.translateState_untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator source⟩
  subst hbase
  rw [represented_translateState w base]
  exact rawProducible_translate w
    (himage base
      ((ATAM.TranslationDynamics.producible_translate_iff
        (Blocks.blockShift scale (slice.embed w)) simulator base).mp hsource))

/-- **Terminal soundness transports.** -/
theorem terminal_sound_translate (w : Geometry.Position targetDim)
    (hterm : ∀ source : simulator.State, simulator.Producible source →
      simulator.Terminal source → target.RawTerminal (R.represented slice source.1))
    (source : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).State)
    (hsource : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).Producible source)
    (hterminal : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).Terminal source) :
    (ATAM.TranslationDynamics.translateSystem w target).RawTerminal
      (R.represented slice source.1) := by
  obtain ⟨base, hbase⟩ : ∃ base : simulator.State,
      ATAM.TranslationDynamics.translateState
        (Blocks.blockShift scale (slice.embed w)) simulator base = source :=
    ⟨ATAM.TranslationDynamics.untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator source,
      ATAM.TranslationDynamics.translateState_untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator source⟩
  subst hbase
  rw [represented_translateState w base]
  exact rawTerminal_translate w
    (hterm base
      ((ATAM.TranslationDynamics.producible_translate_iff
        (Blocks.blockShift scale (slice.embed w)) simulator base).mp hsource)
      ((ATAM.TranslationDynamics.terminal_translate_iff
        (Blocks.blockShift scale (slice.embed w)) simulator base).mp hterminal))

end Simulation
end Tile

namespace Tile.Simulation
#check represented_translateState
#check rawProducible_translate
#check image_sound_translate
#check terminal_sound_translate

#print axioms represented_translateState
#print axioms rawProducible_translate
#print axioms rawTerminal_translate
#print axioms image_sound_translate
#print axioms terminal_sound_translate
end Tile.Simulation
