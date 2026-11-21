/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.TranslateRepresented
import Tile.Simulation.CleanConfinement

/-!
# Clean mapping and `Follows` transport along a translation

Two more of the certificate's five fields.

Confinement transports because everything it mentions does: a macroblock is
occupied in the shifted assembly exactly when the corresponding block was
occupied in the original (root 1685 moves the window), the decoded image shifts
by the matching target vector, and "within one face" is itself invariant under
translation.

`Follows` transports because a production between shifted states is a production
between the originals, and a target production transports forward.

Confinement rather than clean mapping is the right carrier here: clean mapping's
other disjunct is origin pinning, which is not translation invariant and which
this project never uses -- every clean-mapping witness in the tree comes from
`Blocks.Representation.SupportConfined`.
-/

set_option autoImplicit false

namespace Tile

namespace Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {payload : Type*}

/-- A macroblock of a shifted assembly is occupied exactly when the
corresponding macroblock of the original is. -/
theorem occupiedBlock_translate_blockShift
    (c : Configuration (Geometry.Position simulatorDim) payload)
    (u q : Geometry.Position simulatorDim) :
    OccupiedBlock scale (Configuration.translate (blockShift scale u) c) q ↔
      OccupiedBlock scale c (q - u) := by
  unfold OccupiedBlock
  rw [extract_translate_blockShift]

end Blocks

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

/-- **Confinement transports.** -/
theorem supportConfined_translate (w : Geometry.Position targetDim)
    {c : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))}
    (h : R.SupportConfined slice c) :
    R.SupportConfined slice
      (Configuration.translate (Blocks.blockShift scale (slice.embed w)) c) := by
  intro p hp
  obtain ⟨q, hq, hnear⟩ :=
    h (p - slice.embed w)
      ((Blocks.occupiedBlock_translate_blockShift c (slice.embed w) p).mp hp)
  refine ⟨q + w, ?_, ?_⟩
  · rw [Blocks.represented_translate_blockShift, Configuration.mem_support]
    show R.represented slice c (q + w - w) ≠ none
    rw [add_sub_cancel_right]
    exact hq
  · have := Blocks.WithinOneFace.translate (slice.embed w) hnear
    have hp' : Geometry.Position.translate (slice.embed w) (p - slice.embed w) = p := by
      funext i; show slice.embed w i + (p i - slice.embed w i) = p i; ring
    have hq' : Geometry.Position.translate (slice.embed w) (slice.embed q)
        = slice.embed (q + w) := by
      funext i
      show slice.embed w i + slice.embed q i = slice.embed (q + w) i
      rw [map_add slice.embed]
      show slice.embed w i + slice.embed q i = slice.embed q i + slice.embed w i
      ring
    rwa [hp', hq'] at this

/-- Raw target productions transport. -/
theorem rawProduces_translate (w : Geometry.Position targetDim)
    {a b : RawAssembly targetDim (GluePort TargetLabel)}
    (h : target.RawProduces a b) :
    (ATAM.TranslationDynamics.translateSystem w target).RawProduces
      (Configuration.translate w a) (Configuration.translate w b) := by
  obtain ⟨before, after, hb, ha, hprod⟩ := h
  refine ⟨ATAM.TranslationDynamics.translateState w target before,
    ATAM.TranslationDynamics.translateState w target after, ?_, ?_, ?_⟩
  · show Configuration.translate w before.1 = _; rw [hb]
  · show Configuration.translate w after.1 = _; rw [ha]
  · exact (ATAM.TranslationDynamics.produces_translate_iff w target before after).mpr
      hprod

/-- **`Follows` transports.** -/
theorem follows_translate (w : Geometry.Position targetDim)
    (hfollows : Follows R slice simulator target) :
    Follows R slice
      (ATAM.TranslationDynamics.translateSystem
        (Blocks.blockShift scale (slice.embed w)) simulator)
      (ATAM.TranslationDynamics.translateSystem w target) := by
  intro before after hbefore hafter hprod
  obtain ⟨b0, hb0⟩ : ∃ b0 : simulator.State,
      ATAM.TranslationDynamics.translateState
        (Blocks.blockShift scale (slice.embed w)) simulator b0 = before :=
    ⟨ATAM.TranslationDynamics.untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator before,
      ATAM.TranslationDynamics.translateState_untranslateState _ _ _⟩
  obtain ⟨a0, ha0⟩ : ∃ a0 : simulator.State,
      ATAM.TranslationDynamics.translateState
        (Blocks.blockShift scale (slice.embed w)) simulator a0 = after :=
    ⟨ATAM.TranslationDynamics.untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator after,
      ATAM.TranslationDynamics.translateState_untranslateState _ _ _⟩
  subst hb0
  subst ha0
  rw [represented_translateState w b0, represented_translateState w a0]
  refine rawProduces_translate w (hfollows ?_ ?_ ?_)
  · exact (ATAM.TranslationDynamics.producible_translate_iff _ simulator b0).mp hbefore
  · exact (ATAM.TranslationDynamics.producible_translate_iff _ simulator a0).mp hafter
  · exact (ATAM.TranslationDynamics.produces_translate_iff _ simulator b0 a0).mp hprod

end Simulation
end Tile

namespace Tile
#check Blocks.occupiedBlock_translate_blockShift
#check Simulation.supportConfined_translate
#check Simulation.follows_translate

#print axioms Blocks.occupiedBlock_translate_blockShift
#print axioms Simulation.supportConfined_translate
#print axioms Simulation.rawProduces_translate
#print axioms Simulation.follows_translate
end Tile
