/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.TranslateFibers

/-!
# The certificate transports

All five fields of `CanonicalSimulationCertificate` now transport along a
whole-macroblock shift of the simulator paired with the matching shift of the
target, so the certificate itself does.

One field takes an extra input, and deliberately.  Clean mapping is a
disjunction whose other branch is origin pinning, and origin pinning is not
translation invariant -- a shifted origin-pinned assembly is pinned somewhere
else.  Rather than weaken the conclusion, the transport asks for confinement,
which is what every clean-mapping witness in this development is built from
(`Simulation.supportConfined_of_producible`), and which does transport.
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

/-- Confinement of every producible state transports. -/
theorem confined_translate (w : Geometry.Position targetDim)
    (hconf : ∀ source : simulator.State, simulator.Producible source →
      R.SupportConfined slice source.1)
    (source : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).State)
    (hsource : (ATAM.TranslationDynamics.translateSystem
      (Blocks.blockShift scale (slice.embed w)) simulator).Producible source) :
    R.SupportConfined slice source.1 := by
  obtain ⟨base, hbase⟩ : ∃ base : simulator.State,
      ATAM.TranslationDynamics.translateState
        (Blocks.blockShift scale (slice.embed w)) simulator base = source :=
    ⟨ATAM.TranslationDynamics.untranslateState
        (Blocks.blockShift scale (slice.embed w)) simulator source,
      ATAM.TranslationDynamics.translateState_untranslateState _ _ _⟩
  subst hbase
  exact supportConfined_translate w
    (hconf base
      ((ATAM.TranslationDynamics.producible_translate_iff _ simulator base).mp hsource))

/-- **The certificate transports.** -/
def CanonicalSimulationCertificate.translate (w : Geometry.Position targetDim)
    (cert : CanonicalSimulationCertificate R slice simulator target)
    (hconf : ∀ source : simulator.State, simulator.Producible source →
      R.SupportConfined slice source.1) :
    CanonicalSimulationCertificate R slice
      (ATAM.TranslationDynamics.translateSystem
        (Blocks.blockShift scale (slice.embed w)) simulator)
      (ATAM.TranslationDynamics.translateSystem w target) where
  image_sound := image_sound_translate w cert.image_sound
  terminal_sound := terminal_sound_translate w cert.terminal_sound
  clean := fun source hsource =>
    (confined_translate w hconf source hsource).mapsCleanly
  follows := follows_translate w cert.follows
  fibers := cert.fibers.translate w

end Simulation
end Tile

namespace Tile.Simulation
#check confined_translate
#check CanonicalSimulationCertificate.translate

#print axioms confined_translate
#print axioms CanonicalSimulationCertificate.translate
end Tile.Simulation
