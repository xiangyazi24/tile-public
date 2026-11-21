/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.RawOffered

@[expose] public section


/-!
# Completed chain artifacts preserve the semantic codec

`CompletedChain` records the normalized output of the existing chain transducer:
its installed slot determines the retained D digits and exit side, its counters
are spent, and OUT's LIVE mark identifies an inventory tile. Entry preservation
is proved from this artifact, rather than included in its definition.

`SourceWord` additionally permits canonical seed words. Neither relation proves
that an actual world publication or seed input has this provenance. Those
physical producers, and a compatible world/lane history, remain open.
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliverySource

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Edge Macro Side)
open Tile.Construction.Passes.Out.CarriedWord (render digVal outMarks)
open Tile.Construction.Select.CarriedWordSelection (codeContent)
open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Select.Payload (Encodes)
open Tile.Construction.Model.ServiceInstallLayout (Payload exitSide slotSite)
open Tile.Construction.Model.PayloadScale (r5C r5M)
open Tile.Construction.Model.WordCodec (tileIdx)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)

/-- The exact normalized chain artifact, retaining copy digits and spent counters.
The irreducible boundary keeps symbolic word equality checks from expanding the
entire counter/body encoding; `completedWord_eq` exposes the unchanged value. -/
@[irreducible] def completedWord (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : List Bool :=
  let c := codeContent code hcode dig (seedCB n) (seedProbe n)
  true :: bits (render (Tile.Construction.Chain.Word.spentContent (digVal dig) c)
    (outMarks (-w) c (tileIdx code u + 1)))

/-- Explicit unfolding equation for the normalized completed artifact. -/
theorem completedWord_eq (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    completedWord code hcode n w dig u =
      let c := codeContent code hcode dig (seedCB n) (seedProbe n)
      true :: bits (render (Tile.Construction.Chain.Word.spentContent (digVal dig) c)
        (outMarks (-w) c (tileIdx code u + 1))) := by
  unfold completedWord
  rfl

variable (hn : code.tiles.length = n)

end Tile.Construction.Intake.DeliverySource
