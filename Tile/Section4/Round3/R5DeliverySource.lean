/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5RawOffered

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

namespace Tile.Section4.Round3.R5DeliverySource

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Edge Macro Side)
open CarriedWord (render digVal outMarks)
open CarriedWordSelection (codeContent)
open MacroSeedR5Word (seedCB seedProbe)
open R5SelectSiteIndex (bits)
open R5SelectPayload (Encodes decodePayload)
open R5ServiceInstallLayout (Payload exitSide slotSite)
open R5PayloadScale (r5C r5M)
open R5WordCodec (tileIdx offered entry)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ)

/-- The exact normalized chain artifact, retaining copy digits and spent counters.
The irreducible boundary keeps symbolic word equality checks from expanding the
entire counter/body encoding; `completedWord_eq` exposes the unchanged value. -/
@[irreducible] def completedWord (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) : List Bool :=
  let c := codeContent code hcode dig (seedCB n) (seedProbe n)
  true :: bits (render (R5ChainWord.spentContent (digVal dig) c)
    (outMarks (-w) c (tileIdx code u + 1)))

/-- Explicit unfolding equation for the normalized completed artifact. -/
theorem completedWord_eq (w : Side) (dig : Bool × Bool)
    (u : TileType 2 (GluePort code.Label)) :
    completedWord code hcode n w dig u =
      let c := codeContent code hcode dig (seedCB n) (seedProbe n)
      true :: bits (render (R5ChainWord.spentContent (digVal dig) c)
        (outMarks (-w) c (tileIdx code u + 1))) := by
  unfold completedWord
  rfl

/-- Installed outgoing slot and inventory provenance of a completed artifact.
No decoded-entry conclusion or fuel threshold is a field of this relation. -/
def CompletedChain (e : Edge) (u : TileType 2 (GluePort code.Label))
    (v : Payload (r5C n) (r5M n)) : Prop :=
  u ∈ code.tileFinset ∧ ∃ (w : Side) (j : Fin 3) (dig : Bool × Bool),
    digVal dig = (RetentionR5Commit.faceIdx (slotSite j)).val ∧
    e.2 = exitSide w j ∧ v.1 = completedWord code hcode n w dig u

/-- A completed artifact encodes the source tile's inventory record on the actual
exit side. `hside_installed` supplies the orientation from the installed slot. -/
theorem completed_encodes {e : Edge} {u : TileType 2 (GluePort code.Label)}
    {v : Payload (r5C n) (r5M n)} (hv : CompletedChain code hcode n e u v) :
    Encodes code hcode (ScaleR5.widths n).1 v.1 (tileIdx code u + 1) e.2 := by
  obtain ⟨hu, w, j, dig, hdig, he, hv⟩ := hv
  have hlt := (R5WordCodec.tileOfId_tileIdx code hu).1
  have hs := R5RawOffered.hside_installed e.1 w j dig hdig
  rw [← he] at hs
  rw [hv, completedWord_eq, ← hs]
  exact R5RawOffered.encodes_spent code hcode n dig _ _ _ _ ⟨by omega, by omega⟩

variable (hn : code.tiles.length = n)

/-- Every inventory entry and the decoded source tile agree with the canonical
word, although the completed physical word retains different bookkeeping bits. -/
theorem completed_entry_decode {e : Edge} {u : TileType 2 (GluePort code.Label)}
    {v : Payload (r5C n) (r5M n)} (hv : CompletedChain code hcode n e u v) :
    (∀ i, entry code hcode (ScaleR5.widths n).1 v i =
      entry code hcode (ScaleR5.widths n).1 (offered code hcode n hn e u) i) ∧
    decodePayload code hcode (ScaleR5.widths n).1 v = some u := by
  have h := completed_encodes code hcode n hv
  have ho := R5WordCodec.offered_encodes code hcode n hn hv.1 e
  refine ⟨fun i => R5WordCodec.entry_eq_of_encodes code hcode h ho i, ?_⟩
  rw [← R5WordCodec.decode_offered code hcode n hn hv.1 e, decodePayload, decodePayload]
  exact R5WordCodec.decode_eq_of_encodes code hcode h ho

/-- Canonical inventory seed artifact or an installed completed chain artifact.
Membership does not assert that a world has published or received this word. -/
def SourceWord (e : Edge) (u : TileType 2 (GluePort code.Label))
    (v : Payload (r5C n) (r5M n)) : Prop :=
  (u ∈ code.tileFinset ∧ v = offered code hcode n hn e u) ∨
    CompletedChain code hcode n e u v

/-- Source artifacts preserve entries and decode their inventory source. -/
theorem source_entry_decode {e : Edge} {u : TileType 2 (GluePort code.Label)}
    {v : Payload (r5C n) (r5M n)} (hv : SourceWord code hcode n hn e u v) :
    (∀ i, entry code hcode (ScaleR5.widths n).1 v i =
      entry code hcode (ScaleR5.widths n).1 (offered code hcode n hn e u) i) ∧
    decodePayload code hcode (ScaleR5.widths n).1 v = some u := by
  rcases hv with ⟨hu, rfl⟩ | hv
  · exact ⟨fun _ => rfl, R5WordCodec.decode_offered code hcode n hn hu e⟩
  · exact completed_entry_decode code hcode n hn hv

end Tile.Section4.Round3.R5DeliverySource

#print axioms Tile.Section4.Round3.R5DeliverySource.completed_encodes
#print axioms Tile.Section4.Round3.R5DeliverySource.completed_entry_decode
#print axioms Tile.Section4.Round3.R5DeliverySource.source_entry_decode