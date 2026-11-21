/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptSelectors
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.TailSelectorRoutes

/-!
# Complete selector-frame interface for the final return

A fixed finite alphabet cannot count any of the three width-dependent tracks
in the final counter.  The surrounding frame therefore preoccupies exactly
the premature receipt turns, sparse tail turns, and rail stops, while leaving
the three genuine endpoints and every dynamic corridor vacant.

This structure is the common boundary between route geometry and the later
writer/frame inventory.  It records occupancy and vacancy only; it does not
assign tile faces or infer an attachment schedule.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-- Complete occupancy and vacancy contract for one final return frame. -/
structure FinalReturnFrameInterface
    (frame : Set (Tile.Geometry.Position 3)) (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) : Prop where
  /-- Every premature phase-two receipt turn and the receipt's forward
  suppressor belong to the frame. -/
  receiptSelectors_present :
    ∀ p, p ∈ finalReceiptSelectorFootprint plane width → p ∈ frame
  /-- Every premature phase-zero tail turn and the tail's lane-one forward
  suppressor belong to the frame. -/
  tailSelectors_present :
    ∀ p, p ∈ finalSparseTailSelectorFootprint mode plane width → p ∈ frame
  /-- Every ordinary phase-one rail stop suppressor belongs to the frame. -/
  railSelectors_present :
    ∀ p, p ∈ finalTypedRailSelectorFootprint plane width → p ∈ frame
  /-- The genuine phase-two receipt turn remains open. -/
  receipt_endpoint_clear :
    finalReceiptTurnCell plane (finalReceiptEndpointIndex width) ∉ frame
  /-- The dynamic receipt corridor is initially vacant. -/
  receipt_clear : ∀ p, p ∈ finalReceiptPath plane width → p ∉ frame
  /-- The dynamic rail track is initially vacant. -/
  rail_clear : ∀ p, p ∈ finalTypedRailPath plane width → p ∉ frame
  /-- The genuine phase-one rail stop remains open. -/
  rail_endpoint_clear : finalTypedRailTerminus plane width ∉ frame
  /-- The endpoint-to-hub return corridor is initially vacant. -/
  return_clear : ∀ p, p ∈ finalTypedReturnPath plane width → p ∉ frame

/-- The complete interface specializes to the sparse tail-selector occupancy
required by the final tail. -/
theorem FinalReturnFrameInterface.sparseTailSelector_mem
    {frame : Set (Tile.Geometry.Position 3)} {mode : FinalTailMode}
    {plane : ℤ} {width : ℕ}
    (interface : FinalReturnFrameInterface frame mode plane width)
    {selector : Tile.Geometry.Position 3}
    (hselector : selector ∈ finalSparseTailSelectorFootprint mode plane width) :
    selector ∈ frame :=
  interface.tailSelectors_present selector hselector

/-- The complete interface specializes to the receipt-selector occupancy
required by the period-twenty eastward transit. -/
theorem FinalReturnFrameInterface.receiptSelector_mem
    {frame : Set (Tile.Geometry.Position 3)} {mode : FinalTailMode}
    {plane : ℤ} {width : ℕ}
    (interface : FinalReturnFrameInterface frame mode plane width)
    {selector : Tile.Geometry.Position 3}
    (hselector : selector ∈ finalReceiptSelectorFootprint plane width) :
    selector ∈ frame :=
  interface.receiptSelectors_present selector hselector

/-- The complete interface specializes to the rail-selector occupancy
required by the period-twenty westward rail. -/
theorem FinalReturnFrameInterface.railSelector_mem
    {frame : Set (Tile.Geometry.Position 3)} {mode : FinalTailMode}
    {plane : ℤ} {width : ℕ}
    (interface : FinalReturnFrameInterface frame mode plane width)
    {selector : Tile.Geometry.Position 3}
    (hselector : selector ∈ finalTypedRailSelectorFootprint plane width) :
    selector ∈ frame :=
  interface.railSelectors_present selector hselector

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
