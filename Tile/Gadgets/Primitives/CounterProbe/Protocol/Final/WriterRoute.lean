/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.WriterGeometry
import Tile.Gadgets.SerialTile

/-!
# The writer route is walkable by two-port tiles

`WriterGeometry` gives the final-owned writer geometry: one route for every
finite controller state and input bit.  Before an inventory can be built along
that geometry there is a precondition to check — that a two-port tile is
*constructible* at each interior cell of every route.

A cell's tile arrives through the reverse of the step that reached it and leaves
by the next step.  `SerialPorts` requires those two directions to differ, and
they coincide exactly when the route immediately backtracks — when step `k` is
the reverse of step `k-1`.  So the precondition is that the route never
immediately reverses.

It never does, in any of the twelve controller/input programs, and that is
checked here rather than assumed.  The check is worth having as a theorem
because the route is assembled from several pieces whose lengths vary with the
controller mode and written bit; a future edit to any of them could introduce a
reversal, and this would catch it.

## What this does not say

Not that the route is self-avoiding — `WriterAtlas` proves that separately, and
much more strongly.  Only that consecutive steps never cancel, which is the
weakest fact a two-port tile needs and the one that had not been stated.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

/-- No step of a direction list is the reverse of the step before it. -/
def NoImmediateReversal (l : List (Tile.Geometry.Direction 3)) : Bool :=
  (List.zip l l.tail).all fun p => !(decide (p.2 = p.1.opposite))

/-- **The writer route never doubles back on itself in one step**, in any of the
twelve controller/input programs.  This is what makes a two-port tile
constructible at every interior cell: the arrival face and the departure face
are distinct, so `SerialPorts.dirs_ne` can be discharged. -/
theorem writer_noImmediateReversal :
    ∀ (ctl : PassCtl) (input : Bool),
      NoImmediateReversal (finalCtlWriterDirections ctl input) = true := by
  intro ctl input
  cases ctl with
  | scan seenOne => cases seenOne <;> cases input <;> decide
  | dec borrow seenOneOut =>
      cases borrow <;> cases seenOneOut <;> cases input <;> decide

/-- Every controller-labelled writer starts by moving east from the reader
elbow into its private route. -/
theorem finalCtlWriterDirections_head (ctl : PassCtl) (input : Bool) :
    (finalCtlWriterDirections ctl input).head? = some finalEast := by
  cases ctl with
  | scan seenOne => cases seenOne <;> cases input <;> decide
  | dec borrow seenOneOut =>
      cases borrow <;> cases seenOneOut <;> cases input <;> decide

/-- Every controller-labelled writer reaches its handoff through a final east
edge, so the endpoint tile may publish the next-hub glue on its east face. -/
theorem finalCtlWriterDirections_getLast (ctl : PassCtl) (input : Bool) :
    (finalCtlWriterDirections ctl input).getLast? = some finalEast := by
  cases ctl with
  | scan seenOne => cases seenOne <;> cases input <;> decide
  | dec borrow seenOneOut =>
      cases borrow <;> cases seenOneOut <;> cases input <;> decide

/-- The same fact in the form a tile constructor consumes: consecutive steps of
the route are never opposite. -/
theorem writer_consecutive_ne_opposite (ctl : PassCtl) (input : Bool)
    {a b : Tile.Geometry.Direction 3}
    (h : (a, b) ∈ List.zip (finalCtlWriterDirections ctl input)
      (finalCtlWriterDirections ctl input).tail) :
    b ≠ a.opposite := by
  have hall := writer_noImmediateReversal ctl input
  rw [NoImmediateReversal, List.all_eq_true] at hall
  have := hall (a, b) h
  simpa using this

/-- **So a two-port tile exists at every interior step of the route.**  Its
arrival face is the reverse of the step that reached the cell and its departure
face is the next step, and `SerialPorts` accepts them because they differ.

The glues are left abstract: this says the *shape* of a route tile is
constructible, which is the precondition, and does not choose the alphabet. -/
noncomputable def routeTilePorts {Label : Type*} (ctl : PassCtl)
    (input : Bool) {a b : Tile.Geometry.Direction 3}
    (h : (a, b) ∈ List.zip (finalCtlWriterDirections ctl input)
      (finalCtlWriterDirections ctl input).tail)
    (inGlue outGlue : Label) : SerialPorts 3 Label where
  inDir := a.opposite
  outDir := b
  inGlue := inGlue
  outGlue := outGlue
  dirs_ne := by
    intro hcon
    exact writer_consecutive_ne_opposite ctl input h hcon.symm

/-- And its two declared faces are both visible, which is the property the
protocol's own face rows failed to have (`ERRATA` F2). -/
theorem routeTilePorts_faces {Label : Type*} [DecidableEq (Tile.Geometry.Direction 3)]
    (ctl : PassCtl) (input : Bool)
    {a b : Tile.Geometry.Direction 3}
    (h : (a, b) ∈ List.zip (finalCtlWriterDirections ctl input)
      (finalCtlWriterDirections ctl input).tail)
    (inGlue outGlue : Label) :
    (routeTilePorts ctl input h inGlue outGlue).tile a.opposite = some inGlue ∧
      (routeTilePorts ctl input h inGlue outGlue).tile b = some outGlue :=
  ⟨SerialPorts.tile_inDir _, SerialPorts.tile_outDir _⟩

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
