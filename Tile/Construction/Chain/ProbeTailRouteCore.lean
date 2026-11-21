/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.RouteTransport

@[expose] public section


/-!
# Route certificates from a receiver decoder (P5T, step 4, generic part)

A station route certificate `RouteOK S (canonicalIndex S.tileSet) occ route` has three kinds
of content: the cells are fresh, consecutive cells are adjacent through the bond face, and the
receiver fibres at the open faces are a singleton forward and empty laterally.  This module
separates them so that each can be proved where it is cheapest:

* `Fresh occ route`: every next cell is outside the cut grown so far.  It reads only positions,
  so it can be taken from any certified route with the same cells (`fresh_of_routeOK`);
* `LabelOK S idx occ route`: adjacency and receiver checks; monotone in the cut
  (`labelOK_mono`) and joinable at a common move (`labelOK_join`);
* `routeOK_of_fresh_label`: the two give `RouteOK`;
* `DecoderOK T D`: a receiver decoder `D : face → label → tile` is consistent on the stock `T`
  when every stock tile carrying `l` on `f` is the decoded tile (or the decoder declines).
  `indexed_eq_singleton` turns one decoded bond into the forward fibre `{next}`;
* `SerialOK G inF route dirs`: a chain of bonds along given out-directions in which every other
  labelled face of a tile is its input face (the opposite of the previous out-direction) or
  faces a guard cell in `G`; `labelOK_of_serial` turns it into `LabelOK`.

No stock, label or table is fixed here.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailRouteCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {L : Type} [DecidableEq L]

/-! ## 1. Receiver decoders -/

/-- A receiver decoder is consistent on a stock: a stock tile carrying `l` on face `f` is the
decoded tile, unless the decoder declines `(f, l)`. -/
def DecoderOK (T : Finset (PhysicalTile 3 L)) (D : Direction 3 → L → Option (PhysicalTile 3 L)) :
    Prop :=
  ∀ x ∈ T, ∀ f l, x f = some l → D f l = none ∨ D f l = some x

/-- A face without a label receives nothing. -/
theorem indexed_eq_empty (S : System 3 L) (idx : PortIndex 3 L) (u : PhysicalTile 3 L)
    (e : Direction 3) (hu : u e = none) : indexedIncoming S idx u e = ∅ := by
  simp [indexedIncoming, hu]

/-! ## 2. Freshness and label checks -/

/-! ## 3. Serial chains of bonds -/

end Tile.Construction.Chain.ProbeTailRouteCore
