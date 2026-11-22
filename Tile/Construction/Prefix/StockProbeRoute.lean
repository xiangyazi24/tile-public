/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StockProbeReceiver
public import Tile.Construction.Probe.StationFaces
public import Tile.Construction.Probe.StationChain

@[expose] public section

/-!
# Station routes of PROBE6 rows in the Q6SER / PROBE6 stock

A numeric station route (`TreeStock.Stock.rawRouteCheck`) is a list of cells with stock row
numbers. For a route through PROBE6 rows this module reduces the check to facts about the typed
rows, with no stock row, bucket or table evaluated:

* the receiver backend of the generated stock (`bucketAt_rule`, `stock_receiver_exact`, ...):
  a bucket is the sorted list of the rule's owners (`Tile.Construction.Prefix.Stock.ownersN`);
* `receiver_forward`: a bond from row `r` to row `r'` through face `o`, with `o.opposite` the
  receiving face of the bond label, has the single receiver `r'`, given the admission of both
  rows in the layout (`Admitted`), the pinned code of the label and the absence of the label from
  the tail; the other owners are excluded by
  `Tile.Construction.Prefix.StockProbeReceiver.owner_prIdx`;
* `receiver_tail`: the same for a bond into a tail row;
* `rawRouteCheck_of_steps`: the numeric check from its steps (`Steps`);
* `rows_steps`: the steps of a chain of typed rows (`RLink`), by induction along the chain with
  the invariant that every receiving face of the current tile faces an occupied cell. The face
  law of the typed station tiles (`Tile.Construction.Probe.StationFaces.Spec2`) makes every bond
  face an output received on the opposite face, and the face count
  (`Tile.Construction.Prefix.StockProbeReceiver.Two`) leaves no other sending face, except at the
  two wide rows, whose third face is given.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbeRoute

open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Stock
open Tile.Construction.Prefix.StockProbe (Row tile)
open Tile.Construction.Prefix.ProbeReader (Label)
open Tile.Construction.Probe.TailRouteProbeDecoder (rface rcv D)
open Tile.Construction.Probe.StationFaces (Spec2 Out IsRS D_some rs_not_decoded)
open Tile.Construction.Prefix.StockProbeReceiver (keyOf)

/-! ## 1. The receiver backend of the generated stock -/

/-! ## 2. PROBE6 rows in the stock -/

/-- A row admitted by the layout: its row number is in the PROBE6 range and the layout reads the
row back. -/
def Admitted (r : Row) : Prop := prIdx r < nP ∧ prAt (prIdx r) = some r

/-- The stock row number of a PROBE6 row. -/
def num (r : Row) : Nat := prIdx r + nQ

/-! ## 3. The numeric route check from its steps -/

/-! ## 4. Routes through PROBE6 rows -/

/-- A row has at most one sending face (a labelled face that is not the receiving face of its
label) whose neighbour is outside `occ0`. -/
def OneSend (occ0 : List (Position 3)) (m : Position 3 × Row) : Prop :=
  ∀ e e' l l', tile m.2 e = some l → tile m.2 e' = some l' → rface l ≠ e → rface l' ≠ e' →
    nbr m.1 e ∉ occ0 → nbr m.1 e' ∉ occ0 → e = e'

/-- The facts of a row of a station route that the step needs: the face law of its tile, its
admission, the pinned codes of the labels it sends, and its sending faces. -/
structure RowFacts (occ0 : List (Position 3)) (m : Position 3 × Row) : Prop where
  spec : Spec2 (tile m.2)
  admitted : Admitted m.2
  pinned : ∀ e l, tile m.2 e = some l → rface l ≠ e → (pinCode (.pr l)).isSome = true
  send : OneSend occ0 m

end Tile.Construction.Prefix.StockProbeRoute
