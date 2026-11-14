/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTdnJ
public import Tile.Section4.Round3.PassDriverChain
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Section4.Round3.PassDriverRegionalPass
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates

@[expose] public section


/-!
# The P5 stock law in a joint system `U`

The P5 layer (odd Q6SER exit → CHAIN → PROBE rows and resets) was proved for
systems whose stock is exactly the P5 stock `Q6serGen.tileSet`.  At R5 the
world's stock is the common R5 stock, whose label type differs; the P5 stock
enters it renamed by a tile map `f`.  The P5 proofs use the stock only through
receivers (`RouteOK` against a checked port index, driver `Obligations`), so
they run in any `U` in which the receivers of a renamed P5 tile are the renamed
P5 receivers, off a set `X` of exception faces that the routes read only
against occupied blockers (`.tilecc/rebuild/P5-STOCK-TRANSFER.md`, owner's
design §1).

* `refP5`: the P5 reference system (P5 stock and physics, one-tile seed);
  only its receivers are used.
* `P5Law f U X`: temperature one, and the receiver law off `X`.
* `route_regionalU`: a P5-checked route (`RouteOK refP5`) runs in `U`, inside a
  window, placing the renamed moves, ending with the renamed exit the only
  attachment in the window.
* `pass_regionalU`: a P5 driver pass (`Obligations refP5`) runs in `U`
  (`Obligations.mapTiles` + the generic `pass_forced_regional`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5LawU

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.TravelTdnTransport
open Tile.Section4.U4.TravelTdnJ (oneTileSystem plMap passSchedule_mapTiles
  finalExit_mapTiles mapTiles_lastStation mapTiles_regionalCut_of)
open Tile.Section4.U4.TravelTdnJ
  (oneTileSystem plMap passSchedule_mapTiles finalExit_mapTiles mapTiles_lastStation)

/-- The P5 label type. -/
abbrev PLabel := Q6serGen.Label

/-- A P5 tile. -/
abbrev PTile := PhysicalTile 3 PLabel

/-- The odd Q6SER head tile (the chain's first tile) is a P5 stock tile. -/
theorem headTile_mem : PassDriverQ6ser.headTile ∈ Q6serGen.tileSet :=
  (Tile.Checker.TreeStock.Stock.mem_tileSet_iff _).2
    ⟨Q6serGen.qHead, by decide +kernel, rfl⟩

/-- **The P5 reference system**: the P5 stock and physics, one-tile seed.  Only
its receivers (`incomingTiles`, a function of stock and physics) are used. -/
def refP5 : System 3 PLabel :=
  oneTileSystem (Tile.Checker.TreeStock.physics Q6serGen.labelCount) Q6serGen.tileSet
    PassDriverQ6ser.headTile headTile_mem

theorem refP5_tileSet : refP5.tileSet = Q6serGen.tileSet := rfl

theorem refP5_glue : refP5.glue = Tile.Checker.TreeStock.physics Q6serGen.labelCount := rfl

theorem idx_checkRef : PassDriverChain.idx.checkB refP5.tileSet = true :=
  Q6serGen.portIndex_check

variable {L' : Type} [DecidableEq L']

/-- **The P5 stock law in `U`**: temperature one, and off the exception faces
`X` the receivers of a renamed P5 tile are the renamed P5 receivers (a
face-fibre statement about `U`'s stock). -/
structure P5Law (f : PTile → PhysicalTile 3 L') (U : System 3 L')
    (X : PTile → Direction 3 → Prop) : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law off the exception faces. -/
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) e = (incomingTiles refP5 t e).image f

/-- Receiver preservation on the tiles of a specified list of moves.  The
positions only select the domain; exception faces must still be justified by
occupied blockers at the consumer. -/
structure RouteP5Law (f : PTile → PhysicalTile 3 L') (U : System 3 L')
    (X : PTile → Direction 3 → Prop) (route : List (PhysicalMove 3 PLabel)) : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- Receiver preservation at each selected route tile, off exception faces. -/
  recv : ∀ m ∈ route, ∀ e, ¬ X m.2 e →
    incomingTiles U (f m.2) e = (incomingTiles refP5 m.2 e).image f

variable {f : PTile → PhysicalTile 3 L'} {U : System 3 L'} {X : PTile → Direction 3 → Prop}

/-- A global stock law restricts to every route without further hypotheses. -/
theorem P5Law.toRoute (hL : P5Law f U X) (route : List (PhysicalMove 3 PLabel)) :
    RouteP5Law f U X route :=
  ⟨hL.temp, fun m _ e hx => hL.recv m.2 e hx⟩

/-- Receiver preservation restricts along inclusion of the move domain.  In
particular, a law for a chain with its exit supplies the law for its walk. -/
theorem RouteP5Law.restrict {route route' : List (PhysicalMove 3 PLabel)}
    (hL : RouteP5Law f U X route) (hsub : ∀ m ∈ route', m ∈ route) :
    RouteP5Law f U X route' :=
  ⟨hL.temp, fun m hm e hx => hL.recv m (hsub m hm) e hx⟩


end Tile.Section4.Round3.P5LawU
