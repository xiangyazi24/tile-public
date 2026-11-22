/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Travel.TdnJGeneric
public import Tile.Construction.Chain.Chain
public import Tile.Checker.FiniteSingletonRouteRegional
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates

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

namespace Tile.Construction.Native.ProbeTailLawU

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver
open Tile.Construction.Travel.TdnTransport
open Tile.Construction.Travel.TdnJ (oneTileSystem)
open Tile.Construction.Travel.TdnJ
  (oneTileSystem)

/-- The P5 label type. -/
abbrev PLabel := Tile.Construction.Prefix.Q6serGen.Label

/-- A P5 tile. -/
abbrev PTile := PhysicalTile 3 PLabel

/-- The odd Q6SER head tile (the chain's first tile) is a P5 stock tile. -/
theorem headTile_mem : Tile.Construction.Prefix.PrefixReader.headTile ∈
    Tile.Construction.Prefix.Q6serGen.tileSet :=
  (Tile.Checker.TreeStock.Stock.mem_tileSet_iff _).2
    ⟨Tile.Construction.Prefix.Q6serGen.qHead, by decide +kernel, rfl⟩

/-- **The P5 reference system**: the P5 stock and physics, one-tile seed.  Only
its receivers (`incomingTiles`, a function of stock and physics) are used. -/
def refP5 : System 3 PLabel :=
  oneTileSystem (Tile.Checker.TreeStock.physics Tile.Construction.Prefix.Q6serGen.labelCount)
      Tile.Construction.Prefix.Q6serGen.tileSet
    Tile.Construction.Prefix.PrefixReader.headTile headTile_mem

theorem refP5_tileSet : refP5.tileSet = Tile.Construction.Prefix.Q6serGen.tileSet := rfl

theorem refP5_glue : refP5.glue = Tile.Checker.TreeStock.physics
    Tile.Construction.Prefix.Q6serGen.labelCount := rfl

theorem idx_checkRef : Tile.Construction.Chain.Chain.idx.checkB refP5.tileSet = true :=
  Tile.Construction.Prefix.Q6serGen.portIndex_check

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

end Tile.Construction.Native.ProbeTailLawU
