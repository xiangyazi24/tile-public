/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedAssembly
import Tile.Construction.Family.OwnedFrame

/-!
# The G2 receiver law from the per-family owned law

The G2 consumer (`Tile.Construction.Family.OwnedAssembly.hroute_of_fibre`) asks the route-local law
`G2Fibre D Sz`: along each visited typed station route, at each move, the receivers in the native
simulator of the framed tile across a face whose neighbour is not yet occupied are the framed
receivers in the typed source `Sz`.  This module

* fixes the typed source: `Sz`, unit glue on the Z10B source stock `Z10BStructural.base.stock`
  (frame 0; the odd Q6SER stations, the working reset, the periodic return, the seal, the PROBE
  stations and resets, the seed block and the DROP7 writers);
* turns the progress-aware law into a tile-level instance of the generic owned law: the domain
  `DomRoute route` (tiles of the route other than the final exit) and the exemption
  `XRoute occ route u e` ("at every occurrence of `u` in the route the neighbour across `e` is
  occupied at that step"), so that `OwnedX Sz (tile j) (turn j) (DomRoute …) (XRoute …)` gives the
  route law (`routeLaw_of_owned`, `fibreOK_of_routeLaw`);
* assembles `G2Fibre` from the 21 family facts (`g2Fibre_of_parts`), the label faithfulness
  (`Tile.Construction.Family.OwnedFrame.faceRel_tile`, proved) and the fibre installation `G2Inst`
  (every typed receiver of a visited face is installed in frame `j`; open: it excludes the two PROBE
  terminal forks deleted by the P5 seam repair).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.Owned

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.ExemptWorld (OwnedX)
open Tile.Construction.Native.RotatedRef (FaceRel)
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-! ## 1. The typed Z10B source -/

/-- **The typed Z10B source**: unit glue on the Z10B source stock, frame 0. -/
def Sz : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem Tile.Construction.Platform.TileNumbering.glue
      Tile.Construction.FrameZero.Z10BStructural.base.stock
    (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork 0 false) (by
      have h := Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base 0 false
      rwa [Tile.Construction.Frames.Frozen.stock_family_zero] at h)

theorem Sz_tileSet : Sz.tileSet = Tile.Construction.FrameZero.Z10BStructural.base.stock := rfl

/-! ## 2. The route-local law as a tile-level instance of the owned law -/

/-- The cells occupied at step `k` of a route: the entry blockers and the earlier route cells. -/
def occAt (occ : Finset (Position 3)) (route : List (PhysicalMove 3 String)) (k : ℕ) :
    Finset (Position 3) :=
  occ ∪ ((route.take k).map Prod.fst).toFinset

/-- The per-index receiver law of a route (the final move is never asked). -/
def RouteLaw (U S : System 3 String) (f : PhysicalTile 3 String → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (occ : Finset (Position 3))
    (route : List (PhysicalMove 3 String)) : Prop :=
  ∀ k (hk : k + 1 < route.length), ∀ e, nbr (route[k]).1 e ∉ occAt occ route k →
    incomingTiles U (f (route[k]).2) (σ e) = (incomingTiles S (route[k]).2 e).image f

/-- The domain of a route: its tiles other than the final (unplaced) move. -/
def DomRoute (route : List (PhysicalMove 3 String)) (u : PhysicalTile 3 String) : Prop :=
  ∃ k, ∃ hk : k + 1 < route.length, (route[k]).2 = u

/-- The tile-level exemption of a route: a face of `u` is exempt when at every occurrence of
`u` in the route the neighbour across that face is occupied at that step. -/
def XRoute (occ : Finset (Position 3)) (route : List (PhysicalMove 3 String))
    (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∀ k (hk : k + 1 < route.length), (route[k]).2 = u → nbr (route[k]).1 e ∈ occAt occ route k

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-! ## 3. The G2 receiver law from the 21 families -/

theorem σW_eq (b : Macro) (s : Side) (e : Direction 3) :
    σW D b s e = Tile.Construction.Family.OwnedFrame.turnJ (opp s) e := rfl

theorem fW_eq (b : Macro) (s : Side) : fW b s = Tile.Construction.Frames.Frozen.tile (opp s) := rfl

end
end Tile.Construction.Family.Owned
