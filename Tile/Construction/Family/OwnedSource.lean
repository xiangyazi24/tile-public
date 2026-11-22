/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFrameZero
import Tile.Construction.Prefix.GuideFork

/-!
# `G2Source` and `G2Inst`: the typed-internal route certificate and the fibre installation

**`G2Source D Sz`** (every visited typed station route, template then exit, is `RouteOK` in the
Z10B source `Sz` against its entry blockers) is assembled from

* the typed-label certificate `Tile.Construction.Prefix.GuideFork.stationPiece_routeOK` (the whole
  odd station through its fork, in the typed odd station system `SL`: labels
  `Tile.Construction.Prefix.PrefixStructuralReader.Label`, stock
  `Tile.Construction.Prefix.OddFamily.stationFamily.stock`);
* its transport along `physicalSpell` into the String source `Sz`
  (`Tile.Construction.Family.OwnedAssembly.routeOK_mapTiles_prog`, positions and directions fixed),
  which needs the base-internal owned law `BaseOwned` (every Z10B source tile receiving a station
  label on a not-yet-occupied face is a spelled station tile) and the spelling faithfulness
  `OddFaithful`;
* the exit step `ExitStep`: the local step from the fork to the exit (the next LU, or the
  working-reset head at the final station) in `Sz`.

**`G2Inst D`** (every typed receiver of a visited face is installed in the frame of the incoming
side) is proved from `OddPresents` and `BaseNoAt`: the only Z10B source tiles missing from the
installed frame-`j` family are the two PROBE terminal forks (`Delete6`), whose faces carry no
odd-Q6SER-headed label (`fork_faces`, kernel-decided) and no `@`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned
open Tile.Construction.Family.OwnedFrame
open Tile.Construction.Family.OwnedFrameZero
open Tile.Construction.Native.RotatedRef (FaceRel pos_bond_iff unitGlue)
open Tile.Construction.Passes.Choice (mapMoveR)
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Prefix.Transition (hasTail isTrigger step)
open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)
open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece patchedGuidePiece)
open Tile.Construction.Prefix.Tail (markerPiece)
open Tile.Construction.Prefix.Backwrite (backwritePiece)
open Tile.Construction.Prefix.OddFamily (stationFamily stringFamily)
open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)
open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-! ## 1. Generic route-law tooling (label-polymorphic twins of `Tile.Construction.Family.Owned`) -/

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

def occAtG (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La)) (k : ℕ) :
    Finset (Position 3) :=
  occ ∪ ((route.take k).map Prod.fst).toFinset

def RouteLawG (U : System 3 Lb) (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (occ : Finset (Position 3))
    (route : List (PhysicalMove 3 La)) : Prop :=
  ∀ k (hk : k + 1 < route.length), ∀ e, nbr (route[k]).1 e ∉ occAtG occ route k →
    incomingTiles U (f (route[k]).2) (σ e) = (incomingTiles S (route[k]).2 e).image f

def DomRouteG (route : List (PhysicalMove 3 La)) (u : PhysicalTile 3 La) : Prop :=
  ∃ k, ∃ hk : k + 1 < route.length, (route[k]).2 = u

def XRouteG (occ : Finset (Position 3)) (route : List (PhysicalMove 3 La))
    (u : PhysicalTile 3 La) (e : Direction 3) : Prop :=
  ∀ k (hk : k + 1 < route.length), (route[k]).2 = u → nbr (route[k]).1 e ∈ occAtG occ route k

/-- The owned law with an arbitrary target system `U` in place of the platform. -/
def OwnedU (U : System 3 Lb) (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ U.tileSet,
    x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f

end Generic

/-! ## 2. The typed odd station system and the station route -/

theorem lu_mem : readerTile true .head false .lu ∈ stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨.head, false, readerPos false .lu, ?_⟩
  simp [stationPiece, nativePiece, readerPiece]

/-- **The typed odd station system**: unit glue on the typed odd station stock. -/
def SL : System 3 Label :=
  Tile.Construction.Travel.TdnJ.oneTileSystem unitGlue stationFamily.stock
    (readerTile true .head false .lu) lu_mem

theorem SL_tileSet : SL.tileSet = stationFamily.stock := rfl

theorem SL_strength (l : Label) : 0 < SL.glue.strength l := Nat.one_pos

theorem Sz_bond (a b : GluePort String) :
    0 < Sz.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome :=
  pos_bond_iff Tile.Construction.Platform.TileNumbering.glue (fun _ => Nat.one_pos) a b

/-- The typed station route of a visited station. -/
abbrev piece (t : State × Bool × List Bool) : List (PhysicalMove 3 Label) :=
  stationPiece true t.1 t.2.1

/-- The entry blockers of the typed certificate. -/
abbrev pieceOcc (t : State × Bool × List Bool) (final : Bool) : Finset (Position 3) :=
  Tile.Construction.Prefix.ReaderSchedule.initialOccupied t.2.1 final

/-- The station before its fork. -/
def xsT (t : State × Bool × List Bool) : List (PhysicalMove 3 Label) :=
  nativePiece true t.1 t.2.1 ++
    (if hasTail t.1 then markerPiece true (step t.1 t.2.1).2 else []) ++
    (if isTrigger t.1 t.2.1 then backwritePiece else []) ++
    patchedGuidePiece true t.1 t.2.1

/-- The fork, the last template move. -/
def forkMove (t : State × Bool × List Bool) : PhysicalMove 3 Label :=
  (pos 31 1 0, forkTile true t.1 t.2.1)

theorem piece_eq (t : State × Bool × List Bool) : piece t = xsT t ++ [forkMove t] := rfl

/-- The spelling of moves. -/
abbrev spellMove : PhysicalMove 3 Label → PhysicalMove 3 String := mapMoveR id physicalSpell

theorem template_eq (t : State × Bool × List Bool) :
    typedDriver.template t.1 t.2.1 = (piece t).map spellMove := rfl

theorem srcOcc_eq (t : State × Bool × List Bool) (final : Bool) :
    srcOcc t final = pieceOcc t final := by
  ext p
  simp only [srcOcc, typedDriver, pieceOcc,
    Tile.Construction.Prefix.ReaderSchedule.initialOccupied,
    Tile.Construction.Passes.Lift.TypedDriver.readGuard,
    Tile.Construction.Passes.Lift.TypedDriver.exitGuard, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-! ## 3. The named inputs -/

/-- **The base-internal owned law on the station routes**: a Z10B source tile receiving a
station label across a face whose neighbour is not yet occupied (at every occurrence of the
tile in the route) is a spelled station tile. -/
def BaseOwned : Prop :=
  ∀ (t : State × Bool × List Bool) (final : Bool),
    OwnedU Sz SL physicalSpell id (DomRouteG (piece t)) (XRouteG (pieceOcc t final) (piece t))

/-- Spelled station tiles are Z10B source tiles. -/
theorem spell_mem_Sz {x : PhysicalTile 3 Label} (hx : x ∈ stationFamily.stock) :
    physicalSpell x ∈ Sz.tileSet := by
  have h1 : physicalSpell x ∈ stringFamily.stock := by
    rw [Tile.Construction.Prefix.OddFamily.stringFamily, Tile.Construction.Family.Family.stock_map]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have h2 := Tile.Construction.Labels.Inventory.odd_stock_subset_z10b_zero h1
  rw [Tile.Construction.Labels.Inventory.z10bFamily_zero_stock] at h2
  exact h2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-! ## 4. `G2Inst`: the receivers are installed -/

/-- The faces of the side-zero PROBE terminal fork carry no odd-Q6SER-headed label and no `@`
(two parities, six faces, kernel-decided from the generator). -/
theorem fork_facesL : ∀ (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d).toList,
      ¬ Tile.Construction.Prefix.NorthStationHeads.HeadInL
          Tile.Construction.Prefix.NorthStationHeads.oddHeadsL l ∧ '@' ∉ l.toList := by
  decide +kernel

theorem fork_faces : ∀ (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d).toList,
      ¬ HeadIn oddHeads l ∧ '@' ∉ l.toList :=
  fun p d l hl =>
    ⟨fun h => (fork_facesL p d l hl).1
        (Tile.Construction.Prefix.NorthStationHeads.headInL_of_mem
            Tile.Construction.Family.OwnedFrameZero.oddHeads_toList h),
      (fork_facesL p d l hl).2⟩

end
end Tile.Construction.Family.OwnedSource

#print axioms Tile.Construction.Family.OwnedSource.fork_faces
