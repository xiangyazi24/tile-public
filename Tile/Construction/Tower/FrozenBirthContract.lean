/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Adm0

/-! The one-birth frozen-prefix contract of the constructive sender induction, the only open premise
of `relative_extension` on the route of `Tile.Construction.Return.RelativeExtension`.

`FrozenFiniteBirth code hcode hseed clean` says: for a source certificate on an
actual FINITE seed prefix `ps` and one more enabled placement `p`, there are
records on the prescribed appended history `ps ++ [p]` together with an
embedding of the given certificate whose rank map is the identity and which
copies every old source value literally. The roots of the new certificate are
the `CleanAndRootOwnership` projection (`packSource`). This is not
`BirthAuthentication`: the old records are kept, and only the new event's
records are chosen. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.FrozenBirthContract
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A source certificate from actual records on a history, with the roots
supplied by the envelope consequence `CleanAndRootOwnership`. -/
def packSource (clean : CleanAndRootOwnership code hcode hseed)
    {X : (simulator code hcode hseed).State} (H : SourceHistory code hcode hseed X)
    (raw : RawSkeleton H) (anc : AuthenticatedAncestry raw)
    (mat : SourceMaterial.AuthenticatedMaterials anc) :
    SourceCertificate code hcode hseed X :=
  ⟨H, raw, anc, mat, (clean X H raw anc mat).1⟩

/-- the source analysis §2.2, exactly: one actual attachment after a finite chosen prefix,
on its prescribed appended history, old sources copied literally, `rankMap = id`.
This is the export the constructive setting-B induction must provide. -/
def FrozenFiniteBirth (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (clean : CleanAndRootOwnership code hcode hseed) : Prop :=
  ∀ {G : (simulator code hcode hseed).State} (c : SourceCertificate code hcode hseed G)
    (ps : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState ps G)
    (_history_eq : c.history = SourceHistory.finite ps run)
    (p : (simulator code hcode hseed).Placement)
    (enabled : (simulator code hcode hseed).CanAttach G p.position p.tile),
    ∃ (raw : RawSkeleton (SourceHistory.finite (ps ++ [p])
        (System.PlacementRun.snoc (simulator code hcode hseed) run (placement := p) enabled rfl)))
      (anc : AuthenticatedAncestry raw)
      (mat : SourceMaterial.AuthenticatedMaterials anc),
      ∃ e : SourceEmbedding c (packSource clean _ raw anc mat),
        e.history.rankMap = id ∧
        ∀ old, (anc.registration (e.occurrence old)).source =
          (c.ancestry.registration old).source

end

#print axioms packSource
#print axioms FrozenFiniteBirth
#check @FrozenFiniteBirth

end Tile.Construction.Tower.FrozenBirthContract
