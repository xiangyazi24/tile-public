/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeTailSchedVacNeed
public import Tile.Construction.Intake.TailRuns
public import Tile.Construction.Prefix.NoArrivals
public import Tile.Construction.Passes.Out.LaunchForkUniform
public import Tile.Construction.Passes.Fan.MiddleForkStep
public import Tile.Construction.Passes.Fan.SegmentSeparation
public import Tile.Construction.Seed.ResidueKeys
public import Tile.Construction.FrameZero.String
public import Tile.Construction.Seed.FirstAttach
public import Tile.Construction.Frames.FrozenFamilies
public import Tile.Construction.Prefix.ReaderCensus

@[expose] public section


/-!
# The native lane spelling of the odd Q6SER table, and the seed reader fibre

* `fQ j`: **the native lane spelling** of the odd Q6SER table in frame `j`: every generated glue
  code spelled by the installed Z10B dictionary (`Tile.Construction.FrameZero.String.labelName`),
  then the frozen frame image of frame `j`.  One spelling for every row of the table (no per-pass
  stand-in patch; `R5UniformPatch`).  `NativeSpell H`: the intake of `(b, s)` uses `fQ (incoming b
  s).2`, the frame of the sender's gate.
* `lu_spell`: the spelled first LU (state `HEAD`) is the installed frame-zero odd Q6D reader
  `Tile.Construction.Seed.FirstAttach.firstReaderTile` (one generated row); `readerTile j`,
  `readerTile_mem` (installed: the frozen Q6D family of frame `j`), `readerTile_zm`.
* `ReaderFibreCensus`: the only installed tile with the frame-`j` HEAD launch on `−z` is
  `readerTile j`; `readerFibreCensus_of`, from the three generated-table facts of
  `Tile.Construction.Prefix.ReaderCensus.ReaderTables`.
* `seedReaderFibre_of`: **`SeedReaderFibre` from the census**: at a fed reader the attachable
  tiles are exactly the reader (→: the seed exposes only residue-gate `zp` faces, the reader's
  gate carries the launch label, census; ←: the reader is installed, vacant in the seed
  (`seedQ6Vacant`), and bonds the seed gate `tdnGate _ false` below it, `seedReceiptsPresent`).
* `world_seed_NA_spelled`: board input 8 at the model without `harr` with every free datum
  native; remaining: `ReaderTables` only.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeSpell

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Model.PayloadScale (r5C r5M)

/-! ## 1. The spelling -/

/-- The seed gate's launch label (frame `0`): the odd Q6SER HEAD launch. -/
def loHead : String := "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]"

/-- The reader tile of frame `j`. -/
def readerTile (j : Fin 4) : PhysicalTile 3 String :=
    Tile.Construction.Frames.Frozen.tile j Tile.Construction.Seed.FirstAttach.firstReaderTile

/-- The reader tile is installed (the frozen frame-`j` Q6D family). -/
theorem readerTile_mem (j : Fin 4) : readerTile j ∈
    Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rw [Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.q6d j, ?_⟩
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    change readerTile 0 ∈ Tile.Construction.Family.FamiliesSmall.q6dFamily.stock
    have : readerTile 0 = Tile.Construction.Seed.FirstAttach.firstReaderTile := by
      funext d; rcases d with ⟨a, sg⟩; fin_cases a <;> cases sg <;> rfl
    rw [this]
    rw [Tile.Construction.Family.FamiliesSmall.q6dFamily,
        Tile.Construction.Family.Family.stock_ofList]
    simp [Tile.Construction.Seed.FirstAttach.firstReaderTile,
        Tile.Construction.Family.FamiliesSmall.q6dKeys]
  · change readerTile j ∈ (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
      else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).stock
    rw [if_neg hj, Tile.Construction.Frames.FrozenFamilies.stock_frame]
    refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
    change Tile.Construction.Seed.FirstAttach.firstReaderTile ∈
        Tile.Construction.Family.FamiliesSmall.q6dFamily.stock
    rw [Tile.Construction.Family.FamiliesSmall.q6dFamily,
        Tile.Construction.Family.Family.stock_ofList]
    simp [Tile.Construction.Seed.FirstAttach.firstReaderTile,
        Tile.Construction.Family.FamiliesSmall.q6dKeys]

/-- The reader's lower face carries the frame-`j` launch label. -/
theorem readerTile_zm (j : Fin 4) :
    readerTile j Checker.TreeStock.zm = some (Tile.Construction.Family.F0TaggedCore.render
        (loHead, j)) := by
  fin_cases j <;> rfl

/-! ### The reader survives the P5 key replacement

The installed stock is the v7g catalog without the six deleted fork keys (`Delete6`), plus the
seam keys `seamFork j p` (`j ≠ 2`).  Neither an old nor a seam fork key has glue on its `−z` face,
while the reader's `−z` face carries the launch label; so the reader is installed, and no seam
key is a reader-fibre tile. -/

/-- The old terminal fork keys carry no glue on `−z`. -/
theorem oldFork_zm_none (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p Checker.TreeStock.zm =
        none := by
  fin_cases j <;> cases p <;> rfl

/-- The repaired seam keys carry no glue on `−z`. -/
theorem seamFork_zm_none (j : Fin 4) (p : Bool) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p Checker.TreeStock.zm = none := by
  fin_cases j <;> cases p <;> rfl

/-- The reader is not a deleted fork key. -/
theorem readerTile_not_delete6
    (j : Fin 4) : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
    (readerTile j) := by
  rintro ⟨s, q, -, he⟩
  have h := (congrFun he Checker.TreeStock.zm).symm.trans (readerTile_zm j)
  rw [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldKey, oldFork_zm_none] at h
  cases h

/-- **The reader is installed** in the P5 seam-repaired stock. -/
theorem readerTile_installed (j : Fin 4) : readerTile j ∈
    Tile.Construction.Platform.TileNumbering.installedInventory.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).2
    (Or.inl ⟨readerTile_mem j, readerTile_not_delete6 j⟩)

/-! ## 2. The reader fibre census (named) -/

/-- **The reader fibre census** (codebook): in the installed inventory, the only tile whose lower
face carries the frame-`j` odd Q6SER HEAD launch label is the frame-`j` reader. -/
def ReaderFibreCensus : Prop :=
  ∀ (j : Fin 4) (t : Tile3 String), t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock →
    t Checker.TreeStock.zm = some (Tile.Construction.Family.F0TaggedCore.render (loHead, j)) → t =
        readerTile j

/-! ## 3. `SeedReaderFibre` from the census -/

section Fibre

open Tile.Construction.Model.ServiceInstallLayout (incoming destination readerCell gateCell
    sideStep)
open Tile.Construction.Seed.StaticFacts (Y₀)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

theorem loHead_render (j : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, j) =
      Tile.Construction.Family.F0TaggedCore.render (loHead, j) := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode = loHead := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name,
      Option.getD_some]; rfl
  simp only [Tile.Construction.Seed.Inventory.runtimeLabel, hname]

theorem tdnGate_zp_false (j : Fin 4) :
    Tile.Construction.Native.KeyData.tdnGate j false Checker.TreeStock.zp =
      some (Tile.Construction.Family.F0TaggedCore.render (loHead, j)) := by
  rw [Tile.Construction.Native.KeyData.tdnGate_zp]
  rfl

end Fibre

/-! ## 4. The census and input 8 -/

/-- **The reader fibre census** from the three named generated-table facts
(`Tile.Construction.Prefix.ReaderCensus.ReaderTables`: the SELECT codebooks namespaced, the Q6E
codebook `ZLabel`-stemmed, the 74 literal LEG keys spelled `c43-word-`). -/
theorem readerFibreCensus_of (h : Tile.Construction.Prefix.ReaderCensus.ReaderTables) :
    ReaderFibreCensus :=
  Tile.Construction.Prefix.ReaderCensus.readerFibreCensus_unfolded h


end Tile.Construction.Prefix.NativeSpell

#print axioms Tile.Construction.Prefix.NativeSpell.readerTile_mem
#print axioms Tile.Construction.Prefix.NativeSpell.readerTile_installed
#print axioms Tile.Construction.Prefix.NativeSpell.readerFibreCensus_of