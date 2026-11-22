/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.SelectClassifierSourceWrite
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-! Source-row coverage of the installed even and elbowed-odd SELECT leaves.
Stock membership follows constructors and images, without stock evaluation.
The q0 choice row supplies a concrete source-row witness in every leaf. -/
set_option autoImplicit false
namespace Tile.Construction.Native.SelectClassifier
open Tile.ATAM
open Tile.Construction.Select.Select
open Tile.Construction.Native.CommonSelectSourceDecoder

/-- Every valid read-zero row contributes its actual commit tile to the
corresponding source leaf, including the odd elbow transformation. -/
theorem commitTile_mem_source (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    commitTile d odd bp r ∈
      (if odd then (Tile.Construction.Family.Select.oddData d).elbow else
                      Tile.Construction.Family.Select.evenData d).stock := by
  cases odd with
  | false =>
    apply (Tile.Construction.Family.Select.evenData d).tile_mem_stock r hr
      (pos 0 (-1) 0, commitKind d false bp, Mode.choice)
    rw [hread,hwrite]
    exact List.mem_iff_getElem?.mpr ⟨8, even_commit_getElem d bp⟩
  | true =>
    apply (Tile.Construction.Family.Select.oddData d).elbow.tile_mem_stock r hr
      (pos 0 (-1) 0, commitKind d true bp, Mode.choice)
    rw [hread,hwrite]
    exact odd_commit_mem d bp

/-- The tagged actual commit lies in the CBP side family for every source row. -/
theorem commitTile_tagged_mem (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    GlueLift.liftTile (fun l => (odd,l)) (commitTile d odd bp r) ∈
        (Tile.Construction.Passes.Cbp.Elbow.cbp d).stock := by
  rw [Tile.Construction.Family.Select.cbp_data, Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
  have hm := commitTile_mem_source d odd bp r hr hread hwrite
  cases odd with
  | false => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)
  | true => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)

/-- Every valid source row renders into the exact installed physical SELECT
family. This proves family coverage before any write-bit decoding claim. -/
theorem renderedCommit_mem_physical (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    renderedCommit d odd bp r ∈ (Tile.Construction.Family.Select.physicalFamily d).stock := by
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
  change _ ∈ ((Tile.Construction.Family.Select.stationStringFamily d).union
    (Tile.Construction.Family.SelectKeyedRoute.stringFamily d)).stock
  rw [Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift]
  refine Finset.mem_image.mpr ⟨_, commitTile_tagged_mem d odd bp r hr hread hwrite, ?_⟩
  funext q
  simp only [GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- Row `8` of the side-`0` option table: the source state `q0` (state `4`) reading `0` has
the two options `(0, 1737)` and `(1, 1430)`. -/
private theorem base_q0_row : BF.optTable.getD 8 [] = [(false, 1737), (true, 1430)] := by
  rfl

end Tile.Construction.Native.SelectClassifier
#print axioms Tile.Construction.Native.SelectClassifier.commitTile_mem_source
#print axioms Tile.Construction.Native.SelectClassifier.renderedCommit_mem_physical
