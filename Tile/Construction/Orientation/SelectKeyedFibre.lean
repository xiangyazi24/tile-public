/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.SpellInjProved
import Tile.Construction.Family.CodebookPremisesProved

/-!
# Face-sensitive provenance of installed even SELECT receivers

This refines the existing Tile.Construction.Select.Fibres classifier, retaining the actual
keyed Index, source face and full physical tile equality. The source family
unions, spelling and frame are the installed definitions. No source stock,
option table or spelling table is evaluated.

actual_receiver_fibre discharges the existing census and codebook facts.
Its conclusion still has even, odd, keyed and foreign alternatives. This
module alone does not claim head-output closure or PaperStatic.Valid.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectSpelling (spell)
open Tile.Construction.Select.Select (Label PTile)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Select.Fibres
open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp render_eq liftTile_comp DigitBF
    cbp_face_class)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows

/-- The actual keyed supplement renderer, with the installed CBP frame. -/
def renderKeyed (k : Fin 4) (idx : Tile.Construction.Family.SelectKeyedRoute.Index) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
    (Tile.Construction.Family.SelectKeyedRoute.sourceTile k idx)

/-- Every retained keyed constructor is an actual installed owning-family
member. This follows from the family constructors rather than enumeration. -/
theorem keyed_owning (k : Fin 4) (idx : Tile.Construction.Family.SelectKeyedRoute.Index) :
    renderKeyed k idx ∈ (Tile.Construction.Family.Select.physicalFamily k).stock := by
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨Tile.Construction.Family.SelectKeyedRoute.sourceTile k idx, ?_, rfl⟩
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_right
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨idx, rfl⟩

end Tile.Construction.Orientation.SelectKeyedFibre

#print axioms Tile.Construction.Orientation.SelectKeyedFibre.keyed_owning
