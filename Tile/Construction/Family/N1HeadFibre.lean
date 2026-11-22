/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.ReaderCensus
import Tile.Construction.Family.CodebookPremisesProved
import Tile.Construction.Prefix.NativeSpell
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Orientation.CertSelNativeProved
import Tile.Construction.Intake.DispEnvTail
import Tile.Construction.FrameZero.ApexSeamCatalogProduction
import Tile.Construction.Native.DispData
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.TraceProved
import Tile.Construction.Labels.LegSource

set_option autoImplicit false

namespace Tile.Construction.Family.N1HeadFibre

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Tile3)
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- Every label of the LEG source grammar is spelled in the `c43-word-` namespace. -/
private theorem spell_prefix (l : Tile.Construction.Labels.LegSource.Label) :
    (Tile.Construction.Labels.LegSource.spell l).toList.take 9 = ("c43-word-" : String).toList := by
  cases l <;> (try (rename_i b; cases b)) <;> decide +kernel

/-- Same original LegKeysWord statement, from the LEG key constructors
(`Tile.Construction.Labels.LegSource.keys_eq`): every face of a key is a spelled source label. -/
theorem legKeysWord_native : Tile.Construction.Prefix.ReaderCensus.LegKeysWord := by
  intro t ht e l he
  rw [← Tile.Construction.Labels.LegSource.keys_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp
    (show t ∈ Tile.Construction.Labels.LegSource.roles.map Tile.Construction.Labels.LegSource.tile
        from ht)
  obtain ⟨g, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e l he
  exact spell_prefix g

/-- The three actual fields, without any carried generated-table premise. -/
theorem readerTables_native : Tile.Construction.Prefix.ReaderCensus.ReaderTables :=
  ⟨Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced,
   Tile.Construction.Family.CodebookPremisesProved.q6eCodebookZStem,
   legKeysWord_native⟩

/-- Original raw-inventory HEAD receiver uniqueness. -/
theorem head_raw_no_extra
    (j : Fin 4) (t : Tile3 String)
    (ht : t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (hf : t zm =
      some (Tile.Construction.Family.F0TaggedCore.render
          (Tile.Construction.Prefix.NativeSpell.loHead, j))) :
    t = Tile.Construction.Prefix.NativeSpell.readerTile j :=
  (Tile.Construction.Prefix.NativeSpell.readerFibreCensus_of readerTables_native) j t ht hf

/-- Original full repaired-inventory HEAD receiver uniqueness. -/
theorem head_installed_no_extra
    (j : Fin 4) (t : Tile3 String)
    (ht : t ∈ Tile.Construction.Platform.TileNumbering.installedInventory.stock)
    (hf : t zm =
      some (Tile.Construction.Family.F0TaggedCore.render
          (Tile.Construction.Prefix.NativeSpell.loHead, j))) :
    t = Tile.Construction.Prefix.NativeSpell.readerTile j := by
  have hstock : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := ht
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp hstock with
    ⟨hraw, _⟩ | ⟨k, par, _, heq⟩
  · exact head_raw_no_extra j t hraw hf
  · subst t
    rw [Tile.Construction.Prefix.NativeSpell.seamFork_zm_none] at hf
    cases hf

end Tile.Construction.Family.N1HeadFibre

#print axioms Tile.Construction.Family.N1HeadFibre.legKeysWord_native
#print axioms Tile.Construction.Family.N1HeadFibre.readerTables_native
#print axioms Tile.Construction.Family.N1HeadFibre.head_raw_no_extra
#print axioms Tile.Construction.Family.N1HeadFibre.head_installed_no_extra