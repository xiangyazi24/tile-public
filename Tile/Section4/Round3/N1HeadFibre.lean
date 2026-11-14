/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5Q6ReaderCensus
import Tile.Section4.Round3.R5CodebookPremisesProved
import Tile.Section4.Round3.R5Q6NativeSpell
import Tile.Section4.Round3.P5ApexWriteSeparation
import Tile.Section4.Round3.R5CertSelNativeProved
import Tile.Section4.Round3.R5DispEnvTail
import Tile.Section4.U4.P5SeamCatalogR5
import Tile.Section4.Round3.R5NativeDispData
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false

namespace Tile.Section4.Round3.N1HeadFibre

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Tile3)
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm zp)
open Tile.Section4.U4

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

/-- Exactly the 74 literal LEG keys and their six faces, not the Q6 stock. -/
private theorem leg_keys_prefix_bool :
    FamiliesSmall.legKeys.all (fun t =>
      (Tile.Checker.FiniteSingletonTrace.directions 3).all (fun e =>
        match t e with
        | none => true
        | some l => decide
            (l.toList.take 9 = ("c43-word-" : String).toList))) = true := by
  decide +kernel

/-- Same original LegKeysWord statement; List.all replaces nonexistent Finset.all. -/
theorem legKeysWord_native : R5Q6ReaderCensus.LegKeysWord := by
  intro t ht e l he
  have hT := (List.all_eq_true.mp leg_keys_prefix_bool) t ht
  have hmem := Tile.Checker.FiniteSingletonTrace.mem_directions e
  have hE := (List.all_eq_true.mp hT) e hmem
  rw [he] at hE
  exact of_decide_eq_true hE

/-- The three actual fields, without any carried generated-table premise. -/
theorem readerTables_native : R5Q6ReaderCensus.ReaderTables :=
  ⟨R5CodebookPremisesProved.cbpCodebookNamespaced,
   R5CodebookPremisesProved.q6eCodebookZStem,
   legKeysWord_native⟩

/-- Original raw-inventory HEAD receiver uniqueness. -/
theorem head_raw_no_extra
    (j : Fin 4) (t : Tile3 String)
    (ht : t ∈ R5Inventory.r5Inventory.stock)
    (hf : t zm =
      some (FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j))) :
    t = R5Q6NativeSpell.readerTile j :=
  (R5Q6NativeSpell.readerFibreCensus_of readerTables_native) j t ht hf

/-- Original full repaired-inventory HEAD receiver uniqueness. -/
theorem head_installed_no_extra
    (j : Fin 4) (t : Tile3 String)
    (ht : t ∈ R5Platform.installedInventory.stock)
    (hf : t zm =
      some (FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j))) :
    t = R5Q6NativeSpell.readerTile j := by
  have hstock : t ∈ P5SeamRepair.r5InventorySeam.stock := ht
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff t).mp hstock with
    ⟨hraw, _⟩ | ⟨k, par, _, heq⟩
  · exact head_raw_no_extra j t hraw hf
  · subst t
    rw [R5Q6NativeSpell.seamFork_zm_none] at hf
    cases hf

end Tile.Section4.Round3.N1HeadFibre

#print axioms Tile.Section4.Round3.N1HeadFibre.legKeysWord_native
#print axioms Tile.Section4.Round3.N1HeadFibre.readerTables_native
#print axioms Tile.Section4.Round3.N1HeadFibre.head_raw_no_extra
#print axioms Tile.Section4.Round3.N1HeadFibre.head_installed_no_extra