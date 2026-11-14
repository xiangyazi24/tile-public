/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Transport through the exact production aggregate repair function.
   SeamRepairLeaf preserves the selected production declarations verbatim. -/
module
public import Tile.Section4.U4.P5SeamCatalog

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.U4.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open P5ForkReplacementDesign P5SeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

/-- Physical deduplication is retained: pointwise fixed tiles give equality
of the actual Family stocks, not equality of role representations. -/
theorem stock_map_eq_of_fixed (F : Family String)
    (f : PhysicalTile 3 String → PhysicalTile 3 String)
    (hfix : ∀ t ∈ F.stock, f t = t) : (F.map f).stock = F.stock := by
  rw [Family.stock_map]
  ext t
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rw [hfix u hu]
    exact hu
  · intro ht
    exact Finset.mem_image.mpr ⟨t, ht, hfix t ht⟩

theorem fibre_map_eq_of_fixed (F : Family String)
    (f : PhysicalTile 3 String → PhysicalTile 3 String)
    (hfix : ∀ t ∈ F.stock, f t = t) (d : Direction 3) (g : GluePort String) :
    (F.map f).fibre d g = F.fibre d g := by
  unfold Family.fibre
  rw [stock_map_eq_of_fixed F f hfix]

/-- This form consumes actual source-family old-key separation. -/
theorem repaired_fibre_eq (F : Family String)
    (hne : ∀ t ∈ F.stock, ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p)
    (d : Direction 3) (g : GluePort String) :
    (F.map seamRepairAll).fibre d g = F.fibre d g :=
  fibre_map_eq_of_fixed F seamRepairAll
    (fun t ht => seamRepairAll_fixed_of_ne t (hne t ht)) d g

end Tile.Section4.U4.SeamRepairTransport

#print axioms Tile.Section4.U4.SeamRepairTransport.seamRepairAll_fixed_of_ne
#print axioms Tile.Section4.U4.SeamRepairTransport.stock_map_eq_of_fixed
#print axioms Tile.Section4.U4.SeamRepairTransport.fibre_map_eq_of_fixed
#print axioms Tile.Section4.U4.SeamRepairTransport.repaired_fibre_eq
