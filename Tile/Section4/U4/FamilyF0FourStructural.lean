/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib
public import Tile.Section4.U4.FamilyF0TaggedCore
public import Tile.Section4.U4.FamilyF0DelayTagged
public import Tile.Section4.U4.TravelTrvR5Family
public import Tile.Section4.U4.LiftCopyR5Family
public import Tile.Section4.U4.TdmStructuralPassFamily

@[expose] public section


/-!
The four completed structural components of R5 F0 in one normalized frame
alphabet.  TDN is deliberately absent until its source-native physical
family and external 10,512-key equality are complete.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilyF0FourStructural

open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FamilyF0TaggedCore

def trvTagged : Family FGlue :=
  plainTagged Tile.Section4.U4.TravelTrvR5Family.trvFamily

def dlyTagged : Family FGlue :=
  Tile.Section4.U4.FamilyF0DelayTagged.dlyTagged

def lftTagged : Family FGlue :=
  plainTagged Tile.Section4.U4.LiftCopyR5Family.lftFamily

def tdmTagged : Family FGlue :=
  plainTagged Tile.Section4.U4.TdmStructuralPassFamily.componentFamily

/-- Structural F0 without the still-open TDN component. -/
def family : Family FGlue :=
  ((trvTagged.union dlyTagged).union lftTagged).union tdmTagged

theorem stock :
    family.stock =
      ((trvTagged.stock ∪ dlyTagged.stock) ∪ lftTagged.stock) ∪
        tdmTagged.stock := by
  simp [family, Family.stock_union]

theorem mem_stock_iff (t : PhysicalTile 3 FGlue) :
    t ∈ family.stock ↔
      t ∈ trvTagged.stock ∨ t ∈ dlyTagged.stock ∨
      t ∈ lftTagged.stock ∨ t ∈ tdmTagged.stock := by
  simp [stock]

#print axioms stock
#print axioms mem_stock_iff
end Tile.Section4.U4.FamilyF0FourStructural
