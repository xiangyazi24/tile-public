/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.LegStructuralSource
public import Tile.Section4.Round3.Q6StructuralDropSource
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap
import all Init.Core
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Decode
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice

@[expose] public section


/-!
Source roles for the Z10B frame-zero seed. The word controller comes from
`role_tiles`, while the support predicate records the support shapes actually
placed by `rcd_search.b_seed` for the delivered word. The predecessor's gate
bond is removed by `b_seed`; the private root is added by the DROP7 replay.
Positions and fixture row numbers play no part in these families.
-/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralSeed
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-- Source support masks in `xm,xp,ym,yp,zm,zp` bit order. The singleton
`000010` is BLOCKER; the other shapes are SUPPORT_MASK placements. -/
def supportShapes : List Nat :=
  [2, 20, 25, 29, 36, 40, 45, 52, 53, 56, 57, 60]

/-- The LEG mask index stores its six-bit shape one below the natural mask. -/
def placedSupport (m : Fin 63) : Bool := supportShapes.contains (m.val + 1)

/-- Turn a six-bit source shape into the corresponding LEG role. -/
def supportTile (shape : Nat) : PhysicalTile 3 String :=
  LegStructuralSource.tile (.support (Fin.ofNat 63 (shape - 1)))

/-- Restrict the structural LEG generator to the source's twelve support
roles, excluding its other 51 possible nonempty masks and all controllers. -/
def supportFamily : Family String :=
  Family.ofList (supportShapes.map supportTile)

/-- Exact role membership of the restricted source support stock. -/
theorem mem_shape_stock (t : PhysicalTile 3 String) :
    t ∈ supportFamily.stock ↔
      ∃ shape ∈ supportShapes, supportTile shape = t := by
  rw [supportFamily, Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map]

/-- Select only LEG support roles placed by the source seed. -/
def keepSupport : LegStructuralSource.Role → Bool
  | .support m => placedSupport m
  | _ => false

/-- The Z10B support family is a restriction of LEG's structural role list. -/
def legSupportFamily : Family String :=
  Family.ofList ((LegStructuralSource.roles.filter keepSupport).map
    LegStructuralSource.tile)

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ LegStructuralSource.roles,
        keepSupport r = true ∧ LegStructuralSource.tile r = t := by
  rw [legSupportFamily, Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The twelve shape roles are exactly the restriction of LEG's 63 support
roles selected by the source seed, at the level of physical stock. -/
theorem support_stock_eq_leg_restriction :
    supportFamily.stock = legSupportFamily.stock := by
  decide +kernel

/-- Every selected source role already belongs to LEG's structural stock. -/
theorem mem_leg_of_support_role (r : LegStructuralSource.Role)
    (hr : r ∈ LegStructuralSource.roles) (hk : keepSupport r = true) :
    LegStructuralSource.tile r ∈ FamiliesSmall.legFamily.stock := by
  rw [FamiliesSmall.legFamily, Family.stock_ofList]
  change LegStructuralSource.tile r ∈ FamiliesSmall.legKeys
  rw [← LegStructuralSource.keys_eq]
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

/-- The chosen support shapes come from LEG's source constructor grammar. -/
theorem support_subset_legFamily :
    legSupportFamily.stock ⊆ FamiliesSmall.legFamily.stock := by
  intro t ht
  obtain ⟨r, hr, hk, hrt⟩ := (mem_support_stock t).mp ht
  exact hrt ▸ mem_leg_of_support_role r hr hk

/-- The source word controller roles through FINAL_COMPLETION. -/
def controllerRoles : List LegStructuralSource.Role :=
  [.root, .fork, .take false, .take true, .east false, .east true,
   .join false, .join true, .done false, .done true, .completion]

/-- Exact structural controller family, with no unrestricted support masks. -/
def controllerFamily : Family String :=
  Family.ofList (controllerRoles.map LegStructuralSource.tile)

/-- After `b_seed` removes its future gate bond, GATE_PREDECESSOR retains
only the word predecessor port on `xm`. -/
def predecessorTile : PhysicalTile 3 String :=
  FamiliesSmall.mk (some (LegStructuralSource.spell .predecessor))
    none none none none none

def predecessorFamily : Family String := Family.ofList [predecessorTile]

/-- The private replay's root glue is DRP7-relabelled and then private-rekeyed
from the source's even DRP.c north port at level three. -/
def privateRootGlue : String :=
  "DRP7_Q6SER_PRIVATE:" ++
    Q6StructuralDropSource.prefixLabel "DRP7"
      (Q6StructuralDropSource.prefixLabel "DRP"
        (Q6StructuralDropSource.northPortSpell
          (.lo false .bad 3)))

/-- DRP7_Q6SER_ROOT carries the private launch only on `zp`. -/
def rootTile : PhysicalTile 3 String :=
  FamiliesSmall.mk none none none none none (some privateRootGlue)

def rootFamily : Family String := Family.ofList [rootTile]

/-- The complete source seed block: support, word control, gate predecessor,
and private DROP7 root. -/
def family : Family String :=
  ((legSupportFamily.union controllerFamily).union predecessorFamily).union rootFamily

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Family.stock_ofList]
  simp

theorem predecessor_stock_card : predecessorFamily.stock.card = 1 := by
  simp [predecessorFamily, Family.stock_ofList]

theorem root_stock_card : rootFamily.stock.card = 1 := by
  simp [rootFamily, Family.stock_ofList]

theorem support_stock_card : supportFamily.stock.card = 12 := by
  decide +kernel

/-- Diagnostic cardinality of the exact LEG role restriction. -/
theorem legSupport_stock_card : legSupportFamily.stock.card = 12 := by
  rw [← support_stock_eq_leg_restriction]
  exact support_stock_card

theorem controller_stock_card : controllerFamily.stock.card = 11 := by
  decide +kernel

theorem privateRootGlue_eq_source : privateRootGlue =
    "DRP7_Q6SER_PRIVATE:c43-r1-DRP7:DRP:north[north17[base,lo[e,e:kDRP.c,3]]]" := by
  decide +kernel

#print axioms mem_support_stock
#print axioms mem_predecessor_stock
#print axioms mem_root_stock
#print axioms predecessor_stock_card
#print axioms root_stock_card
#print axioms support_stock_card
#print axioms support_stock_eq_leg_restriction
#print axioms legSupport_stock_card
#print axioms mem_leg_of_support_role
#print axioms support_subset_legFamily
#print axioms family_stock
#print axioms controller_stock_card
#print axioms privateRootGlue_eq_source
end Tile.Section4.U4.Z10BStructuralSeed
