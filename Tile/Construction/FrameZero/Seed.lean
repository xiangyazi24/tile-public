/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.LegSource
public import Tile.Construction.Prefix.DropSource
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
namespace Tile.Construction.FrameZero.Seed
open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Source support masks in `xm,xp,ym,yp,zm,zp` bit order. The singleton
`000010` is BLOCKER; the other shapes are SUPPORT_MASK placements. -/
def supportShapes : List Nat :=
  [2, 20, 25, 29, 36, 40, 45, 52, 53, 56, 57, 60]

/-- The LEG mask index stores its six-bit shape one below the natural mask. -/
def placedSupport (m : Fin 63) : Bool := supportShapes.contains (m.val + 1)

/-- Select only LEG support roles placed by the source seed. -/
def keepSupport : Tile.Construction.Labels.LegSource.Role → Bool
  | .support m => placedSupport m
  | _ => false

/-- The Z10B support family is a restriction of LEG's structural role list. -/
def legSupportFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList ((Tile.Construction.Labels.LegSource.roles.filter
      keepSupport).map
    Tile.Construction.Labels.LegSource.tile)

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source word controller roles through FINAL_COMPLETION. -/
def controllerRoles : List Tile.Construction.Labels.LegSource.Role :=
  [.root, .fork, .take false, .take true, .east false, .east true,
   .join false, .join true, .done false, .done true, .completion]

/-- Exact structural controller family, with no unrestricted support masks. -/
def controllerFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList (controllerRoles.map
      Tile.Construction.Labels.LegSource.tile)

/-- After `b_seed` removes its future gate bond, GATE_PREDECESSOR retains
only the word predecessor port on `xm`. -/
def predecessorTile : PhysicalTile 3 String :=
  Tile.Construction.Family.FamiliesSmall.mk
      (some (Tile.Construction.Labels.LegSource.spell .predecessor))
    none none none none none

def predecessorFamily : Tile.Construction.Family.Family String :=
    Tile.Construction.Family.Family.ofList [predecessorTile]

/-- The private replay's root glue is DRP7-relabelled and then private-rekeyed
from the source's even DRP.c north port at level three. -/
def privateRootGlue : String :=
  "DRP7_Q6SER_PRIVATE:" ++
    Tile.Construction.Prefix.DropSource.prefixLabel "DRP7"
      (Tile.Construction.Prefix.DropSource.prefixLabel "DRP"
        (Tile.Construction.Prefix.DropSource.northPortSpell
          (.lo false .bad 3)))

/-- DRP7_Q6SER_ROOT carries the private launch only on `zp`. -/
def rootTile : PhysicalTile 3 String :=
  Tile.Construction.Family.FamiliesSmall.mk none none none none none (some privateRootGlue)

def rootFamily : Tile.Construction.Family.Family String :=
    Tile.Construction.Family.Family.ofList [rootTile]

/-- The complete source seed block: support, word control, gate predecessor,
and private DROP7 root. -/
def family : Tile.Construction.Family.Family String :=
  ((legSupportFamily.union controllerFamily).union predecessorFamily).union rootFamily

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

#print axioms mem_support_stock
#print axioms mem_predecessor_stock
#print axioms mem_root_stock
#print axioms family_stock
end Tile.Construction.FrameZero.Seed
