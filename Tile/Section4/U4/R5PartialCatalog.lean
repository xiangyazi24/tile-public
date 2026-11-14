/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Q6EvenLabelData
public import Tile.Section4.U4.R5FamilyId
public import Tile.Section4.U4.Race55SourcePorts
public import Tile.Section4.U4.FrozenBgateFrames
public import Tile.Section4.U4.FrozenBgateSideFrames
public import Tile.Section4.U4.CDprimeString
public import Tile.Section4.U4.FanString
public import Tile.Section4.U4.FupString
public import Tile.Section4.U4.DRPString
public import Tile.Section4.U4.FrozenFrameFamilies
public import Tile.Section4.U4.FamilySelect
public import Tile.Section4.U4.FamilyOriginE
public import Tile.Section4.U4.FamilySeedV7g
public import Tile.Section4.U4.ReturnSideStructural
public import Tile.Section4.U4.FamilyF0Structural
public import Tile.Section4.U4.R5Q6Lo3Q6EStructural
public import Tile.Section4.U4.Z10BString
public import Tile.Section4.U4.Z10BStructuralBase
public import Tile.Section4.Round3.Q6StructuralOddFamily

@[expose] public section


/-! A catalog of the currently installed v7g `Family String` values.  Missing
families stay `none`; the induced inventory ranges only over installed IDs. -/

set_option autoImplicit false

namespace Tile.Section4.U4.R5Inventory

/-- Every physical Z10B frame is the frozen-frame action on the source-role
family. Source census equality is external evidence for the catalog repoint. -/
def z10bFamily (j : Fin 4) : Family String :=
  FrozenFrames.family j Z10BStructural.base

/-- The installed family exposes its structural source in every frame. -/
@[simp] theorem z10bFamily_eq_structural (j : Fin 4) :
    z10bFamily j = FrozenFrames.family j Z10BStructural.base := rfl

@[simp] theorem z10bFamily_zero :
    z10bFamily (0 : Fin 4) = FrozenFrames.family 0 Z10BStructural.base := by
  simp [z10bFamily]

@[simp] theorem z10bFamily_zero_stock :
    (z10bFamily (0 : Fin 4)).stock = Z10BStructural.base.stock := by
  rw [z10bFamily_zero, FrozenFrames.stock_family_zero]

/-- The odd-station source is a component of installed frame-zero Z10B. -/
theorem odd_stock_subset_z10b_zero
    {tile : Tile.ATAM.TileType 3 (Tile.ATAM.GluePort String)}
    (ht : tile ∈ Tile.Section4.Round3.Q6StructuralOddFamily.stringFamily.stock) :
    tile ∈ (z10bFamily 0).stock := by
  rw [z10bFamily_zero_stock]
  exact (Z10BStructural.mem_base_stock tile).2
    (Or.inr (Or.inr ((Z10BStructuralCore.mem_core_stock tile).2 (Or.inl ht))))

#print axioms z10bFamily_eq_structural
#print axioms z10bFamily_zero_stock
#print axioms odd_stock_subset_z10b_zero

structure PartialCatalog where
  family? : Fam → Option (Family String)

def PartialCatalog.Installed (C : PartialCatalog) : Type :=
  {f : Fam // (C.family? f).isSome}

instance (C : PartialCatalog) : DecidablePred (fun f : Fam => (C.family? f).isSome) :=
  fun f => by
    cases h : C.family? f with
    | none => exact isFalse (by simp [h])
    | some _ => exact isTrue (by simp [h])

instance (C : PartialCatalog) : Fintype C.Installed := by
  unfold PartialCatalog.Installed
  infer_instance

def PartialCatalog.inventory (C : PartialCatalog) : Inventory String where
  Fam := C.Installed
  family f := (C.family? f.1).get f.2

/-- This condition is required before the semantic ID type can index a full
inventory.  It is not established for `partialCatalog` below. -/
def PartialCatalog.Complete (C : PartialCatalog) : Prop :=
  ∀ f, (C.family? f).isSome

def PartialCatalog.family (C : PartialCatalog) (h : C.Complete)
    (f : Fam) : Family String :=
  (C.family? f).get (h f)

def PartialCatalog.finalInventory (C : PartialCatalog) (h : C.Complete) :
    Inventory String where
  Fam := Fam
  family := C.family h

/-- The currently installed source values in the v7g census. -/
def partialCatalog : PartialCatalog where
  family?
    | .bgate j => some (if j.val = 0 then FamiliesSmall.bgateFamily
                         else FrozenBgateFrames.family j)
    | .bgateSide s j => some (FrozenBgateSideFrames.family s j)
    | .cbp s => some (FamilySelect.physicalFamily s)
    | .cdprime j => some (CDprimeString.family j)
    | .drp j => some (DRPString.frame j)
    | .f j => some (FamilyF0Structural.family j)
    | .fan s => some (FanString.family s)
    | .fup s => some (FupString.family s)
    | .leg j => some (if j.val = 0 then FamiliesSmall.legFamily
                       else FrozenFrameFamilies.frame .leg j)
    | .originGate j => some (FamilyOriginE.gate j)
    | .originProbeRace j => some (FamilyOriginE.probeRace j)
    | .originRetCd j => some (FamilyOriginE.retCd j)
    | .originSeal j => some (FamilyOriginE.sealFamily j)
    | .q6d j => some (if j.val = 0 then FamiliesSmall.q6dFamily
                       else FrozenFrameFamilies.frame .q6d j)
    | .q6e j => some (R5Q6Lo3Q6EStructural.sourceFamily j)
    | .q6eStitch j => some (if j.val = 0 then Tile.Section4.Round3.Q6StructuralStitch.family
                             else FrozenFrameFamilies.frame .q6estitch j)
    | .race55 j => some (if j.val = 0 then Race55Source.stringFamily
                           else FrozenFrames.family j Race55Source.stringFamily)
    | .ret j => some (ReturnSideStructural.retFamily j)
    | .retSide s j => some (ReturnSideStructural.sideFamily (ReturnSideStructural.sideOfId s) j)
    | .seed => some FamilySeedV7g.seedFamily
    | .z10b j => some (z10bFamily j)

def installedInventory : Inventory String := partialCatalog.inventory

/-- Every semantic v7g family now has a concrete family value. -/
theorem partialCatalog_complete : partialCatalog.Complete := by
  intro f
  cases f <;> simp [partialCatalog]

/-- The complete 101-family v7g inventory. -/
def r5Inventory : Inventory String :=
  partialCatalog.finalInventory partialCatalog_complete

#print axioms partialCatalog_complete

end Tile.Section4.U4.R5Inventory
