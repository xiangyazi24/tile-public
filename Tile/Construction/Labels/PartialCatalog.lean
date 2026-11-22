/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.EvenLabelData
public import Tile.Construction.Labels.Id
public import Tile.Construction.Race.Race55SourcePorts
public import Tile.Construction.Frames.FrozenBgate
public import Tile.Construction.Frames.FrozenBgateSides
public import Tile.Construction.Labels.CDprimeString
public import Tile.Construction.Passes.Fan.String
public import Tile.Construction.Passes.Fup.String
public import Tile.Construction.Labels.DRPString
public import Tile.Construction.Frames.FrozenFamilies
public import Tile.Construction.Family.Select
public import Tile.Construction.Family.OriginE
public import Tile.Construction.Family.SeedFrozenRoots
public import Tile.Construction.Return.Side
public import Tile.Construction.Family.F0
public import Tile.Construction.Prefix.Lo3PrefixEven
public import Tile.Construction.FrameZero.String
public import Tile.Construction.FrameZero.Base
public import Tile.Construction.Prefix.OddFamily

@[expose] public section


/-! A catalog of the currently installed v7g `Family String` values.  Missing
families stay `none`; the induced inventory ranges only over installed IDs. -/

set_option autoImplicit false

namespace Tile.Construction.Labels.Inventory

/-- Every physical Z10B frame is the frozen-frame action on the source-role
family. Source census equality is external evidence for the catalog repoint. -/
def z10bFamily (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Z10BStructural.base

/-- The installed family exposes its structural source in every frame. -/
@[simp] theorem z10bFamily_eq_structural (j : Fin 4) :
    z10bFamily j = Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Z10BStructural.base := rfl

@[simp] theorem z10bFamily_zero :
    z10bFamily (0 : Fin 4) = Tile.Construction.Frames.Frozen.family 0
        Tile.Construction.FrameZero.Z10BStructural.base := by
  simp [z10bFamily]

@[simp] theorem z10bFamily_zero_stock :
    (z10bFamily (0 : Fin 4)).stock = Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  rw [z10bFamily_zero, Tile.Construction.Frames.Frozen.stock_family_zero]

/-- The odd-station source is a component of installed frame-zero Z10B. -/
theorem odd_stock_subset_z10b_zero
    {tile : Tile.ATAM.TileType 3 (Tile.ATAM.GluePort String)}
    (ht : tile ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock) :
    tile ∈ (z10bFamily 0).stock := by
  rw [z10bFamily_zero_stock]
  exact (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock tile).2
    (Or.inr (Or.inr ((Tile.Construction.FrameZero.Core.mem_core_stock tile).2 (Or.inl ht))))

#print axioms z10bFamily_eq_structural
#print axioms z10bFamily_zero_stock
#print axioms odd_stock_subset_z10b_zero

structure PartialCatalog where
  family? : Fam → Option (Tile.Construction.Family.Family String)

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

/-- This condition is required before the semantic ID type can index a full
inventory.  It is not established for `partialCatalog` below. -/
def PartialCatalog.Complete (C : PartialCatalog) : Prop :=
  ∀ f, (C.family? f).isSome

def PartialCatalog.family (C : PartialCatalog) (h : C.Complete)
    (f : Fam) : Tile.Construction.Family.Family String :=
  (C.family? f).get (h f)

def PartialCatalog.finalInventory (C : PartialCatalog) (h : C.Complete) :
    Tile.Construction.Family.Inventory String where
  Fam := Fam
  family := C.family h

/-- The currently installed source values in the v7g census. -/
def partialCatalog : PartialCatalog where
  family?
    | .bgate j => some (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
                         else Tile.Construction.Frames.FrozenBgate.family j)
    | .bgateSide s j => some (Tile.Construction.Frames.FrozenBgateSides.family s j)
    | .cbp s => some (Tile.Construction.Family.Select.physicalFamily s)
    | .cdprime j => some (Tile.Construction.Labels.CDprimeString.family j)
    | .drp j => some (Tile.Construction.Labels.DRPString.frame j)
    | .f j => some (Tile.Construction.Family.F0.family j)
    | .fan s => some (Tile.Construction.Passes.Fan.String.family s)
    | .fup s => some (Tile.Construction.Passes.Fup.String.family s)
    | .leg j => some (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
                       else Tile.Construction.Frames.FrozenFamilies.frame .leg j)
    | .originGate j => some (Tile.Construction.Family.OriginE.gate j)
    | .originProbeRace j => some (Tile.Construction.Family.OriginE.probeRace j)
    | .originRetCd j => some (Tile.Construction.Family.OriginE.retCd j)
    | .originSeal j => some (Tile.Construction.Family.OriginE.sealFamily j)
    | .q6d j => some (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
                       else Tile.Construction.Frames.FrozenFamilies.frame .q6d j)
    | .q6e j => some (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j)
    | .q6eStitch j => some (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
                             else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j)
    | .race55 j => some (if j.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
                           else Tile.Construction.Frames.Frozen.family j
                                   Tile.Construction.Race.Race55Source.stringFamily)
    | .ret j => some (Tile.Construction.Return.Side.retFamily j)
    | .retSide s j => some (Tile.Construction.Return.Side.sideFamily
        (Tile.Construction.Return.Side.sideOfId s) j)
    | .seed => some Tile.Construction.Family.SeedFrozenRoots.seedFamily
    | .z10b j => some (z10bFamily j)

/-- Every semantic v7g family now has a concrete family value. -/
theorem partialCatalog_complete : partialCatalog.Complete := by
  intro f
  cases f <;> simp [partialCatalog]

/-- The complete 101-family v7g inventory. -/
def r5Inventory : Tile.Construction.Family.Inventory String :=
  partialCatalog.finalInventory partialCatalog_complete

#print axioms partialCatalog_complete

end Tile.Construction.Labels.Inventory
