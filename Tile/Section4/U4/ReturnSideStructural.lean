/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.ReturnStructural
public import Tile.Section4.U4.FrozenFrames

@[expose] public section


/-!
Source RET side images. Every side is produced directly from the repaired
frame-zero return roles; the side tag changes before the physical side turn.
The outer frozen frame is then applied directly to that side base.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.ReturnSideStructural

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.Round3

def sideLabel (s : Fin 4) (g : String) : String :=
  g.replace "#side0" ("#side" ++ toString s.val)

def sideTile (s : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => (t ((FrameAction.dirPerm (QT.rhoPow s.val)).symm d)).map (sideLabel s)

def sideBase (s : Fin 4) : Family String :=
  ReturnStructural.repair194.map (sideTile s)

def retFamily (j : Fin 4) : Family String :=
  FrozenFrames.family j ReturnStructural.base

def sideFamily (s j : Fin 4) : Family String :=
  FrozenFrames.family j (sideBase s)

def sideOfId (s : Fin 3) : Fin 4 := ⟨s.val + 1, by omega⟩

private theorem sideBase_stock (s : Fin 4) :
    (sideBase s).stock = ReturnStructural.repair194.stock.image (sideTile s) := by
  exact Family.stock_map _ _

private theorem retFamily_stock (j : Fin 4) :
    (retFamily j).stock = ReturnStructural.base.stock.image (FrozenFrames.tile j) := by
  exact FrozenFrames.stock_family j ReturnStructural.base

private theorem sideFamily_stock (s j : Fin 4) :
    (sideFamily s j).stock =
      (ReturnStructural.repair194.stock.image (sideTile s)).image
        (FrozenFrames.tile j) := by
  rw [sideFamily, FrozenFrames.stock_family, sideBase_stock]

theorem sideFamily_mem_iff (s j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sideFamily s j).stock ↔
      ∃ u ∈ ReturnStructural.repair194.stock,
        FrozenFrames.tile j (sideTile s u) = t := by
  rw [sideFamily_stock]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨sideTile s u, ⟨u, hu, rfl⟩, rfl⟩

/-- The three image identities needed to transport the native RET and side
stocks. The public certificate has a small headline while its fields retain
the exact family equalities. -/
structure FrameStockCert : Prop where
  sideBase : ∀ s : Fin 4,
    (sideBase s).stock = ReturnStructural.repair194.stock.image (sideTile s)
  ret : ∀ j : Fin 4,
    (retFamily j).stock = ReturnStructural.base.stock.image (FrozenFrames.tile j)
  side : ∀ s j : Fin 4,
    (sideFamily s j).stock =
      (ReturnStructural.repair194.stock.image (sideTile s)).image (FrozenFrames.tile j)

theorem frameStockCert : FrameStockCert :=
  ⟨sideBase_stock, retFamily_stock, sideFamily_stock⟩

#print axioms frameStockCert
#print axioms sideFamily_mem_iff

end Tile.Section4.U4.ReturnSideStructural
