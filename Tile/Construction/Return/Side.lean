/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.SourceDecomposition
public import Tile.Construction.Frames.Frozen

@[expose] public section


/-!
Source RET side images. Every side is produced directly from the repaired
frame-zero return roles; the side tag changes before the physical side turn.
The outer frozen frame is then applied directly to that side base.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.Side

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def sideLabel (s : Fin 4) (g : String) : String :=
  g.replace "#side0" ("#side" ++ toString s.val)

def sideTile (s : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => (t ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow s.val)).symm d)).map (sideLabel s)

def sideBase (s : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Return.SourceDecomposition.repair194.map (sideTile s)

def retFamily (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j Tile.Construction.Return.SourceDecomposition.base

def sideFamily (s j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j (sideBase s)

def sideOfId (s : Fin 3) : Fin 4 := ⟨s.val + 1, by omega⟩

private theorem sideBase_stock (s : Fin 4) :
    (sideBase s).stock = Tile.Construction.Return.SourceDecomposition.repair194.stock.image
        (sideTile s) := by
  exact Tile.Construction.Family.Family.stock_map _ _

private theorem retFamily_stock (j : Fin 4) :
    (retFamily j).stock = Tile.Construction.Return.SourceDecomposition.base.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  exact Tile.Construction.Frames.Frozen.stock_family j
      Tile.Construction.Return.SourceDecomposition.base

private theorem sideFamily_stock (s j : Fin 4) :
    (sideFamily s j).stock =
      (Tile.Construction.Return.SourceDecomposition.repair194.stock.image (sideTile s)).image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [sideFamily, Tile.Construction.Frames.Frozen.stock_family, sideBase_stock]

theorem sideFamily_mem_iff (s j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sideFamily s j).stock ↔
      ∃ u ∈ Tile.Construction.Return.SourceDecomposition.repair194.stock,
        Tile.Construction.Frames.Frozen.tile j (sideTile s u) = t := by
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
    (sideBase s).stock = Tile.Construction.Return.SourceDecomposition.repair194.stock.image
        (sideTile s)
  ret : ∀ j : Fin 4,
    (retFamily j).stock = Tile.Construction.Return.SourceDecomposition.base.stock.image
        (Tile.Construction.Frames.Frozen.tile j)
  side : ∀ s j : Fin 4,
    (sideFamily s j).stock =
      (Tile.Construction.Return.SourceDecomposition.repair194.stock.image (sideTile s)).image
          (Tile.Construction.Frames.Frozen.tile j)

theorem frameStockCert : FrameStockCert :=
  ⟨sideBase_stock, retFamily_stock, sideFamily_stock⟩

#print axioms frameStockCert
#print axioms sideFamily_mem_iff

end Tile.Construction.Return.Side
