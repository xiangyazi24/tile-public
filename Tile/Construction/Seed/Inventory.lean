/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Platform.TileNumbering
public import Tile.Construction.Seed.MacroSeedValid

@[expose] public section


/-!
# Transporting macroseed keys into the R5 inventory

The numeric residue alphabet is interpreted using the committed TDN label
names. Runtime-only keys transport through the structural TDN component;
private seed keys must instead use SEED's direction-dependent relabelling.
The final adapter isolates that source classification, rather than assuming
membership directly in the seven-million-tile inventory.

Branch `k` is turned by `qt k = rhoPow (sideIdx k)` and its runtime labels carry the
tag `sideIdx k` of the side it serves (seed odd-branch repair, option a1), so every
runtime key is a standard frame-`sideIdx k` image, on all four sides; no active-frame
restriction remains. It does not assert a concrete target code or a classification of
the generated residue templates.
-/
set_option autoImplicit false
namespace Tile.Construction.Seed.Inventory

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed
open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue
open Tile.Construction.Labels.Inventory Tile.Construction.Family.F0TaggedCore

/-- The numeric label dictionary emitted with the TDN column templates. -/
def labelName (a : Nat) : String := Tile.Construction.Seed.ColumnsTdn.labelName[a]?.getD ""

/-- Runtime labels retain the macroseed side tag; private labels have already
been rotated and assigned tag zero by `sideLabel`. -/
def runtimeLabel (a : Nat × Fin 4) : String := render (labelName a.1, a.2)

/-- A key with no seed-private glue can use the ordinary runtime frame action. -/
def RuntimeOnly (t : Tile.Construction.Seed.Columns.PTile) : Prop :=
  ∀ d a, t d = some a → 6 ≤ a

/-- **The served frame turn**: branch `k` is turned by the installed frame turn of the
side it serves (seed odd-branch repair, option a1). -/
theorem qt_eq_rhoPow_sideIdx (k : Fin 4) :
    qt k = Tile.Construction.Native.QT.rhoPow (Tile.Construction.Seed.MacroSeedLane.sideIdx
        k).val := by
  fin_cases k <;> rfl

/-- Transport a runtime-only residue key into the ordinary F0 framing API, on every
side: branch `k`'s key is the standard frame-`sideIdx k` image of its frame-0 source.
No finite stock enumeration is involved: equality is checked facewise. -/
theorem runtime_tile_frame (k : Fin 4)
    (t : Tile.Construction.Seed.Columns.PTile) (ht : RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) =
      GlueLift.liftTile render
        ((Tile.Construction.Family.FrameAction.standard String).rotateTile
            (Tile.Construction.Seed.MacroSeedLane.sideIdx k)
          (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
              (mapTile labelName t))) := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0, ← qt_eq_rhoPow_sideIdx]
  funext d
  simp only [mapTile, rotateTile, GlueLift.liftTile_apply, Option.map_map]
  cases he : t ((qt k).inverse.rotateDirection d) with
  | none => rfl
  | some a =>
    have ha := ht _ a he
    simp [runtimeLabel, sideLabel, Nat.not_lt.mpr ha]

/-- The SEED family is a concrete member of the completed inventory. -/
theorem seed_mem_inventory {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) : t ∈ r5Inventory.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.seed, ht⟩

/-- The remaining source fact, phrased in the small component families.
Private keys include mixed private/runtime roots and therefore are classified
after the exact side transformation. Runtime keys are classified once in TDN.
This is deliberately a proposition, not a claimed certificate. -/
structure KeyClassification (mask : Fin 4 → Bool) : Prop where
  centre : ∀ t ∈ centreTiles mask,
    mapTile (runtimeLabel ∘ sideLabel 0) t ∈
        Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock
  side : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock ∨
      (RuntimeOnly t ∧ mapTile labelName t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)

#print axioms qt_eq_rhoPow_sideIdx
#print axioms runtime_tile_frame
end Tile.Construction.Seed.Inventory
