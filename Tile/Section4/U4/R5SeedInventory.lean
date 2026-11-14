/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5Platform
public import Tile.Section4.Round3.MacroSeedR5Valid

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
namespace Tile.Section4.U4.R5SeedInventory

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed
open Tile.Section4.Round3
open MacroSeedR5Valid MacroSeedR5Glue
open R5Inventory FamilyF0TaggedCore

/-- The numeric label dictionary emitted with the TDN column templates. -/
def labelName (a : Nat) : String := SeedColumnsTdn.labelName[a]?.getD ""

/-- Runtime labels retain the macroseed side tag; private labels have already
been rotated and assigned tag zero by `sideLabel`. -/
def runtimeLabel (a : Nat × Fin 4) : String := render (labelName a.1, a.2)

/-- A key with no seed-private glue can use the ordinary runtime frame action. -/
def RuntimeOnly (t : SeedColumns.PTile) : Prop :=
  ∀ d a, t d = some a → 6 ≤ a

/-- On the two v7g seed frames, macroseed and inventory rotations agree. -/
theorem qt_eq_rhoPow {k : Fin 4} (hk : k = 0 ∨ k = 2) :
    qt k = QT.rhoPow k.val := by
  rcases hk with rfl | rfl <;> rfl

/-- **The served frame turn**: branch `k` is turned by the installed frame turn of the
side it serves (seed odd-branch repair, option a1). -/
theorem qt_eq_rhoPow_sideIdx (k : Fin 4) :
    qt k = QT.rhoPow (MacroSeedR5Lane.sideIdx k).val := by
  fin_cases k <;> rfl

/-- Transport a runtime-only residue key into the ordinary F0 framing API, on every
side: branch `k`'s key is the standard frame-`sideIdx k` image of its frame-0 source.
No finite stock enumeration is involved: equality is checked facewise. -/
theorem runtime_tile_frame (k : Fin 4)
    (t : SeedColumns.PTile) (ht : RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) =
      GlueLift.liftTile render
        ((FrameAction.standard String).rotateTile (MacroSeedR5Lane.sideIdx k)
          (GlueLift.liftTile (FrameAction.tag0 String) (mapTile labelName t))) := by
  rw [FrameAction.standard_rotateTile_tag0, ← qt_eq_rhoPow_sideIdx]
  funext d
  simp only [mapTile, rotateTile, GlueLift.liftTile_apply, Option.map_map]
  cases he : t ((qt k).inverse.rotateDirection d) with
  | none => rfl
  | some a =>
    have ha := ht _ a he
    simp [runtimeLabel, sideLabel, Nat.not_lt.mpr ha]

/-- The SEED family is a concrete member of the completed inventory. -/
theorem seed_mem_inventory {t : PhysicalTile 3 String}
    (ht : t ∈ FamilySeedV7g.seedFamily.stock) : t ∈ r5Inventory.stock :=
  Inventory.mem_stock.mpr ⟨.seed, ht⟩

/-- The remaining source fact, phrased in the small component families.
Private keys include mixed private/runtime roots and therefore are classified
after the exact side transformation. Runtime keys are classified once in TDN.
This is deliberately a proposition, not a claimed certificate. -/
structure KeyClassification (mask : Fin 4 → Bool) : Prop where
  centre : ∀ t ∈ centreTiles mask,
    mapTile (runtimeLabel ∘ sideLabel 0) t ∈ FamilySeedV7g.seedFamily.stock
  side : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        FamilySeedV7g.seedFamily.stock ∨
      (RuntimeOnly t ∧ mapTile labelName t ∈ FamilyF0TdnStructural.componentFamily.stock)

#print axioms qt_eq_rhoPow_sideIdx
#print axioms runtime_tile_frame
end Tile.Section4.U4.R5SeedInventory
