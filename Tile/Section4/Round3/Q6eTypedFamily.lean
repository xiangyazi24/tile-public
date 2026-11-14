/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6eTypedEven
public import Tile.Section4.Round3.Q6eTypedProbe

@[expose] public section


/-!
# The typed Q6E family `q6eTyped`: candidate replacement of the literal catalogue entry

The catalogue entry `.q6e j` is today `Q6EvenString.family j`: the frozen frames of a base
read off a generated numeric stock through the literal dictionary `Q6EvenLabelData.labelAt`
(102,405 entries).  The typed even generator exists already:
`R5Q6Lo3Q6EStructural.sourceBase`, the union of

* `Q6StructuralEvenStation.family` (the even bit stations, typed, spelled by `evenSpell`),
* `R5Q6Lo3Q6EStructural.sealFamily` (the retained even seal),
* `Z10BStructuralProbe.stationFamily` (PROBE stations, terminal forks in side-zero form),
* `Z10BStructuralProbe.resetFamily` (PROBE reset roles without the legacy bridge),

and `R5Q6Lo3Q6EStructural.sourceFamily j` is its frozen frame.  `q6eTyped j` is that family,
in the shape of `R5Inventory.z10bFamily` (`FrozenFrames.family j <typed base>`).

This module proves, structurally, that **no label of `q6eTyped j` lies under a fine odd Q6SER
head** (`q6eTyped_clear`; character form of `Free (HeadIn OwnedZ10B.oddHeads)`, the string
form is `Q6eTypedOwned.q6eTyped_free`).  Nothing here asserts that the stock of
`q6eTyped j` equals the stock of the literal family: that equality is NOT proved in Lean (see
the report of this module group), and the catalogue is not changed here.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6eTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.Q6eTypedOff

/-- **The typed Q6E family of frame `j`**: the frozen frame of the typed source union. -/
def q6eTyped (j : Fin 4) : Family String :=
  FrozenFrames.family j R5Q6Lo3Q6EStructural.sourceBase

/-- It is the existing source-primary family. -/
theorem q6eTyped_eq_source (j : Fin 4) :
    q6eTyped j = R5Q6Lo3Q6EStructural.sourceFamily j := rfl

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock ↔
      t ∈ Q6StructuralEvenStation.family.stock ∨
      t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock ∨
      t ∈ Z10BStructuralProbe.stationFamily.stock ∨
      t ∈ Z10BStructuralProbe.resetFamily.stock := by
  simp only [R5Q6Lo3Q6EStructural.sourceBase, Family.stock_union, Finset.mem_union]

/-- A tile of frame `j` is the frame image of a source tile. -/
theorem q6eTyped_stock (j : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (q6eTyped j).stock ↔
      ∃ y ∈ R5Q6Lo3Q6EStructural.sourceBase.stock, FrozenFrames.tile j y = x := by
  change x ∈ (FrozenFrames.family j R5Q6Lo3Q6EStructural.sourceBase).stock ↔ _
  rw [FrozenFrames.stock_family, Finset.mem_image]

/-- Frame zero is the source union itself. -/
theorem q6eTyped_zero_stock :
    (q6eTyped 0).stock = R5Q6Lo3Q6EStructural.sourceBase.stock := by
  change (FrozenFrames.family 0 R5Q6Lo3Q6EStructural.sourceBase).stock = _
  rw [FrozenFrames.stock_family_zero]

/-- The typed family is inhabited in every frame (the retained seal fork). -/
theorem q6eTyped_nonempty (j : Fin 4) : (q6eTyped j).stock.Nonempty := by
  obtain ⟨y, hy⟩ := R5Q6Lo3Q6EStructural.sourceBase_nonempty
  exact ⟨FrozenFrames.tile j y, (q6eTyped_stock j _).mpr ⟨y, hy, rfl⟩⟩

/-- **Every label of the typed source union is outside the fine odd Q6SER namespace**, and
stays outside whatever is appended. -/
theorem base_off (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  rcases (mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact Q6eTypedEven.family_off t ht d ℓ h
  · exact Q6eTypedProbe.seal_off t ht d ℓ h
  · exact Q6eTypedProbe.station_off t ht d ℓ h
  · exact Q6eTypedProbe.reset_off t ht d ℓ h

/-- **No label of `q6eTyped j` begins with a fine odd Q6SER head** (every frame). -/
theorem q6eTyped_clear (j : Fin 4) (x : PhysicalTile 3 String) (hx : x ∈ (q6eTyped j).stock)
    (d : Direction 3) (ℓ : String) (h : x d = some ℓ) :
    ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList := by
  obtain ⟨y, hy, rfl⟩ := (q6eTyped_stock j x).mp hx
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (base_off y hy _ ℓ0 h0).frame j

/-- The same with an arbitrary tag appended to the framed label (side tags of a seam repair). -/
theorem q6eTyped_clear_append (j : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ (q6eTyped j).stock) (d : Direction 3) (ℓ : String) (h : x d = some ℓ)
    (w : String) : ∀ c ∈ oddHeadsC, ¬ c <+: (ℓ ++ w).toList := by
  obtain ⟨y, hy, rfl⟩ := (q6eTyped_stock j x).mp hx
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (((base_off y hy _ ℓ0 h0).append (FrozenFrames.suffix j)).append w).clear

end Tile.Section4.Round3.Q6eTypedFamily

#print axioms Tile.Section4.Round3.Q6eTypedFamily.q6eTyped_nonempty
#print axioms Tile.Section4.Round3.Q6eTypedFamily.base_off
#print axioms Tile.Section4.Round3.Q6eTypedFamily.q6eTyped_clear
