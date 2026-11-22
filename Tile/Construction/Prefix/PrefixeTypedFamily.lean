/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixeTypedEven
public import Tile.Construction.Prefix.PrefixeTypedProbe

@[expose] public section


/-!
# The typed Q6E family `q6eTyped`: candidate replacement of the literal catalogue entry

The catalogue entry `.q6e j` is today `Q6EvenString.family j`: the frozen frames of a base
read off a generated numeric stock through the literal dictionary
`Tile.Construction.Prefix.EvenLabelData.labelAt` (102,405 entries).  The typed even generator exists
already: `Tile.Construction.Prefix.Lo3PrefixEven.sourceBase`, the union of

* `Tile.Construction.Prefix.EvenStation.family` (the even bit stations, typed, spelled by
  `evenSpell`),
* `Tile.Construction.Prefix.Lo3PrefixEven.sealFamily` (the retained even seal),
* `Tile.Construction.FrameZero.Probe.stationFamily` (PROBE stations, terminal forks in side-zero
  form),
* `Tile.Construction.FrameZero.Probe.resetFamily` (PROBE reset roles without the legacy bridge),

and `Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` is its frozen frame.  `q6eTyped j` is
that family, in the shape of `Tile.Construction.Labels.Inventory.z10bFamily`
(`Tile.Construction.Frames.Frozen.family j <typed base>`).

This module proves, structurally, that **no label of `q6eTyped j` lies under a fine odd Q6SER
head** (`q6eTyped_clear`; character form of `Free (HeadIn
Tile.Construction.Family.OwnedFrameZero.oddHeads)`, the string form is
`Tile.Construction.Prefix.PrefixeTypedOwned.q6eTyped_free`).  Nothing here asserts that the stock of
`q6eTyped j` equals the stock of the literal family: that equality is NOT proved in Lean (see the
report of this module group), and the catalogue is not changed here.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.PrefixeTypedOff

/-- **The typed Q6E family of frame `j`**: the frozen frame of the typed source union. -/
def q6eTyped (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j Tile.Construction.Prefix.Lo3PrefixEven.sourceBase

/-- It is the existing source-primary family. -/
theorem q6eTyped_eq_source (j : Fin 4) :
    q6eTyped j = Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j := rfl

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

/-- A tile of frame `j` is the frame image of a source tile. -/
theorem q6eTyped_stock (j : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (q6eTyped j).stock ↔
      ∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock,
          Tile.Construction.Frames.Frozen.tile j y = x := by
  change x ∈ (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock ↔ _
  rw [Tile.Construction.Frames.Frozen.stock_family, Finset.mem_image]

/-- **Every label of the typed source union is outside the fine odd Q6SER namespace**, and
stays outside whatever is appended. -/
theorem base_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  rcases (mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact Tile.Construction.Prefix.PrefixeTypedEven.family_off t ht d ℓ h
  · exact Tile.Construction.Prefix.PrefixeTypedProbe.seal_off t ht d ℓ h
  · exact Tile.Construction.Prefix.PrefixeTypedProbe.station_off t ht d ℓ h
  · exact Tile.Construction.Prefix.PrefixeTypedProbe.reset_off t ht d ℓ h

/-- **No label of `q6eTyped j` begins with a fine odd Q6SER head** (every frame). -/
theorem q6eTyped_clear (j : Fin 4) (x : PhysicalTile 3 String) (hx : x ∈ (q6eTyped j).stock)
    (d : Direction 3) (ℓ : String) (h : x d = some ℓ) :
    ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList := by
  obtain ⟨y, hy, rfl⟩ := (q6eTyped_stock j x).mp hx
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (base_off y hy _ ℓ0 h0).frame j

end Tile.Construction.Prefix.PrefixeTypedFamily

#print axioms Tile.Construction.Prefix.PrefixeTypedFamily.base_off
#print axioms Tile.Construction.Prefix.PrefixeTypedFamily.q6eTyped_clear
