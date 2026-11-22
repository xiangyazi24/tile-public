/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Enhance

/-!
# The directional socket alphabet of the repaired seed

Seven glue labels: one internal identity, and one outward socket per direction.
A seed template shows, on each of its six faces, either nothing, the internal
identity, or *its own* directed socket; a cap has exactly one active face,
aimed back at the source that opened it.  `a62_stock_receiver` is the whole
point of the design: inside this inventory, showing the socket of `e.opposite`
on face `e` identifies the tile as that one cap and nothing else.

This used to live inside `archive/pre-prune-20261102:Tile/Construction/Seed/ContainedGrowth.lean`,
downstream of the whole §4 seed geometry.  It is split out here, with the same names in
the same namespace, because the alphabet itself depends on nothing but the
direction type, while `Tile/Construction/Platform/Spec.lean` -- which sits far
upstream of the geometry -- has to be able to name it.  That is the import edge
the F5 repair needs: the abstract platform record carries the repaired seed
interface, so the refuted `SeedBondSpec` clauses can be removed from it rather
than worked around downstream.

Nothing else moved, and nothing was copied: `ContainedGrowth` now imports these
declarations instead of defining them.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.ContainedGrowth

open Tile.ATAM Tile.Geometry

noncomputable section

/-- Seven labels: one internal identity plus six oriented socket identities. -/
abbrev a62_Label := Option (Direction 3)

def a62_physics : GluePhysics a62_Label := ⟨fun _ => 1⟩

/-- Three choices per seed face: blank, internal, or its own directed socket. -/
def a62_template (f : Direction 3 → Fin 3) : TileType 3 (GluePort a62_Label) :=
  fun e => if f e = 0 then none else if f e = 1 then some none else some (some e)

/-- A receiver has exactly one face, aimed back at its source. -/
def a62_cap (e : Direction 3) : TileType 3 (GluePort a62_Label) :=
  fun d => if d = e.opposite then some (some e) else none

def a62_stock : Finset (TileType 3 (GluePort a62_Label)) :=
  Finset.univ.image a62_template ∪ Finset.univ.image a62_cap

theorem a62_label_card : Fintype.card a62_Label = 7 := by decide

theorem a62_stock_bound : a62_stock.card ≤ 735 := by
  calc
    a62_stock.card ≤ (Finset.univ.image a62_template).card +
        (Finset.univ.image a62_cap).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Direction 3 → Fin 3)).card +
        (Finset.univ : Finset (Direction 3)).card :=
      Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = 735 := by
      have hd : Fintype.card (Direction 3) = 6 := by decide
      simp [Finset.card_univ, hd]

/-- **A template never shows a reversed socket.**  Its only outward socket on
face `e` is `some e`, aimed away, and a reversed socket would need `e` to be its
own opposite.  This is why enlarging the inventory with more templates -- with
payloads, say -- cannot break the receiver classification. -/
theorem a62_template_ne_reverse (f : Direction 3 → Fin 3) (e : Direction 3) :
    a62_template f e ≠ some (some e.opposite) := by
  intro h
  rw [a62_template] at h
  split_ifs at h with h0 h1 <;> simp at h
  exact Direction.opposite_ne_self e h.symm

/-- Exhaustive stock classification at an incoming socket. Seed templates
cannot match a reversed socket; the only matching cap has this exact direction. -/
theorem a62_stock_receiver (t : TileType 3 (GluePort a62_Label)) (e : Direction 3)
    (ht : t ∈ a62_stock) (hm : t e = some (some e.opposite)) :
    t = a62_cap e.opposite := by
  rcases Finset.mem_union.mp ht with ht | ht
  · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ht
    have hn := (Direction.opposite_ne_self e).symm
    by_cases h0 : f e = 0
    · simp [a62_template, h0] at hm
    · by_cases h1 : f e = 1
      · simp [a62_template, h1] at hm
      · simp [a62_template, h0, h1, hn] at hm
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
    by_cases hh : e = a.opposite
    · have he : a = e.opposite := by rw [hh, Direction.opposite_opposite]
      rw [he]
    · simp [a62_cap, hh] at hm

end

end Tile.Construction.Seed.ContainedGrowth
