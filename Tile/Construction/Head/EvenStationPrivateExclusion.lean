/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Complete actual even-station family exclusion. Geometry and station lengths
   are not enumerated; list membership preserves the production constructor.
   -/
module
public import Tile.Construction.Prefix.EvenStation
public import Tile.Construction.Odd.StationLabelGrammar
public import Tile.Construction.Family.LabelOwnershipCore
public import Tile.Construction.Head.EvenStationPrivateGrammar

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.Head.EvenStationPrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.EvenStation
open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

private theorem spellTile_ne_private (t : PhysicalTile 3
    Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (d : Direction 3) (j k : Fin 4) (q : QueryHead) (tail : String) :
    (spellTile t d).map (Tile.Construction.Frames.Frozen.label j) ≠
      some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail)) := by
  intro he
  change ((t d).map evenSpell).map (Tile.Construction.Frames.Frozen.label j) = _ at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact evenSpell_ne_private g j k q tail he

/-- Every actual occurrence lies in one of the two typed source blocks or in
the real direct-even detour. Its position and the state transition are free. -/
theorem stationPiece_ne_private (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (a : Position 3 × PhysicalTile 3 String) (ha : a ∈ stationPiece s b)
    (d : Direction 3) (j k : Fin 4) (q : QueryHead) (tail : String) :
    (a.2 d).map (Tile.Construction.Frames.Frozen.label j) ≠
      some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail)) := by
  simp only [stationPiece, List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact spellTile_ne_private x.2 d j k q tail
  · split_ifs at ha with htrigger
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact detourTile_ne_private i d j k q tail
    · cases ha
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact spellTile_ne_private x.2 d j k q tail

/-- Uses the actual physically deduplicated Recipe family, not a surrogate
union or an arbitrary list of label-safe tiles. -/
theorem evenStation_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j family).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Frames.Frozen.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  change u ∈ recipe.family.stock at hu
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at hu
  obtain ⟨i, rfl⟩ := (Tile.Construction.Prefix.Index.Recipe.mem_stock_iff recipe).mp hu
  exact stationPiece_ne_private i.1.1 i.1.2 _
    (List.getElem_mem i.2.isLt) _ j k q tail he

end Tile.Construction.Head.EvenStationPrivateExclusion
#print axioms Tile.Construction.Head.EvenStationPrivateExclusion.stationPiece_ne_private
#print axioms Tile.Construction.Head.EvenStationPrivateExclusion.evenStation_fibre_empty
