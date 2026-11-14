/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Complete actual even-station family exclusion. Geometry and station lengths
   are not enumerated; list membership preserves the production constructor.
   -/
module
public import Tile.Section4.Round3.Q6StructuralEvenStation
public import Tile.Section4.U4.OddStationLabelGrammar
public import Tile.Section4.U4.R5LabelOwnershipCore
public import Tile.Section4.U4.EvenStationPrivateGrammar

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.U4.EvenStationPrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3
open Q6StructuralEvenStation
open OddStationPrivateExclusion (QueryHead)

private theorem spellTile_ne_private (t : PhysicalTile 3 Q6StructuralReader.Label)
    (d : Direction 3) (j k : Fin 4) (q : QueryHead) (tail : String) :
    (spellTile t d).map (FrozenFrames.label j) ≠
      some (FrozenFrames.label k (q.text ++ tail)) := by
  intro he
  change ((t d).map evenSpell).map (FrozenFrames.label j) = _ at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact evenSpell_ne_private g j k q tail he

/-- Every actual occurrence lies in one of the two typed source blocks or in
the real direct-even detour. Its position and the state transition are free. -/
theorem stationPiece_ne_private (s : Q6StructuralState.State) (b : Bool)
    (a : Position 3 × PhysicalTile 3 String) (ha : a ∈ stationPiece s b)
    (d : Direction 3) (j k : Fin 4) (q : QueryHead) (tail : String) :
    (a.2 d).map (FrozenFrames.label j) ≠
      some (FrozenFrames.label k (q.text ++ tail)) := by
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
    (FrozenFrames.family j family).fibre d
      (some (FrozenFrames.label k (q.text ++ tail))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Family.mem_fibre.mp ht
  rw [FrozenFrames.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  change u ∈ recipe.family.stock at hu
  rw [Q6StructuralIndex.Recipe.family_stock] at hu
  obtain ⟨i, rfl⟩ := (Q6StructuralIndex.Recipe.mem_stock_iff recipe).mp hu
  exact stationPiece_ne_private i.1.1 i.1.2 _
    (List.getElem_mem i.2.isLt) _ j k q tail he

theorem evenStation_zero_fibre_empty (k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    family.fibre d (some (FrozenFrames.label k (q.text ++ tail))) = ∅ := by
  have h := evenStation_fibre_empty 0 k d q tail
  simpa only [Family.fibre, FrozenFrames.stock_family_zero] using h

end Tile.Section4.U4.EvenStationPrivateExclusion
#print axioms Tile.Section4.U4.EvenStationPrivateExclusion.stationPiece_ne_private
#print axioms Tile.Section4.U4.EvenStationPrivateExclusion.evenStation_fibre_empty
#print axioms Tile.Section4.U4.EvenStationPrivateExclusion.evenStation_zero_fibre_empty
