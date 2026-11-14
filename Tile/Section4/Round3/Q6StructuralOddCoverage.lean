/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralResetReceivers

@[expose] public section


/-!
# Reverse source coverage for odd Q6SER stations

This module connects the component recipes back to every source station
role. Forward subset inclusions alone do not establish this coverage.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.Q6StructuralOddCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralIndex
open Tile.Section4.Round3.Q6StructuralReader (Label)
open Tile.Section4.Round3.Q6StructuralResetReceivers
open Tile.Section4.Round3.Q6StructuralSpelling

private theorem role_mem (R : Recipe String) (r : R.RawIndex) :
    R.faces r ∈ R.family.stock := by
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨r,rfl⟩

private theorem shiftedStore_normal_mem (r : StorePathRole) :
    physicalSpell (Q6StructuralStation.nativeStoreTile true r.1.1 r.1.2
      (Q6StructuralStationShift.northShift
        (Q6StructuralStore.sourceStoreY (Q6StructuralTransition.step r.1.1 r.1.2).1)
        (rawStoreRoleCell r).1)
      (Q6StructuralStationShift.shiftedStoreTile true r.1.1 r.1.2
        (rawStoreRoleCell r).1 (rawStoreRoleCell r).2)) ∈ shiftedStoreFamily.stock :=
  role_mem shiftedStoreRecipe (.inl r)

/-- Every raw odd store source occurrence has a semantic role with the same
state/input and the same position and physical tile. -/
theorem rawStore_source_role (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralStore.rawStorePiece true s b) :
    ∃ a : StoreAtom (s,b), rawStoreRoleCell ⟨(s,b),a⟩ = (q,t) := by
  unfold Q6StructuralStore.rawStorePiece at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | (h | h))
      · exact ⟨.inl .start, h.symm⟩
      · exact ⟨.inl .second, h.symm⟩
      · exact ⟨.inl .bridgeStart, h.symm⟩
      · exact ⟨.inl .northCorner, h.symm⟩
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact ⟨.inr (.inl i),he⟩
  · simp only [if_true, Q6StructuralStore.oddTerminal,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.inr (.inr .topDrop),h.symm⟩
    · exact ⟨.inr (.inr .lowerTurn),h.symm⟩
    · exact ⟨.inr (.inr .eastZero),h.symm⟩
    · exact ⟨.inr (.inr .eastOne),h.symm⟩
    · exact ⟨.inr (.inr .eastDrop),h.symm⟩
    · exact ⟨.inr (.inr .returnPort),h.symm⟩

/-- Reverse coverage of the actual shifted-store source, including exactly
its conditionally inserted bridge occurrences and subsequent tail patch. -/
theorem shiftedStore_source_covered (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralStationShift.shiftedStorePiece true s b) :
    physicalSpell (Q6StructuralStation.nativeStoreTile true s b q t) ∈
      shiftedStoreFamily.stock := by
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  let r : StorePathRole := ⟨(s,b),a⟩
  have hc : rawStoreRoleCell r = (q0,t0) := ha
  dsimp only at hm
  by_cases hb : q0 = Tile.Checker.TreeStock.pos (Q6StructuralStore.storeX true)
      (Q6StructuralStore.sourceStoreY (Q6StructuralTransition.step s b).1) 2
  · simp only [hb, if_true, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · have hp : (rawStoreRoleCell r).1 = Tile.Checker.TreeStock.pos
          (Q6StructuralStore.storeX true)
          (Q6StructuralStore.sourceStoreY (Q6StructuralTransition.step r.1.1 r.1.2).1) 2 := by
        rw [hc]
        exact hb
      have H := role_mem shiftedStoreRecipe (.inr ⟨r,hp⟩)
      cases hm
      exact H
    · have H := shiftedStore_normal_mem r
      cases hm
      simpa only [hc, r, hb] using H
  · simp only [hb, if_false, List.mem_cons, List.not_mem_nil, or_false] at hm
    have H := shiftedStore_normal_mem r
    cases hm
    simpa only [hc, r, hb] using H

/-- Reverse coverage of source shifted-return roles. Inserted bridges carry
the same crossesDown proof that selected their list branch. -/
theorem shiftedReturn_source_covered (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralStationShift.shiftedReturnPiece true s b) :
    physicalSpell (Q6StructuralStation.nativeReturnTile true s b q t) ∈
      shiftedReturnFamily.stock := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  let r : ReturnPathRole := ⟨(s,b),i⟩
  dsimp only at hm
  split_ifs at hm with hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · cases hm
      exact role_mem shiftedReturnRecipe (.inl r)
    · cases hm
      exact role_mem shiftedReturnRecipe (.inr ⟨r,hb⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm
    exact role_mem shiftedReturnRecipe (.inl r)

/-- The five actual native station component families, in source order. -/
def nativeComponents : Family String :=
  (((readerFamily.union shiftedStoreFamily).union doubleFamily).union
    shiftedReturnFamily).union oddLoFamily

/-- All nine actual odd station components, preserving the source union. -/
def stationComponents : Family String :=
  (((nativeComponents.union markerFamily).union backwriteFamily).union
    patchedGuideFamily).union forkFamily

private theorem reader_source_covered (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralReader.readerPiece true s b) :
    physicalSpell t ∈ readerFamily.stock := by
  obtain ⟨role,hr,he⟩ := List.mem_map.mp h
  cases he
  exact role_mem readerRecipe ((s,b),role)

private theorem double_source_covered (s : Q6StructuralState.State) (b : Bool)
    (hs : Q6StructuralTransition.hasTail s = true)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralTail.doublePiece true s b) :
    physicalSpell t ∈ doubleFamily.stock := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  cases he
  exact role_mem doubleRecipe (⟨(s,b),hs⟩,i)

private theorem oddLo_source_covered (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralStationShift.shiftedLoTail true s b) :
    physicalSpell (Q6StructuralStation.nativeLoTile true s b q t) ∈ oddLoFamily.stock := by
  simp only [Q6StructuralStationShift.shiftedLoTail, if_true,
    Q6StructuralNativeReturn.oddLoTail, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at h
  cases h
  exact role_mem oddLoRecipe (s,b)

/-- Every source native tile belongs to its semantic component, including
all position-dependent store, return and LO repairs. -/
theorem native_source_covered (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralStation.nativePiece true s b) :
    physicalSpell t ∈ nativeComponents.stock := by
  simp only [Q6StructuralStation.nativePiece, List.mem_append] at h
  simp only [nativeComponents, Family.stock_union, Finset.mem_union]
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (reader_source_covered s b q t h))))
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact Or.inl (Or.inl (Or.inl (Or.inr (shiftedStore_source_covered s b q0 t0 hm))))
  · apply Or.inl; apply Or.inl; apply Or.inr
    split_ifs at h with hs
    · exact double_source_covered s b hs q t h
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact Or.inl (Or.inr (shiftedReturn_source_covered s b q0 t0 hm))
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact Or.inr (oddLo_source_covered s b q0 t0 hm)

private theorem marker_source_covered (s : Q6StructuralState.State) (b : Bool)
    (hs : Q6StructuralTransition.hasTail s = true)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralTail.markerPiece true (Q6StructuralTransition.step s b).2) :
    physicalSpell t ∈ markerFamily.stock := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  cases he
  exact role_mem markerRecipe (⟨(s,b),hs⟩,i)

private theorem backwrite_source_covered (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralBackwrite.backwritePiece) :
    physicalSpell t ∈ backwriteFamily.stock := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  cases he
  exact role_mem backwriteRecipe i

private theorem guide_source_covered (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralStation.patchedGuidePiece true s b) :
    physicalSpell t ∈ patchedGuideFamily.stock := by
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
  obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
  cases he0
  cases he
  exact role_mem patchedGuideRecipe ((s,b),i)

/-- Reverse coverage of every actual source odd station role. Tail and
trigger predicates are recovered from the source list branches. -/
theorem station_source_covered (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralStation.stationPiece true s b) :
    physicalSpell t ∈ stationComponents.stock := by
  simp only [Q6StructuralStation.stationPiece, List.mem_append] at h
  simp only [stationComponents, Family.stock_union, Finset.mem_union]
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (native_source_covered s b q t h))))
  · apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inr
    split_ifs at h with hs
    · exact marker_source_covered s b hs q t h
    · simp at h
  · apply Or.inl; apply Or.inl; apply Or.inr
    split_ifs at h with hs
    · exact backwrite_source_covered q t h
    · simp at h
  · exact Or.inl (Or.inr (guide_source_covered s b q t h))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact Or.inr (role_mem forkRecipe (s,b))

/-- The original odd string stock is covered by the nine semantic source
components. This is the reverse direction missing from individual subset
lemmas; it quantifies over the original family without extra premises. -/
theorem odd_stock_subset_components :
    Q6StructuralOddFamily.stringFamily.stock ⊆ stationComponents.stock := by
  intro t ht
  obtain ⟨s,b,q,a,hm,he⟩ := (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
  rw [← he]
  exact station_source_covered s b q a hm

/-- Existing forward inclusions and new reverse coverage identify precisely
the original odd station stock, including physical-key aliases. -/
theorem components_stock_eq_odd :
    stationComponents.stock = Q6StructuralOddFamily.stringFamily.stock := by
  apply Finset.Subset.antisymm
  · intro t ht
    simp only [stationComponents, nativeComponents, Family.stock_union, Finset.mem_union] at ht
    rcases ht with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact reader_stock_subset_odd h
    · exact shiftedStore_stock_subset_odd h
    · exact double_stock_subset_odd h
    · exact shiftedReturn_stock_subset_odd h
    · exact oddLo_stock_subset_odd h
    · exact marker_stock_subset_odd h
    · exact backwrite_stock_subset_odd h
    · exact patchedGuide_stock_subset_odd h
    · exact fork_stock_subset_odd h
  · exact odd_stock_subset_components

/-- All actual station components exclude the reset receiving face `ym`.
The fork is intentionally direction-specific, retaining its `yp` output. -/
theorem components_entry_ym_fibre_empty :
    stationComponents.fibre Q6StructuralReturn.ym
      (some Q6StructuralWorkingReset.resetEntry) = ∅ := by
  simp only [stationComponents, nativeComponents, Family.fibre_union,
    reader_entry_fibre_empty, shiftedStore_entry_fibre_empty, double_entry_fibre_empty,
    shiftedReturn_entry_fibre_empty, oddLo_entry_fibre_empty, marker_entry_fibre_empty,
    backwrite_entry_fibre_empty, patchedGuide_entry_fibre_empty,
    fork_entry_ym_fibre_empty, Finset.union_empty]

/-- Unconditional receiver exclusion for the entire original odd station
family, discharged using source coverage rather than a cross-family premise. -/
theorem odd_entry_ym_fibre_empty :
    Q6StructuralOddFamily.stringFamily.fibre Q6StructuralReturn.ym
      (some Q6StructuralWorkingReset.resetEntry) = ∅ := by
  rw [Family.fibre, ← components_stock_eq_odd]
  exact components_entry_ym_fibre_empty

/-- Actual odd stations, working reset and periodic return have precisely
the reset head as `ym` receiver. Other U4 families are outside this theorem. -/
theorem reset_return_odd_entry_fibre :
    ((Q6StructuralWorkingReset.family.union Q6StructuralReturn.family).union
      Q6StructuralOddFamily.stringFamily).fibre Q6StructuralReturn.ym
      (some Q6StructuralWorkingReset.resetEntry) = {Q6StructuralWorkingReset.headTile} := by
  rw [Family.fibre_union, Q6StructuralWorkingReset.reset_return_entry_fibre,
    odd_entry_ym_fibre_empty, Finset.union_empty]

end Tile.Section4.Round3.Q6StructuralOddCoverage
#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.rawStore_source_role
#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.shiftedStore_source_covered
#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.shiftedReturn_source_covered

#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.native_source_covered

#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.station_source_covered

#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.odd_stock_subset_components

#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.components_stock_eq_odd

#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.components_entry_ym_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.odd_entry_ym_fibre_empty

#print axioms Tile.Section4.Round3.Q6StructuralOddCoverage.reset_return_odd_entry_fibre
