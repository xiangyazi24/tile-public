/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralInventoryWrappers

@[expose] public section


/-! Fixed origin wrappers preserve a namespace prefix through every frame.
This excludes their large source families without inspecting any numeric rows.
The resulting theorem is consumed in the actual inventory receiver reduction. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralOriginExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.R5Inventory
open DelayStructuralCore DelayStructuralSpelling DelayStructuralFrameExclusion
open DelayStructuralCore DelayStructuralSpelling
open DelayStructuralInventoryWrappers

/-- Appending a suffix cannot change an existing first character. The proof
inspects only the list constructor of the prefix, never the suffix spelling. -/
private theorem first_character_append (s t : String)
    (h : s.toList.take 1 = ['c']) : (s ++ t).toList.take 1 = ['c'] := by
  rw [String.toList_append]
  cases hs : s.toList with
  | nil =>
    simp only [hs, List.take_nil] at h
    cases h
  | cons a rest =>
    simpa only [hs, List.cons_append, List.take_succ_cons, List.take_zero] using h

/-- Every internal DELAY spelling starts in the ordinary source namespace. -/
theorem query_first_character {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) : (spell g).toList.take 1 = ['c'] := by
  cases hq with
  | north μ a =>
    cases a <;> dsimp only [spell, DelayStructuralNorthSpelling.spell,
      DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase]
    all_goals
      repeat (apply first_character_append)
    all_goals rfl
  | guide μ p s a =>
    cases a <;> dsimp only [spell, DelayStructuralNorthSpelling.guidePortSpell]
    all_goals
      repeat (apply first_character_append)
    all_goals rfl
  | resetStart μ p k =>
    dsimp only [spell, DelayStructuralNorthSpelling.resetStartSpell]
    all_goals
      repeat (apply first_character_append)
    all_goals rfl
  | west w =>
    rcases w with ⟨μ,p,k,a⟩
    cases a <;> dsimp only [spell, DelayStructuralWestSpelling.spell,
      DelayStructuralWestSpelling.portSpell]
    all_goals
      repeat (apply first_character_append)
    all_goals rfl
  | route μ p k a =>
    cases a <;> dsimp only [spell, routeSpell, routePortSpell]
    all_goals
      repeat (apply first_character_append)
    all_goals rfl

/-- Origin tagging remains disjoint from internal DELAY spellings after any
physical frame, independently of the underlying source label. -/
theorem query_ne_origin_frame_tag {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (j : Fin 4) (s : String) :
    spell g ≠ FamilyOriginE.frameLabel j (FamilyOriginE.tag s) := by
  intro h
  have hp := congrArg (fun x : String => x.toList.take 1) h
  rw [query_first_character hq] at hp
  by_cases hj : j.val = 0 <;>
    simp [FamilyOriginE.frameLabel,FamilyOriginE.tag,hj,String.toList_append] at hp

/-- One namespace argument excludes every tagged-and-rotated source family. -/
theorem tagged_rotated_no_internal_member (F : Family String) (j : Fin 4)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (t : PhysicalTile 3 String)
    (ht : t ∈ ((F.map (GlueLift.liftTile FamilyOriginE.tag)).map
      (FamilyOriginE.rotate j)).fibre e (some (spell g))) : False := by
  obtain ⟨hs,hf⟩ := Family.mem_fibre.mp ht
  rw [Family.stock_map,Family.stock_map] at hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
  simp only [FamilyOriginE.rotate,GlueLift.liftTile_apply,Option.map_map] at hf
  obtain ⟨a,_,ha⟩ := Option.map_eq_some_iff.mp hf
  exact (query_ne_origin_frame_tag hq j a) ha.symm

/-- The two bulk origin source classes share the same physical wrapper. -/
inductive Bulk where
  | probeRace | retCd

def bulkId : Bulk → Fin 4 → Fam
  | .probeRace,j => .originProbeRace j
  | .retCd,j => .originRetCd j

def bulkSource : Bulk → Family String
  | .probeRace => FamilyOriginE.nativeFamily
  | .retCd => FamilyOriginERetCDData.nativeFamily

/-- The source wrapper is exactly the installed inventory component. -/
theorem bulk_family_eq (k : Bulk) (j : Fin 4) :
    r5Inventory.family (bulkId k j) =
      ((bulkSource k).map (GlueLift.liftTile FamilyOriginE.tag)).map (FamilyOriginE.rotate j) := by
  cases k
  · change FamilyOriginE.probeRace j = _
    rw [FamilyOriginE.probeRace_eq]
    rfl
  · change FamilyOriginE.retCd j = _
    exact FamilyOriginE.retCd_eq j

/-- Both actual bulk origin families are excluded uniformly in all frames. -/
theorem bulk_no_internal_member (k : Bulk) (j : Fin 4)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (bulkId k j)).fibre e (some (spell g))) : False := by
  rw [bulk_family_eq] at ht
  exact tagged_rotated_no_internal_member (bulkSource k) j hq t ht

/-- Keep every residual class except the two uniformly tagged bulk origins. -/
def OutsideBulk : Fam → Prop
  | .originProbeRace _ | .originRetCd _ => False
  | _ => True

/-- The structural classifier removes only actual members of the shared wrapper. -/
theorem not_outside_bulk (f : Fam) (hf : ¬ OutsideBulk f) :
    ∃ k j, f = bulkId k j := by
  cases f with
  | originProbeRace j => exact ⟨.probeRace,j,rfl⟩
  | originRetCd j => exact ⟨.retCd,j,rfl⟩
  | _ => exact False.elim (hf True.intro)

#print axioms not_outside_bulk
#print axioms query_first_character
#print axioms query_ne_origin_frame_tag
#print axioms tagged_rotated_no_internal_member
#print axioms bulk_family_eq
#print axioms bulk_no_internal_member
end Tile.Section4.U4.DelayStructuralOriginExclusion
