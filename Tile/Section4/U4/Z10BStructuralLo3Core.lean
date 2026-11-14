/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralBase
public import Tile.Section4.Round3.Q6StructuralStringLo3

@[expose] public section


/-! Source grammar exclusions for the installed odd LO3 receiver. Every
nonstation component is separated by its label constructors; no physical
stock list is expanded. The repaired PROBE station preserves its `zm` face. -/
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
namespace Tile.Section4.U4.Z10BStructuralLo3
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling

private theorem q6_name_prefix (s : State) : ∃ tail, (sourceName s).toList = 'Q' :: tail := by
  cases s <;> (dsimp only [sourceName]; simp [String.toList_append])

private theorem probe_name_prefix (s : Q6StructuralProbeState.State) :
    ∃ tail, (Q6StructuralProbeState.sourceName s).toList = 'P' :: tail := by
  cases s <;> (dsimp only [Q6StructuralProbeState.sourceName]; simp [String.toList_append])

/-- PROBE's source names separate even the north-LO constructor from Q6SER. -/
theorem probe_label_ne_lo3 (l : Q6StructuralProbeReader.Label) (s : State) :
    Q6StructuralProbeReader.labelSpell l ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  cases l with
  | north n =>
    cases n with
    | lo p s' i =>
      obtain ⟨qs,hq⟩ := q6_name_prefix s
      obtain ⟨ps,hp⟩ := probe_name_prefix s'
      cases p <;>
        (have hc := congrArg (fun a : String => a.toList[34]?) he
         dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase, Q6StructuralProbeReader.stateSpell, Q6StructuralProbeReader.paritySpell, labelSpell, northPortSpell, northBase, stateSpell, paritySpell] at hc ⊢
         simpa [String.toList_append, hq, hp] using hc)
    | _ =>
      first
        | (have hc := congrArg (fun a : String => a.toList[26]?) he
           dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase, labelSpell, northPortSpell, northBase] at hc ⊢
           simpa [String.toList_append] using hc)
        | (have hc := congrArg (fun a : String => a.toList[27]?) he
           dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase, labelSpell, northPortSpell, northBase] at hc ⊢
           simpa [String.toList_append] using hc)
  | guide p s' port =>
    cases port <;>
      (have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.guidePortSpell, labelSpell, northPortSpell, northBase] at hc ⊢
       simpa [String.toList_append] using hc)
  | resetStart p k =>
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Q6StructuralProbeReader.labelSpell, labelSpell, northPortSpell, northBase] at hc ⊢
    simpa [String.toList_append] using hc

/-- Side-zero repair preserves the downward face, so PROBE supplies no LO3 receiver. -/
theorem probe_station_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.stationFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  have he : (Z10BStructuralProbe.stationFamily.gen i) zm =
      (Q6StructuralProbeFamily.stringFamily.gen i) zm := by
    change Z10BStructuralProbe.repair _ zm = _
    unfold Z10BStructuralProbe.repair
    split <;> simp [Q6InventoryRepair.sideZeroFork, zm, yp]
  rw [he]
  intro hf
  change (Q6StructuralProbeFamily.stationTile i zm).map
    Q6StructuralProbeReader.labelSpell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_lo3 l s hl

private theorem probe_reset_port_ne_lo3 (p : Q6StructuralProbeResetLN.Port) (s : State) :
    Q6StructuralProbeResetLN.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p with
  | launch p => exact probe_label_ne_lo3 (.north (.lo (!p) .head 3)) s
  | _ =>
    intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Q6StructuralProbeResetLN.spell, labelSpell, northPortSpell, northBase] at hc ⊢
    simpa [String.toList_append] using hc

/-- All retained reset roles use reset ports or the separate PROBE launch. -/
theorem probe_reset_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.resetFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨r,_,rfl⟩ := (Z10BStructuralProbe.mem_reset_stock t).mp ht
  intro hf
  change (Q6StructuralProbeResetLN.typedFaces r zm).map
    Q6StructuralProbeResetLN.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_reset_port_ne_lo3 l s hl

private theorem seal_port_ne_lo3 (p : Q6StructuralSealLN.Port) (s : State) :
    Q6StructuralSealLN.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p with
  | launch => exact probe_label_ne_lo3 (.north (.lo false .head 3)) s
  | _ =>
    intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit, labelSpell, northPortSpell, northBase] at hc ⊢
    simpa [String.toList_append] using hc

/-- Seal roles use a private namespace and PROBE's source launch, never Q6SER LO3. -/
theorem seal_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralSealLN.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨r,rfl⟩ := (Q6StructuralSealLN.mem_stock_iff t).mp ht
  intro hf
  change (Q6StructuralSealLN.typedFaces r zm).map Q6StructuralSealLN.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact seal_port_ne_lo3 l s hl

private theorem return_port_ne_lo3 (p : Q6StructuralReturn.Port) (s : State) :
    Q6StructuralReturn.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  cases p <;> (dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab, labelSpell, northPortSpell, northBase] at hc ⊢; simpa [String.toList_append] using hc)

/-- Periodic-return constructor ports are separated by their return namespace. -/
theorem return_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralReturn.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  change t ∈ Q6StructuralReturn.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock] at ht
  obtain ⟨r,rfl⟩ := (Q6StructuralReturn.mem_stock_iff t).mp ht
  intro hf
  change (Q6StructuralReturn.typedFaces r zm).map Q6StructuralReturn.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact return_port_ne_lo3 l s hl

private theorem namespace_reset_ne_lo3 (l : String) (s : State) :
    Q6StructuralWorkingReset.namespaceReset l ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  dsimp only [Q6StructuralWorkingReset.namespaceReset, labelSpell, northPortSpell, northBase] at hc ⊢
  simpa [String.toList_append] using hc

private theorem reset_first_ne_lo3 (p : Q6StructuralStitch.ResetPhase) (s : State) :
    Q6StructuralWorkingReset.firstLabel p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p <;> first
    | exact namespace_reset_ne_lo3 _ s
    | (intro he
       have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Q6StructuralWorkingReset.firstLabel, Q6StructuralWorkingReset.resetEntry, labelSpell, northPortSpell, northBase] at hc ⊢
       simpa [String.toList_append] using hc)

private theorem reset_final_ne_lo3 (p : Q6StructuralStitch.ResetPhase) (s : State) :
    Q6StructuralWorkingReset.finalLabel p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p <;> first
    | exact namespace_reset_ne_lo3 _ s
    | (intro he
       have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Q6StructuralWorkingReset.finalLabel, Q6StructuralWorkingReset.returnEntry, labelSpell, northPortSpell, northBase] at hc ⊢
       simpa [String.toList_append] using hc)

/-- Arbitrary working-reset positions are excluded without inspecting a path index. -/
theorem reset_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralWorkingReset.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  change t ∈ Q6StructuralWorkingReset.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock, Q6StructuralIndex.Recipe.mem_stock_iff] at ht
  obtain ⟨r,hr⟩ := ht
  change Q6StructuralWorkingReset.faces r = t at hr
  subst t
  intro hf
  rcases r with ⟨p,i⟩ | b
  · dsimp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at hf
    split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    all_goals first
      | exact reset_first_ne_lo3 _ s hf
      | exact namespace_reset_ne_lo3 _ s hf
      | exact reset_final_ne_lo3 _ s hf
  · change Q6StructuralWorkingReset.resetFork b zm = _ at hf
    cases b <;> (dsimp only [Q6StructuralWorkingReset.resetFork] at hf; simp [zm, Q6StructuralReturn.zm, Q6StructuralReturn.xp, Q6StructuralReturn.zp] at hf)
    all_goals exact reset_first_ne_lo3 _ s hf

private theorem leg_port_ne_lo3 (p : LegStructuralSource.Label) (s : State) :
    LegStructuralSource.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[4]?) he
  cases p <;> (dsimp only [LegStructuralSource.spell, labelSpell, northPortSpell, northBase] at hc; simp [String.toList_append] at hc)
  case flow b => cases b <;> (dsimp only [LegStructuralSource.spell] at hc; simp at hc)

private theorem leg_no_lo3 (r : LegStructuralSource.Role) (s : State) :
    LegStructuralSource.tile r zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  intro hf
  obtain ⟨l,hl⟩ := LegStructuralSource.tile_face r zm _ hf
  exact leg_port_ne_lo3 l s hl.symm

/-- Seed support and controller labels belong to LEG; both singleton roots
have blank downward faces. The source shape list is never enumerated. -/
theorem seed_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralSeed.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩ := (Z10BStructuralSeed.mem_support_stock t).mp hs
    exact leg_no_lo3 r s
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r,_,rfl⟩ := hc
    exact leg_no_lo3 r s
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst t
    simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, zm, xm, xp, ym, yp, zp]
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst t
    simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, zm, xm, xp, ym, yp, zp]

#print axioms probe_label_ne_lo3
#print axioms probe_station_no_lo3
#print axioms probe_reset_no_lo3
#print axioms seal_no_lo3
#print axioms return_no_lo3
#print axioms reset_no_lo3
#print axioms seed_no_lo3
end Tile.Section4.U4.Z10BStructuralLo3
