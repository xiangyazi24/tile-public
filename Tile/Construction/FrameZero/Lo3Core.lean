/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.Base
public import Tile.Construction.Prefix.StringLo3

@[expose] public section


/-! Source grammar exclusions for the installed odd LO3 receiver. Every
nonstation component is separated by its label constructors; no physical
stock list is expanded. The repaired PROBE station preserves its `zm` face. -/
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
namespace Tile.Construction.FrameZero.Lo3
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

private theorem q6_name_prefix (s : State) : ∃ tail, (sourceName s).toList = 'Q' :: tail := by
  cases s <;> (dsimp only [sourceName]; simp [String.toList_append])

private theorem probe_name_prefix (s : Tile.Construction.Prefix.ProbeState.State) :
    ∃ tail, (Tile.Construction.Prefix.ProbeState.sourceName s).toList = 'P' :: tail := by
  cases s <;> (dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]; simp
                  [String.toList_append])

/-- PROBE's source names separate even the north-LO constructor from Q6SER. -/
theorem probe_label_ne_lo3 (l : Tile.Construction.Prefix.ProbeReader.Label) (s : State) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  cases l with
  | north n =>
    cases n with
    | lo p s' i =>
      obtain ⟨qs,hq⟩ := q6_name_prefix s
      obtain ⟨ps,hp⟩ := probe_name_prefix s'
      cases p <;>
        (have hc := congrArg (fun a : String => a.toList[34]?) he
         dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
             Tile.Construction.Prefix.ProbeReader.northPortSpell,
             Tile.Construction.Prefix.ProbeReader.northBase,
             Tile.Construction.Prefix.ProbeReader.stateSpell,
             Tile.Construction.Prefix.ProbeReader.paritySpell, labelSpell, northPortSpell,
             northBase, stateSpell, paritySpell] at hc ⊢
         simpa [String.toList_append, hq, hp] using hc)
    | _ =>
      first
        | (have hc := congrArg (fun a : String => a.toList[26]?) he
           dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
               Tile.Construction.Prefix.ProbeReader.northPortSpell,
               Tile.Construction.Prefix.ProbeReader.northBase, labelSpell, northPortSpell,
               northBase] at hc ⊢
           simpa [String.toList_append] using hc)
        | (have hc := congrArg (fun a : String => a.toList[27]?) he
           dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
               Tile.Construction.Prefix.ProbeReader.northPortSpell,
               Tile.Construction.Prefix.ProbeReader.northBase, labelSpell, northPortSpell,
               northBase] at hc ⊢
           simpa [String.toList_append] using hc)
  | guide p s' port =>
    cases port <;>
      (have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
           Tile.Construction.Prefix.ProbeReader.guidePortSpell, labelSpell, northPortSpell,
           northBase] at hc ⊢
       simpa [String.toList_append] using hc)
  | resetStart p k =>
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell, labelSpell, northPortSpell,
        northBase] at hc ⊢
    simpa [String.toList_append] using hc

/-- Side-zero repair preserves the downward face, so PROBE supplies no LO3 receiver. -/
theorem probe_station_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have he : (Tile.Construction.FrameZero.Probe.stationFamily.gen i) zm =
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) zm := by
    change Tile.Construction.FrameZero.Probe.repair _ zm = _
    unfold Tile.Construction.FrameZero.Probe.repair
    split <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork, zm, yp]
  rw [he]
  intro hf
  change (Tile.Construction.Prefix.ProbeFamily.stationTile i zm).map
    Tile.Construction.Prefix.ProbeReader.labelSpell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_lo3 l s hl

private theorem probe_reset_port_ne_lo3 (p : Tile.Construction.Prefix.ProbeResetLN.Port)
    (s : State) :
    Tile.Construction.Prefix.ProbeResetLN.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p with
  | launch p => exact probe_label_ne_lo3 (.north (.lo (!p) .head 3)) s
  | _ =>
    intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell, labelSpell, northPortSpell, northBase]
        at hc ⊢
    simpa [String.toList_append] using hc

/-- All retained reset roles use reset ports or the separate PROBE launch. -/
theorem probe_reset_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨r,_,rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  intro hf
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r zm).map
    Tile.Construction.Prefix.ProbeResetLN.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_reset_port_ne_lo3 l s hl

private theorem seal_port_ne_lo3 (p : Tile.Construction.Prefix.SealLN.Port) (s : State) :
    Tile.Construction.Prefix.SealLN.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p with
  | launch => exact probe_label_ne_lo3 (.north (.lo false .head 3)) s
  | _ =>
    intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
        Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.returnExit, labelSpell, northPortSpell, northBase]
        at hc ⊢
    simpa [String.toList_append] using hc

/-- Seal roles use a private namespace and PROBE's source launch, never Q6SER LO3. -/
theorem seal_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.SealLN.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
  intro hf
  change (Tile.Construction.Prefix.SealLN.typedFaces r zm).map
      Tile.Construction.Prefix.SealLN.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact seal_port_ne_lo3 l s hl

private theorem return_port_ne_lo3 (p : Tile.Construction.Prefix.Return.Port) (s : State) :
    Tile.Construction.Prefix.Return.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  cases p <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab, labelSpell, northPortSpell, northBase]
                  at hc ⊢; simpa [String.toList_append] using hc)

/-- Periodic-return constructor ports are separated by their return namespace. -/
theorem return_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Return.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
  obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
  intro hf
  change (Tile.Construction.Prefix.Return.typedFaces r zm).map
      Tile.Construction.Prefix.Return.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact return_port_ne_lo3 l s hl

private theorem namespace_reset_ne_lo3 (l : String) (s : State) :
    Tile.Construction.Prefix.WorkingReset.namespaceReset l ≠
        labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset, labelSpell, northPortSpell,
      northBase] at hc ⊢
  simpa [String.toList_append] using hc

private theorem reset_first_ne_lo3 (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.firstLabel p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p <;> first
    | exact namespace_reset_ne_lo3 _ s
    | (intro he
       have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
           Tile.Construction.Prefix.WorkingReset.resetEntry, labelSpell, northPortSpell, northBase]
           at hc ⊢
       simpa [String.toList_append] using hc)

private theorem reset_final_ne_lo3 (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.finalLabel p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p <;> first
    | exact namespace_reset_ne_lo3 _ s
    | (intro he
       have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
           Tile.Construction.Prefix.WorkingReset.returnEntry, labelSpell, northPortSpell, northBase]
           at hc ⊢
       simpa [String.toList_append] using hc)

/-- Arbitrary working-reset positions are excluded without inspecting a path index. -/
theorem reset_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.WorkingReset.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  change t ∈ Tile.Construction.Prefix.WorkingReset.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨r,hr⟩ := ht
  change Tile.Construction.Prefix.WorkingReset.faces r = t at hr
  subst t
  intro hf
  rcases r with ⟨p,i⟩ | b
  · dsimp only [Tile.Construction.Prefix.WorkingReset.faces,
      Tile.Construction.Prefix.WorkingReset.resetTile] at hf
    split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    all_goals first
      | exact reset_first_ne_lo3 _ s hf
      | exact namespace_reset_ne_lo3 _ s hf
      | exact reset_final_ne_lo3 _ s hf
  · change Tile.Construction.Prefix.WorkingReset.resetFork b zm = _ at hf
    cases b <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.resetFork] at hf; simp
                    [zm, Tile.Construction.Prefix.Return.zm, Tile.Construction.Prefix.Return.xp,
                    Tile.Construction.Prefix.Return.zp] at hf)
    all_goals exact reset_first_ne_lo3 _ s hf

private theorem leg_port_ne_lo3 (p : Tile.Construction.Labels.LegSource.Label) (s : State) :
    Tile.Construction.Labels.LegSource.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[4]?) he
  cases p <;> (dsimp only [Tile.Construction.Labels.LegSource.spell, labelSpell, northPortSpell,
                  northBase] at hc; simp [String.toList_append] at hc)
  case flow b => cases b <;> (dsimp only [Tile.Construction.Labels.LegSource.spell] at hc; simp
                              at hc)

private theorem leg_no_lo3 (r : Tile.Construction.Labels.LegSource.Role) (s : State) :
    Tile.Construction.Labels.LegSource.tile r zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  intro hf
  obtain ⟨l,hl⟩ := Tile.Construction.Labels.LegSource.tile_face r zm _ hf
  exact leg_port_ne_lo3 l s hl.symm

/-- Seed support and controller labels belong to LEG; both singleton roots
have blank downward faces. The source shape list is never enumerated. -/
theorem seed_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Seed.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact leg_no_lo3 r s
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r,_,rfl⟩ := hc
    exact leg_no_lo3 r s
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    simp [Tile.Construction.FrameZero.Seed.predecessorTile,
        Tile.Construction.Family.FamiliesSmall.mk, zm, xm, xp, ym, yp, zp]
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk, zm,
        xm, xp, ym, yp, zp]

#print axioms probe_label_ne_lo3
#print axioms probe_station_no_lo3
#print axioms probe_reset_no_lo3
#print axioms seal_no_lo3
#print axioms return_no_lo3
#print axioms reset_no_lo3
#print axioms seed_no_lo3
end Tile.Construction.FrameZero.Lo3
