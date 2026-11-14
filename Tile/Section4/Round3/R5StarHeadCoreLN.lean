/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralCore
public import Tile.Section4.Round3.Q6StructuralProbeLN
public import Tile.Section4.Round3.Q6StructuralProbeResetLN

@[expose] public section


/-!
Source-level extension of the odd LN0 receiver classification to the actual
six-component Z10B core. The PROBE station summand is the repaired source
family, and its reset summand is the retained source-role restriction.

No frozen inventory rows or full-stock equality are used.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadCoreLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling
open Q6StructuralStationRoute

/-- Both possible LN spellings retain the closing brackets of their source
namespace. This factors the symbolic state spelling rather than decoding it. -/
private theorem ln_closing_suffix (s : State) :
    ∃ pre : String, labelSpell (lnPort s) = pre ++ "]]" := by
  unfold lnPort
  split_ifs
  · exact ⟨"z9-down[z9-down[" ++ labelSpell (.north (.ln true s 0)), rfl⟩
  · exact ⟨"c43-r1-north[north17[base," ++
      ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
        toString (0 : Fin 2).val ++ "]"), rfl⟩

private theorem side_zero_last (l : String) :
    (l ++ "#side0").toList.reverse[0]? = some '0' := by
  rw [String.toList_append, List.reverse_append] <;> rfl

private theorem ln_last (s : State) :
    (labelSpell (lnPort s)).toList.reverse[0]? = some ']' := by
  obtain ⟨pre, hpre⟩ := ln_closing_suffix s
  rw [hpre, String.toList_append, List.reverse_append] <;> rfl

/-- The actual repair suffix cannot equal an LN port, independently of the
unmodified payload. Only the two final source characters are inspected. -/
theorem side_zero_suffix_ne_ln (l : String) (s : State) :
    l ++ "#side0" ≠ labelSpell (lnPort s) := by
  intro h
  have hc := congrArg (fun text : String => text.toList.reverse[0]?) h
  rw [side_zero_last, ln_last] at hc
  have hn := congrArg Char.toNat (Option.some.inj hc)
  change (48 : Nat) = 93 at hn
  cases hn

/-- Pointwise form of the existing unrepaired PROBE source exclusion. -/
theorem probe_source_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralProbeFamily.stringFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  have hm : t ∈ Q6StructuralProbeFamily.stringFamily.fibre e
      (some (labelSpell (lnPort s))) := Family.mem_fibre.mpr ⟨ht, hf⟩
  rw [Q6StructuralProbeLN.probe_ln_fibre_empty s e] at hm
  exact Finset.notMem_empty t hm

/-- On the changed yp face, the exact #side0 suffix excludes LN. Every other
face is the original PROBE face. This covers the real replacement operation,
without treating a repaired tile as an unrepaired stock member. -/
theorem sideZeroFork_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralProbeFamily.stringFamily.stock) :
    Q6InventoryRepair.sideZeroFork t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  unfold Q6InventoryRepair.sideZeroFork at hf
  split_ifs at hf
  · cases hp : t yp with
    | none => simp [hp] at hf
    | some l =>
      simp only [hp, Option.map_some, Option.some.injEq] at hf
      exact side_zero_suffix_ne_ln l s hf
  · exact probe_source_ln_no_receiver s e t ht hf

/-- The source repair preserves LN exclusion in both predicate branches. -/
theorem repair_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralProbeFamily.stringFamily.stock) :
    Z10BStructuralProbe.repair t e ≠ some (labelSpell (lnPort s)) := by
  unfold Z10BStructuralProbe.repair
  split_ifs
  · exact sideZeroFork_ln_no_receiver s e t ht
  · exact probe_source_ln_no_receiver s e t ht

/-- Every actual repaired station tile is the repair of a source-generated
PROBE tile. No premise equating the two physical stocks is introduced. -/
theorem probe_repaired_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.stationFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change Z10BStructuralProbe.repair
    (Q6StructuralProbeFamily.stringFamily.gen i) e ≠ _
  exact repair_ln_no_receiver s e _
    (Family.gen_mem_stock Q6StructuralProbeFamily.stringFamily i)

/-- The actual restricted reset stock inherits the established exclusion
through its proved source-subset map, including the retained launch roles. -/
theorem probe_reset_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.resetFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) :=
  Q6StructuralProbeResetLN.reset_ln_no_receiver s e t
    (Z10BStructuralProbe.reset_stock_subset ht)

private theorem fibre_empty_of_no_receiver (F : Family String)
    (s : State) (e : Direction 3)
    (h : ∀ t : PhysicalTile 3 String, t ∈ F.stock →
      t e ≠ some (labelSpell (lnPort s))) :
    F.fibre e (some (labelSpell (lnPort s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm, hf⟩ := Family.mem_fibre.mp ht
  exact h t hm hf

theorem probe_repaired_ln_fibre_empty (s : State) (e : Direction 3) :
    Z10BStructuralProbe.stationFamily.fibre e
      (some (labelSpell (lnPort s))) = ∅ :=
  fibre_empty_of_no_receiver _ s e (probe_repaired_ln_no_receiver s e)

theorem probe_reset_ln_fibre_empty (s : State) (e : Direction 3) :
    Z10BStructuralProbe.resetFamily.fibre e
      (some (labelSpell (lnPort s))) = ∅ :=
  fibre_empty_of_no_receiver _ s e (probe_reset_ln_no_receiver s e)

/-- Exact LN0 receiver fibre in all six summands of the actual Z10B core.
The unique physical receiver is the source odd-station LN tile. -/
theorem core_ln_fibre (s : State) (b : Bool) :
    Z10BStructuralCore.coreFamily.fibre xm
      (some (labelSpell (lnPort s))) =
        {physicalSpell (readerTile true s b .ln)} := by
  have hworking := fibre_empty_of_no_receiver Q6StructuralWorkingReset.family s xm
    (Q6StructuralStringLN.reset_ln_no_receiver s xm)
  have hreturn := fibre_empty_of_no_receiver Q6StructuralReturn.family s xm
    (Q6StructuralStringLN.return_ln_no_receiver s xm)
  have hseal := fibre_empty_of_no_receiver Q6StructuralSealLN.family s xm
    (Q6StructuralSealLN.seal_ln_no_receiver s xm)
  simp only [Z10BStructuralCore.coreFamily, Family.fibre_union,
    Q6StructuralStringLN.string_ln_fibre s b, hworking, hreturn, hseal,
    probe_repaired_ln_fibre_empty, probe_reset_ln_fibre_empty, Finset.union_empty]

/-- Receiver uniqueness for core-stock membership, with no foreign-family
coverage hypothesis. -/
theorem core_ln_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructuralCore.coreFamily.stock)
    (hf : t xm = some (labelSpell (lnPort s))) :
    t = physicalSpell (readerTile true s b .ln) := by
  have hm : t ∈ Z10BStructuralCore.coreFamily.fibre xm
      (some (labelSpell (lnPort s))) := Family.mem_fibre.mpr ⟨ht, hf⟩
  rw [core_ln_fibre s b] at hm
  exact Finset.mem_singleton.mp hm

/-- The odd HEAD instance used by the first exposed-contact certificate. -/
theorem core_head_ln_fibre (b : Bool) :
    Z10BStructuralCore.coreFamily.fibre xm
      (some (labelSpell (lnPort .head))) =
        {physicalSpell (readerTile true .head b .ln)} :=
  core_ln_fibre .head b

end Tile.Section4.Round3.R5StarHeadCoreLN
