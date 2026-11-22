/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.Core
public import Tile.Construction.Prefix.ProbeLN
public import Tile.Construction.Prefix.ProbeResetLN

@[expose] public section


/-!
Source-level extension of the odd LN0 receiver classification to the actual
six-component Z10B core. The PROBE station summand is the repaired source
family, and its reset summand is the retained source-role restriction.

No frozen inventory rows or full-stock equality are used.
-/

set_option autoImplicit false

namespace Tile.Construction.Head.CoreLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Prefix.StationRouteReceivers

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
    (ht : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  have hm : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.fibre e
      (some (labelSpell (lnPort s))) := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hf⟩
  rw [Tile.Construction.Prefix.ProbeLN.probe_ln_fibre_empty s e] at hm
  exact Finset.notMem_empty t hm

/-- On the changed yp face, the exact #side0 suffix excludes LN. Every other
face is the original PROBE face. This covers the real replacement operation,
without treating a repaired tile as an unrepaired stock member. -/
theorem sideZeroFork_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.stock) :
    Tile.Construction.Prefix.InventoryRepair.sideZeroFork t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hf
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
    (ht : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.stock) :
    Tile.Construction.FrameZero.Probe.repair t e ≠ some (labelSpell (lnPort s)) := by
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · exact sideZeroFork_ln_no_receiver s e t ht
  · exact probe_source_ln_no_receiver s e t ht

/-- Every actual repaired station tile is the repair of a source-generated
PROBE tile. No premise equating the two physical stocks is introduced. -/
theorem probe_repaired_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e ≠ _
  exact repair_ln_no_receiver s e _
    (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.Prefix.ProbeFamily.stringFamily
        i)

/-- The actual restricted reset stock inherits the established exclusion
through its proved source-subset map, including the retained launch roles. -/
theorem probe_reset_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) :=
  Tile.Construction.Prefix.ProbeResetLN.reset_ln_no_receiver s e t
    (Tile.Construction.FrameZero.Probe.reset_stock_subset ht)

private theorem fibre_empty_of_no_receiver (F : Tile.Construction.Family.Family String)
    (s : State) (e : Direction 3)
    (h : ∀ t : PhysicalTile 3 String, t ∈ F.stock →
      t e ≠ some (labelSpell (lnPort s))) :
    F.fibre e (some (labelSpell (lnPort s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  exact h t hm hf

theorem probe_repaired_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre e
      (some (labelSpell (lnPort s))) = ∅ :=
  fibre_empty_of_no_receiver _ s e (probe_repaired_ln_no_receiver s e)

theorem probe_reset_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Probe.resetFamily.fibre e
      (some (labelSpell (lnPort s))) = ∅ :=
  fibre_empty_of_no_receiver _ s e (probe_reset_ln_no_receiver s e)

/-- Exact LN0 receiver fibre in all six summands of the actual Z10B core.
The unique physical receiver is the source odd-station LN tile. -/
theorem core_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.FrameZero.Core.coreFamily.fibre xm
      (some (labelSpell (lnPort s))) =
        {physicalSpell (readerTile true s b .ln)} := by
  have hworking := fibre_empty_of_no_receiver Tile.Construction.Prefix.WorkingReset.family s xm
    (Tile.Construction.Prefix.StringLN.reset_ln_no_receiver s xm)
  have hreturn := fibre_empty_of_no_receiver Tile.Construction.Prefix.Return.family s xm
    (Tile.Construction.Prefix.StringLN.return_ln_no_receiver s xm)
  have hseal := fibre_empty_of_no_receiver Tile.Construction.Prefix.SealLN.family s xm
    (Tile.Construction.Prefix.SealLN.seal_ln_no_receiver s xm)
  simp only [Tile.Construction.FrameZero.Core.coreFamily,
      Tile.Construction.Family.Family.fibre_union,
    Tile.Construction.Prefix.StringLN.string_ln_fibre s b, hworking, hreturn, hseal,
    probe_repaired_ln_fibre_empty, probe_reset_ln_fibre_empty, Finset.union_empty]

end Tile.Construction.Head.CoreLN
