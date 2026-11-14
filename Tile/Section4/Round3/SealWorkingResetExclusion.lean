/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- The actual retained Seal family cannot receive a working-reset wire.
   All source/query frames and the entire arbitrary private namespace are
   covered. -/
module
public import Tile.Section4.Round3.SealDirectReturnFibres
public import Tile.Section4.U4.OddStationQueryHeads
public import Tile.Section4.U4.ProbePrivateGrammar

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.Round3.SealWorkingResetExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Q6StructuralSealLN
open Q6StructuralWorkingReset (namespaceReset)

private theorem namespace_ne_reset (a l : String) (j k : Fin 4) :
    FrozenFrames.label j (oddNamespace a) ≠
      FrozenFrames.label k (namespaceReset l) := by
  have hs : oddNamespace a = "c43-r1-Q6SEAL-odd[" ++ (a ++ "]") :=
    String.append_assoc
  have ht : namespaceReset l = "c43-r1-Q6SER-working-reset[" ++ (l ++ "]") :=
    String.append_assoc
  rw [hs, ht]
  exact OddStationPrivateExclusion.framed_prefix_ne _ _ _ _ j k 11
    (by decide) (by decide) (by decide)

theorem spell_framed_ne_reset (p : Port) (l : String) (j k : Fin 4) :
    FrozenFrames.label j (spell p) ≠
      FrozenFrames.label k (namespaceReset l) := by
  cases p with
  | edge ph i | forkIn | continuePort | stopPort => exact namespace_ne_reset _ l j k
  | originalReset =>
      have ht : namespaceReset l = "c43-r1-Q6SER-working-reset[" ++ (l ++ "]") :=
        String.append_assoc
      rw [ht]
      simpa only [String.append_empty] using
        OddStationPrivateExclusion.framed_prefix_ne
          (spell .originalReset) "c43-r1-Q6SER-working-reset[" "" (l ++ "]") j k 7
          (by decide) (by decide) (by decide)
  | directReturn =>
      have ht : namespaceReset l = "c43-r1-Q6SER-working-reset[" ++ (l ++ "]") :=
        String.append_assoc
      rw [ht]
      simpa only [String.append_empty] using
        OddStationPrivateExclusion.framed_prefix_ne
          (spell .directReturn) "c43-r1-Q6SER-working-reset[" "" (l ++ "]") j k 13
          (by decide) (by decide) (by decide)
  | launch =>
      change FrozenFrames.label j
        (Q6StructuralProbeReader.labelSpell (.north (.lo false .head 3))) ≠ _
      have h := ProbePrivateExclusion.labelSpell_ne_q
        (.north (.lo false .head 3)) j k ("6SER-working-reset[" ++ l ++ "]")
      have hq : "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
          namespaceReset l := by
        change "c43-r1-Q" ++ ("6SER-working-reset[" ++ l ++ "]") =
          "c43-r1-Q6SER-working-reset[" ++ l ++ "]"
        rw [show ("c43-r1-Q6SER-working-reset[" : String) =
          "c43-r1-Q" ++ "6SER-working-reset[" from rfl]
        simp only [String.append_assoc]
      rw [hq] at h
      exact h

/-- Entire physical retained Seal source stock, including the patched cap0. -/
theorem seal_frozen_reset_fibre_empty (j k : Fin 4) (d : Direction 3) (l : String) :
    (FrozenFrames.family j family).fibre d
      (some (FrozenFrames.label k (namespaceReset l))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Family.mem_fibre.mp ht
  rw [FrozenFrames.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨r, rfl⟩ := (mem_stock_iff u).mp hu
  change ((typedFaces r _).map spell).map (FrozenFrames.label j) = _ at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact spell_framed_ne_reset p l j k he

end Tile.Section4.Round3.SealWorkingResetExclusion
#print axioms Tile.Section4.Round3.SealWorkingResetExclusion.spell_framed_ne_reset
#print axioms Tile.Section4.Round3.SealWorkingResetExclusion.seal_frozen_reset_fibre_empty
