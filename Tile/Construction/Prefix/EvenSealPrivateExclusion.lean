/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Actual retained even-seal family excludes the four private CHAIN heads.
   Uses the selected, verbatim constructor prefix at the original Q6E path.
   No omitted Lo3 theorem is used. -/
module
public import Tile.Construction.Prefix.Lo3PrefixEven
public import Tile.Construction.Odd.StationLabelGrammar
public import Tile.Construction.Probe.PrivateGrammar
public import Tile.Construction.Family.LabelOwnershipCore

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.Prefix.Q6EPrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Lo3PrefixEven
open Tile.Construction.Odd.StationPrivateExclusion (QueryHead SpellingHead)

private def evenSealCut : QueryHead → Nat
  | .oddSeal => 14 | _ => 11

private def directEvenCut : QueryHead → Nat
  | .oddSeal => 11 | .directReturn => 26 | _ => 13

private def prefixSep (pre : String) (cut : QueryHead → Nat) (q : QueryHead) : Bool :=
  decide (cut q < pre.toList.length ∧ cut q < q.text.toList.length ∧
    pre.toList[cut q]? ≠ q.text.toList[cut q]?)

private theorem evenSealSep (q : QueryHead) :
    prefixSep "c43-r1-Q6SEAL-even[" evenSealCut q = true := by
  cases q <;> decide

private theorem directEvenSep (q : QueryHead) :
    prefixSep "c43-r1-Q6SER-direct-return-even[" directEvenCut q = true := by
  cases q <;> decide

private theorem separated_prefix_ne (pre extra : String) (cut : QueryHead → Nat)
    (j k : Fin 4) (q : QueryHead) (tail : String)
    (h : prefixSep pre cut q = true) :
    Tile.Construction.Frames.Frozen.label j (pre ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  have hc : cut q < pre.toList.length ∧ cut q < q.text.toList.length ∧
      pre.toList[cut q]? ≠ q.text.toList[cut q]? := of_decide_eq_true h
  exact Tile.Construction.Odd.StationPrivateExclusion.framed_prefix_ne _ _ _ _ j k _
    hc.1 hc.2.1 hc.2.2

private theorem evenSeal_ne (extra : String) (j k : Fin 4) (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j ("c43-r1-Q6SEAL-even[" ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) :=
  separated_prefix_ne _ _ evenSealCut j k q tail (evenSealSep q)

private theorem launch_ne_private (j k : Fin 4) (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (sealSpell .launch) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  change Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo true .head 3))) ≠ _
  rw [QueryHead.text_eq_qprefix, String.append_assoc]
  exact Tile.Construction.Probe.PrivateExclusion.labelSpell_ne_q
    (.north (.lo true .head 3)) j k (q.qtail ++ tail)

/-- Every actual retained seal port, including the two public boundaries and
the real PROBE launch, is classified before any role or tile enumeration. -/
theorem sealSpell_ne_private (p : Tile.Construction.Prefix.SealLN.Port) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (sealSpell p) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  cases p with
  | edge ph i =>
      have hs : sealSpell (.edge ph i) = "c43-r1-Q6SEAL-even[" ++
          ("c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++
            toString i ++ "]]") := by
        change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
          Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]" = _
        rw [show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," : String) =
          "c43-r1-Q6SEAL-even[" ++ "c43-r1-edge[Q6SEAL," from rfl]
        simp only [String.append_assoc]
      rw [hs]
      exact evenSeal_ne _ j k q tail
  | forkIn => exact evenSeal_ne "c43-r1-Q6SEAL[fork-in]]" j k q tail
  | continuePort => exact evenSeal_ne "c43-r1-Q6SEAL[continue]]" j k q tail
  | stopPort => exact evenSeal_ne "c43-r1-Q6SEAL[stop]]" j k q tail
  | originalReset =>
      obtain ⟨ha, hb, he⟩ :=
          Tile.Construction.Odd.StationPrivateExclusion.spellingHead_separates .reset q
      exact Tile.Construction.Odd.StationPrivateExclusion.framed_prefix_ne
        SpellingHead.reset.text q.text "eset-start[e,Q6SER-complete]" tail
        j k _ ha hb he
  | directReturn =>
      exact separated_prefix_ne "c43-r1-Q6SER-direct-return-even[" "to-q0]"
        directEvenCut j k q tail (directEvenSep q)
  | launch =>
      exact launch_ne_private j k q tail

/-- This is the actual production retained-role family. Its cap starts at15
and its head omits the removed final role; neither role restriction is relaxed. -/
theorem seal_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j sealFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Frames.Frozen.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  change ((sealTypedFaces r _).map sealSpell).map (Tile.Construction.Frames.Frozen.label j) =
      _ at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact sealSpell_ne_private p j k q tail he

end Tile.Construction.Prefix.Q6EPrivateExclusion
#print axioms Tile.Construction.Prefix.Q6EPrivateExclusion.sealSpell_ne_private
#print axioms Tile.Construction.Prefix.Q6EPrivateExclusion.seal_fibre_empty
