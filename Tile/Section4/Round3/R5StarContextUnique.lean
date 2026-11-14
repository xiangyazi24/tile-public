/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarReceiverIdentity

/-! # Receiver-context identity in every actual history, finite or omega

`docs/r5-colored-one-step-proof.md` §5 item 1 cites
`R5StarReceiverIdentity.context_unique`, which is stated for a finite `PlacementRun`.
`ColoredScript` quantifies over every `LineageCertificate`, whose history may be
`.omega` (cold review the source analysis §6.1). This module removes the finiteness restriction:

* `occurrence_eq_of_position`: in every `SourceHistory` (finite or omega) two noninitial
  occurrences at one physical site are equal. The omega case restricts both occurrences
  to the common finite prefix `trace.prefixRun (a + b + 1)`, whose positions are
  pairwise distinct (`System.positions_nodup`);
* `context_unique_any`: receiver material of two contexts with the same receiver block
  and side belongs to one context, in every actual history. The proof is the finite one,
  with `occurrence_eq_of_position` in place of the finite site lemma. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarContextUnique
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarReceiverIdentity
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **One site, one occurrence**, in every actual history. For an omega history both
occurrences lie in the finite prefix of length `a + b + 1`, a genuine placement run. -/
theorem occurrence_eq_of_position {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) {a b : history.NonseedOccurrence}
    (h : (history.placement a).position = (history.placement b).position) : a = b := by
  cases history with
  | finite placements run => exact finite_occurrence_eq_of_position h
  | omega src trace finish_eq =>
    change Nat at a b
    change (trace.placement a).position = (trace.placement b).position at h
    have hnodup := (trace.prefixRun (a + b + 1)).positions_nodup (simulator code hcode hseed)
    have hlen : ∀ i, i < a + b + 1 →
        i < ((trace.prefixPlacements (a + b + 1)).map System.Placement.position).length := by
      intro i hi
      rw [List.length_map, System.OmegaCausalProjection.OmegaPlacementTrace.length_prefixPlacements]
      exact hi
    have hget : ∀ i (hi : i < a + b + 1),
        ((trace.prefixPlacements (a + b + 1)).map System.Placement.position).get
          ⟨i, hlen i hi⟩ = (trace.placement i).position := by
      intro i hi
      rw [List.get_eq_getElem, List.getElem_map]
      unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
      rw [List.getElem_ofFn]
    have heq := (List.Nodup.get_inj_iff hnodup).mp
      ((hget a (by omega)).trans (h.trans (hget b (by omega)).symm))
    exact congrArg Fin.val heq

/-- **Context identity in every actual history.** Receiver material of two contexts
with the same receiver block and side belongs to the same context: their HEADs sit at
one site (`headPosition_eq`), hence are one occurrence, whose registration is a single
source value. -/
theorem context_unique_any {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    {o₁ o₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code} {r₁ : ReceiverRole hcode hseed c₁}
    {r₂ : ReceiverRole hcode hseed c₂}
    (h₁ : (ancestry.registration o₁).source = .receiver c₁ r₁)
    (h₂ : (ancestry.registration o₂).source = .receiver c₂ r₂)
    (hr : c₁.receiver = c₂.receiver) (hs : c₁.side = c₂.side) : c₁ = c₂ := by
  obtain ⟨a,-,⟨col₁,idx₁,ha,-⟩,-,hpa,-⟩ := receiver_head_root ancestry h₁
  obtain ⟨b,-,⟨col₂,idx₂,hb,-⟩,-,hpb,-⟩ := receiver_head_root ancestry h₂
  have hab : a = b := occurrence_eq_of_position history
    (hpa.trans ((headPosition_eq hr hs).trans hpb.symm))
  subst hab
  rw [ha] at hb
  simp only [AuthSource.receiver.injEq] at hb
  exact hb.1

#print axioms occurrence_eq_of_position
#print axioms context_unique_any

end
end Tile.Section4.Round3.R5StarContextUnique
