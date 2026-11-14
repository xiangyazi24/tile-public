/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarAlignPaceDeterminism
import Tile.Section4.Round3.R5StarOriginalDispatchProgram
import Tile.Section4.Round3.R5StarPhysicalTrunkEq
import Tile.Section4.Round3.R5StarDeliveryPrefixStock

/-! # Same-path identity for old dispatch occurrences (AMB-PB, M3 §7.3)

Every registered DISPATCH occurrence (CBP station/extra/keyed return of every ALIGN/PACE
phase, every FUP piece, every FAN station, the FAN reset, the FAN head up to the chosen bay's
fork, the chosen bay's gate) of the sender `x` of a source selection `sel` is literally a
move of the dispatch trunk `trunkMoves sel.root bay`, hence of `pre sel bay fork`:

* `R5StarOriginalDispatchProgram.registered_prospective_original_program` and
  `R5StarPhysicalTrunkEq.trunkMoves_eq_of_original`: the occurrence's own root has the same
  canonical trunk as `sel.root`;
* `R5StarAlignPaceDeterminism`: every installed CBP column trace/exit of a phase is the
  canonical scan (the ALIGN/PACE active closures are deterministic), so the CBP pieces are
  the canonical ones;
* the FUP and FAN pieces are functions of the root alone.

The only dispatch occurrences not on the chosen trunk are the FAN head cells after the
chosen bay's fork and the gates of the other bays (`OffTrunk`, paper P17).
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDispatchSamePath
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0
open R5StarOutgoingSource (WordVersion EntryRef cbpData)
open R5StarOutgoingSource.Dispatch (Root SourcePiece CbpExit)
open R5StarDeliveryMoves (pieceMoves placed phaseMoves fanMoves trunkMoves)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Occurrences and their pieces -/

/-- An occurrence's move is the move at its index of its placed piece. -/
theorem move_eq_get (d : R5StarOutgoingSource.Dispatch.Occurrence) :
    (d.position, d.tile) = (pieceMoves d.source)[d.index.val]'(by
      simp only [pieceMoves, placed, List.length_map]; exact d.index.isLt) := by
  simp only [pieceMoves, placed, List.getElem_map]
  rfl

theorem move_mem (d : R5StarOutgoingSource.Dispatch.Occurrence) :
    (d.position, d.tile) ∈ pieceMoves d.source := by
  rw [move_eq_get]
  exact List.getElem_mem _

/-- The owner of a dispatch occurrence is the sender of its root. -/
theorem owner_eq (d : R5StarOutgoingSource.Dispatch.Occurrence) :
    d.owner = d.source.root.word.sender := by
  obtain ⟨_, _, src, _, _, _⟩ := d
  cases src <;> rfl

/-! ## 2. Pieces of the canonical trunk -/

section Trunk
variable (root : Root) (bay : Fin 3)

theorem phase_mem {m : R5StarDeliveryLinks.Move} (phase : Fin (root.content.n + 1))
    (h : m ∈ phaseMoves root phase) : m ∈ trunkMoves root bay := by
  unfold trunkMoves
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨phase, List.mem_finRange _, h⟩))

theorem fup_mem {m : R5StarDeliveryLinks.Move} (pass : Fin 9)
    (h : m ∈ R5StarDeliveryMoves.fupMoves root pass) : m ∈ trunkMoves root bay := by
  unfold trunkMoves
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨pass, List.mem_finRange _, h⟩))

theorem fan_mem {m : R5StarDeliveryLinks.Move} (h : m ∈ fanMoves root bay) :
    m ∈ trunkMoves root bay := by
  unfold trunkMoves
  exact List.mem_append_right _ h

theorem station_mem (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : R5StarOutgoingSource.CbpColumn root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits c) :
    pieceMoves (.cbpStation root phase c tr) ⊆ trunkMoves root bay := by
  intro m hm
  have he : pieceMoves (.cbpStation root phase c tr) =
      pieceMoves (.cbpStation root phase c (R5StarTrunkTraces.phaseTrace root phase c)) := by
    unfold pieceMoves
    rw [R5StarAlignPaceDeterminism.station_moves root phase c tr]
    rfl
  rw [he] at hm
  apply phase_mem root bay phase
  unfold phaseMoves
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨c, List.mem_finRange _, hm⟩))

theorem extra_mem (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    pieceMoves (.cbpExtra root phase ex key) ⊆ trunkMoves root bay := by
  intro m hm
  have he : pieceMoves (.cbpExtra root phase ex key) =
      pieceMoves (.cbpExtra root phase (R5StarTrunkTraces.phaseExit root phase) rfl) := by
    unfold pieceMoves
    rw [R5StarAlignPaceDeterminism.extra_moves root phase ex key]
    rfl
  rw [he] at hm
  apply phase_mem root bay phase
  unfold phaseMoves
  exact List.mem_append_left _ (List.mem_append_right _ hm)

theorem return_mem (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    pieceMoves (.cbpReturn root phase ex key) ⊆ trunkMoves root bay := by
  intro m hm
  have he : pieceMoves (.cbpReturn root phase ex key) =
      pieceMoves (.cbpReturn root phase (R5StarTrunkTraces.phaseExit root phase) rfl) := by
    unfold pieceMoves
    rw [R5StarAlignPaceDeterminism.return_moves root phase ex key]
    rfl
  rw [he] at hm
  apply phase_mem root bay phase
  unfold phaseMoves
  exact List.mem_append_right _ hm

end Trunk

/-! ## 3. The classification -/

/-- The dispatch occurrences that the chosen trunk toward `bay` omits: FAN head cells after
the chosen bay's fork, and the gates of the other bays (paper P17). -/
def OffTrunk (bay : Fin 3) (d : R5StarOutgoingSource.Dispatch.Occurrence) : Prop :=
  (∃ (root : Root) (live : root.fanFinalState = .done),
      d.source = .fanHead root live ∧ FanStructuralHeadBays.bayForkNat bay < d.index.val) ∨
  (∃ (root : Root) (live : root.fanFinalState = .done) (b : Fin 3),
      d.source = .fanGate root live b ∧ b ≠ bay)

/-- **Every dispatch occurrence is on the canonical trunk of its own root toward `bay`, or
is off-trunk.** -/
theorem mem_trunk_or_offTrunk (bay : Fin 3) (d : R5StarOutgoingSource.Dispatch.Occurrence) :
    (d.position, d.tile) ∈ trunkMoves d.source.root bay ∨ OffTrunk bay d := by
  have hmem := move_mem d
  obtain ⟨ref, parent, src, idx, choice, hch⟩ := d
  cases src with
  | cbpStation root phase c tr =>
    exact Or.inl (station_mem root bay phase c tr hmem)
  | cbpExtra root phase ex key =>
    exact Or.inl (extra_mem root bay phase ex key hmem)
  | cbpReturn root phase ex key =>
    exact Or.inl (return_mem root bay phase ex key hmem)
  | fupStation root pass c =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold R5StarDeliveryMoves.fupMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨c, List.mem_finRange _, hmem⟩)))
  | fupPrefix root pass =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold R5StarDeliveryMoves.fupMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  | fupSegment root pass s =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold R5StarDeliveryMoves.fupMoves
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨s, List.mem_finRange _, hmem⟩))
  | fupHead root pass =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold R5StarDeliveryMoves.fupMoves
    exact List.mem_append_right _ hmem
  | fanStation root c =>
    refine Or.inl (fan_mem root bay ?_)
    unfold fanMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨c, List.mem_finRange _, hmem⟩)))
  | fanReset root live =>
    refine Or.inl (fan_mem root bay ?_)
    unfold fanMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  | fanHead root live =>
    by_cases hi : idx.val ≤ FanStructuralHeadBays.bayForkNat bay
    · refine Or.inl (fan_mem root bay ?_)
      unfold fanMoves
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [move_eq_get]
      have hlt : idx.val < (pieceMoves (SourcePiece.fanHead root live)).length := by
        simp only [pieceMoves, placed, List.length_map]; exact idx.isLt
      have hlt2 : idx.val < ((pieceMoves (SourcePiece.fanHead root live)).take
          (FanStructuralHeadBays.bayForkNat bay + 1)).length := by
        rw [List.length_take]; omega
      have hin := List.getElem_mem hlt2
      rw [List.getElem_take] at hin
      exact hin
    · exact Or.inr (Or.inl ⟨root, live, rfl, Nat.lt_of_not_le hi⟩)
  | fanGate root live b =>
    by_cases hb : b = bay
    · subst hb
      refine Or.inl (fan_mem root b ?_)
      unfold fanMoves
      exact List.mem_append_right _ hmem
    · exact Or.inr (Or.inr ⟨root, live, b, rfl, hb⟩)

/-! ## 4. Same-path membership in the delivery prefix -/

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **Same-path identity for dispatch (membership form).** Every registered dispatch
occurrence of the sender `x` of a source selection is a move of `pre sel bay fork`, unless it
is a FAN head cell after the chosen bay's fork or another bay's gate. -/
theorem dispatch_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {d : R5StarOutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) :
    (d.position, d.tile) ∈ R5StarDeliveryPrefixStock.pre sel bay fork ∨ OffTrunk bay d := by
  have howner : d.source.root.word.sender = sel.root.word.sender := by
    rw [← owner_eq, hsender, sel.root_sender]
  obtain ⟨hw, hs, hp, hf⟩ :=
    R5StarOriginalDispatchProgram.registered_prospective_original_program cert sel o d hreg howner
  have htrunk := R5StarPhysicalTrunkEq.trunkMoves_eq_of_original _ _ hw hs hp hf bay
  rcases mem_trunk_or_offTrunk bay d with h | h
  · left
    rw [htrunk] at h
    unfold R5StarDeliveryPrefixStock.pre R5StarDeliveryMoves.delivery
    exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact Or.inr h

end
end Tile.Section4.Round3.R5StarDispatchSamePath

#print axioms Tile.Section4.Round3.R5StarDispatchSamePath.move_mem
#print axioms Tile.Section4.Round3.R5StarDispatchSamePath.mem_trunk_or_offTrunk
#print axioms Tile.Section4.Round3.R5StarDispatchSamePath.dispatch_mem_pre
