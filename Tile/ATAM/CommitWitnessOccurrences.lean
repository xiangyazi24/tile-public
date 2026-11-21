/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.CausalProjection
import Tile.Blocks.CommitWitness

/-!
# Chronological provenance of late-commit witness cells

A block-local late-commit witness is a finite family of positive cell
equalities in the final assembly.  This module connects those equalities to a
genuine finite `PlacementRun`: each expected witness tile was either already
present in the run's source or was placed at one definite chronological
occurrence.  The seal specialization is the interface later causal projections
use when choosing commit roots.

This layer proves provenance only.  It assumes no temperature, support
certificate, scheduler, or global reachability beyond the supplied run, and it
does not claim that a returned occurrence is a causal ancestor of another
event.  Those additional relations must be established by construction-specific
dependency certificates.
-/

namespace Tile
namespace Blocks
namespace CommitPattern
namespace LateCommitWitness

variable {d : ℕ} {Label TargetTile : Type*} [DecidableEq Label]
  {scale : ℕ+}

/-! ## From final witness equalities to run occurrences -/

/-- Every cell in a late-commit witness has exact source-or-history
provenance.  Block extraction turns the witness equality into a physical final
cell value, and `PlacementRun.start_value_or_exists_placement` identifies its
origin.  A list-membership index then restores the chronological occurrence,
without imposing any dependency or temperature condition. -/
theorem start_value_or_exists_occurrence
    (S : ATAM.System d Label)
    (P : CommitPattern d scale
      (ATAM.TileType d (ATAM.GluePort Label)) TargetTile)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (q : Geometry.Position d) (id : Fin P.targetCount)
    (h : Holds P (Blocks.extract scale finish.1 q) id)
    (cell : P.WitnessCell) :
    start.1 (Blocks.cellOf scale q (P.witnessOffset cell)) =
        some (P.witnessTile id cell) ∨
      ∃ occurrence : S.PlacementOccurrence placements,
        occurrence.placement.position =
            Blocks.cellOf scale q (P.witnessOffset cell) ∧
          occurrence.placement.tile = P.witnessTile id cell := by
  have hfinal :
      finish.1 (Blocks.cellOf scale q (P.witnessOffset cell)) =
        some (P.witnessTile id cell) := by
    simpa only [Blocks.extract_apply] using h cell
  rcases run.start_value_or_exists_placement S hfinal with
    hstart | ⟨placement, hmem, hposition, htile⟩
  · exact Or.inl hstart
  · obtain ⟨index, hindex, hget⟩ := List.mem_iff_getElem.mp hmem
    let occurrence : S.PlacementOccurrence placements := ⟨index, hindex⟩
    refine Or.inr ⟨occurrence, ?_, ?_⟩
    · simpa [occurrence, ATAM.System.PlacementOccurrence.placement, hget]
        using hposition
    · simpa [occurrence, ATAM.System.PlacementOccurrence.placement, hget]
        using htile

/-- If an expected witness tile was not already present in the source, then a
specific chronological occurrence placed it at its prescribed physical block
cell.  This eliminates the source alternative from
`start_value_or_exists_occurrence` but adds no vacancy or causal hypothesis. -/
theorem exists_occurrence_of_not_start_value
    (S : ATAM.System d Label)
    (P : CommitPattern d scale
      (ATAM.TileType d (ATAM.GluePort Label)) TargetTile)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (q : Geometry.Position d) (id : Fin P.targetCount)
    (h : Holds P (Blocks.extract scale finish.1 q) id)
    (cell : P.WitnessCell)
    (hnot : start.1 (Blocks.cellOf scale q (P.witnessOffset cell)) ≠
      some (P.witnessTile id cell)) :
    ∃ occurrence : S.PlacementOccurrence placements,
      occurrence.placement.position =
          Blocks.cellOf scale q (P.witnessOffset cell) ∧
        occurrence.placement.tile = P.witnessTile id cell := by
  rcases start_value_or_exists_occurrence S P run q id h cell with
    hstart | hoccurrence
  · exact (hnot hstart).elim
  · exact hoccurrence

/-- A seal absent from the source has one concrete placement occurrence in
the supplied run.  This named specialization makes the late seal available as
a future dependency root while deliberately asserting only chronological
provenance at this layer. -/
theorem exists_seal_occurrence_of_not_start_value
    (S : ATAM.System d Label)
    (P : CommitPattern d scale
      (ATAM.TileType d (ATAM.GluePort Label)) TargetTile)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (q : Geometry.Position d) (id : Fin P.targetCount)
    (h : Holds P (Blocks.extract scale finish.1 q) id)
    (hnot : start.1 (Blocks.cellOf scale q P.sealCell) ≠ some P.sealTile) :
    ∃ occurrence : S.PlacementOccurrence placements,
      occurrence.placement.position = Blocks.cellOf scale q P.sealCell ∧
        occurrence.placement.tile = P.sealTile := by
  simpa [witnessOffset, witnessTile] using
    (exists_occurrence_of_not_start_value S P run q id h
      (none : P.WitnessCell) hnot)

/-! ## Direct decoder-to-history interfaces -/

/-- A successful block decode exposes one identifier whose complete witness
has source-or-occurrence provenance at every indexed bit and at the seal.
This theorem composes the executable decoder extraction with the finite-run
history theorem; it does not add a dependency relation between the returned
occurrences. -/
theorem exists_id_with_occurrence_provenance_of_decode_eq_some
    (S : ATAM.System d Label)
    (P : CommitPattern d scale
      (ATAM.TileType d (ATAM.GluePort Label)) TargetTile)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (q : Geometry.Position d) {target : TargetTile}
    (hdecode : P.decode (Blocks.extract scale finish.1 q) = some target) :
    ∃ id : Fin P.targetCount,
      P.targetOf id = target ∧
      ∀ cell : P.WitnessCell,
        start.1 (Blocks.cellOf scale q (P.witnessOffset cell)) =
            some (P.witnessTile id cell) ∨
          ∃ occurrence : S.PlacementOccurrence placements,
            occurrence.placement.position =
                Blocks.cellOf scale q (P.witnessOffset cell) ∧
              occurrence.placement.tile = P.witnessTile id cell := by
  rcases exists_holds_of_decode_eq_some P hdecode with
    ⟨id, htarget, hholds⟩
  exact ⟨id, htarget, fun cell =>
    start_value_or_exists_occurrence S P run q id hholds cell⟩

/-- If the seal tile of a successfully decoded ordinary block was absent in
the source state, then the decoder determines an identifier and the supplied
physical history contains a concrete seal-placement occurrence for that
identifier.  Uniqueness within that supplied run is the separate theorem
below.  Construction-specific code can use this occurrence as a commit root
after separately proving its dependency edges. -/
theorem exists_seal_occurrence_of_decode_eq_some
    (S : ATAM.System d Label)
    (P : CommitPattern d scale
      (ATAM.TileType d (ATAM.GluePort Label)) TargetTile)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (q : Geometry.Position d) {target : TargetTile}
    (hdecode : P.decode (Blocks.extract scale finish.1 q) = some target)
    (hnot : start.1 (Blocks.cellOf scale q P.sealCell) ≠ some P.sealTile) :
    ∃ id : Fin P.targetCount,
      P.targetOf id = target ∧
      ∃ occurrence : S.PlacementOccurrence placements,
        occurrence.placement.position = Blocks.cellOf scale q P.sealCell ∧
          occurrence.placement.tile = P.sealTile := by
  rcases exists_holds_of_decode_eq_some P hdecode with
    ⟨id, htarget, hholds⟩
  exact ⟨id, htarget,
    exists_seal_occurrence_of_not_start_value S P run q id hholds hnot⟩

/-! ## Uniqueness at one physical witness cell -/

/-- Two occurrences claimed for one witness cell are equal.  Genuine
placement runs never reuse a physical position, so equality of both positions
with the prescribed block address identifies their chronological indices.
Tile equality is not needed for this uniqueness argument. -/
theorem occurrence_unique_for_witness_cell
    (S : ATAM.System d Label)
    (P : CommitPattern d scale
      (ATAM.TileType d (ATAM.GluePort Label)) TargetTile)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (q : Geometry.Position d) (cell : P.WitnessCell)
    {first second : S.PlacementOccurrence placements}
    (hfirst : first.placement.position =
      Blocks.cellOf scale q (P.witnessOffset cell))
    (hsecond : second.placement.position =
      Blocks.cellOf scale q (P.witnessOffset cell)) :
    first = second := by
  apply Fin.ext
  have hfirstBound : first.1 <
      (placements.map ATAM.System.Placement.position).length := by
    simp [first.2]
  have hsecondBound : second.1 <
      (placements.map ATAM.System.Placement.position).length := by
    simp [second.2]
  apply ((run.positions_nodup S).getElem_inj_iff
    (hi := hfirstBound) (hj := hsecondBound)).mp
  simpa [ATAM.System.PlacementOccurrence.placement] using
    hfirst.trans hsecond.symm

end LateCommitWitness
end CommitPattern
end Blocks
end Tile
