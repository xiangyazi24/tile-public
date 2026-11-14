/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDecorationReindex

/-!
# AdvanceCommit: a finite-past Commit moves to every later birth of the same history

Review the source analysis §6.4 (`AdvanceCommit`, the finite-past Commit transport leaf of the corrected
birth tower); `docs/r5-sender-fibre-proof.md` §2.2 (B8, WitnessPersist).

On one fixed history, an earlier atom of `p` is an earlier atom of every `c` with
`rank p < rank c` (`EarlierAtom.advance`: same reference, site and full tile; a birth
reference `m < rank p` stays `< rank c`), and every earlier atom of `c` is present in every
finite past of `c` (`earlierAtom_present`).  So a `DecoratedCommit history p b` moves to `c`
(`advanceCommit`): the exact witness is transferred to a finite past of `c`
(`R5StarWitnessTransfer.transfer`, same cells, branch and TAKE index), every dependency atom
is advanced, and the represented target tile is unchanged (`advanceCommit_targetTile`).
No arbitrary-state monotonicity of the representation and no ancestry is used.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarAdvanceCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarDecoderWitness

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier atom of `p` is an earlier atom of every later `c`, with the same reference,
site and full tile. -/
def _root_.Tile.Section4.Round3.R5StarHistory.SourceHistory.EarlierAtom.advance
    {p c : history.NonseedOccurrence} (h : history.rank p < history.rank c)
    (a : history.EarlierAtom p) : history.EarlierAtom c where
  ref := a.ref
  position := a.position
  tile := a.tile
  bound := a.bound
  earlier := by
    obtain ⟨ref, position, tile, bound, earlier⟩ := a
    cases ref with
    | seed q => trivial
    | birth n => exact lt_trans (show n < history.rank p from earlier) h

/-- **Every earlier atom of `c` is present in every finite past of `c`.** -/
theorem earlierAtom_present {c : history.NonseedOccurrence} (a : history.EarlierAtom c)
    (past : history.FinitePast c) : past.state.1 a.position = some a.tile := by
  obtain ⟨ref, position, tile, hbound, hearlier⟩ := a
  obtain ⟨state, prun⟩ := past
  change state.1 position = some tile
  cases ref with
  | seed q =>
    obtain ⟨rfl, hq⟩ := hbound
    exact prun.isSubconfiguration (simulator code hcode hseed) q tile hq
  | birth n =>
    change history.lookup n = some (position, tile) at hbound
    change n < history.rank c at hearlier
    obtain ⟨z, hz, zpos, ztile⟩ := R5StarBindingReindex.lookup_some history hbound
    have hmem := R5StarKeptHistory.placement_mem_placementsBefore history
      (a := z) (b := c) (by rw [hz]; exact hearlier)
    have := prun.final_value_of_mem (simulator code hcode hseed) hmem
    rw [zpos, ztile] at this
    exact this

/-- **AdvanceCommit (construction).** A decorated Commit of `p` for block `b` is a decorated
Commit of every later `c` for the same block: same target tile, same witness cells, every
dependency atom advanced. -/
def advanceCommit {p c : history.NonseedOccurrence} (h : history.rank p < history.rank c)
    {b : Position 2} (dc : DecoratedCommit history p b) : DecoratedCommit history c b := by
  let past := Classical.choice (history.finitePast_nonempty c)
  have keep : ∀ cell ∈ dc.commit.witness.cells, ∀ τ,
      Blocks.extract (ReprR5.blockScale code.tiles.length) dc.commit.past.state.1
          (Paper.GridLayout.slice.embed b) cell = some τ →
        Blocks.extract (ReprR5.blockScale code.tiles.length) past.state.1
          (Paper.GridLayout.slice.embed b) cell = some τ := by
    intro cell hcell τ hτ
    have member : dc.commit.witness.ContainsCell cell := by
      unfold ExactDecoderWitness.ContainsCell
      exact hcell
    obtain ⟨hpos, htile⟩ := R5StarDecorationReindex.commitAtom_spec dc cell member
    unfold FullAtomAt EarlierCommit.raw at htile
    rw [Blocks.extract_apply] at hτ ⊢
    rw [hpos] at htile
    rw [htile] at hτ
    cases hτ
    have hp := earlierAtom_present ((commitAtom dc cell member).advance h) past
    change past.state.1 (commitAtom dc cell member).position =
      some (commitAtom dc cell member).tile at hp
    rw [hpos] at hp
    exact hp
  let w := R5StarWitnessTransfer.transfer dc.commit.witness keep
  have hcells : w.cells = dc.commit.witness.cells :=
    R5StarWitnessTransfer.transfer_cells _ keep
  have mem : ∀ cell, w.ContainsCell cell → dc.commit.witness.ContainsCell cell := by
    intro cell m
    unfold ExactDecoderWitness.ContainsCell at m ⊢
    rw [hcells] at m
    exact m
  refine ⟨⟨past, dc.commit.targetTile, w⟩, ?_⟩
  unfold CommitDependencies
  exact {
    atom := fun cell m => (commitAtom dc cell (mem cell m)).advance h
    position_eq := fun cell m => (R5StarDecorationReindex.commitAtom_spec dc cell (mem cell m)).1
    tile_eq := fun cell m => by
      unfold FullAtomAt EarlierCommit.raw
      exact earlierAtom_present ((commitAtom dc cell (mem cell m)).advance h) past }

/-- The advanced Commit represents the same target tile. -/
theorem advanceCommit_targetTile {p c : history.NonseedOccurrence}
    (h : history.rank p < history.rank c) {b : Position 2} (dc : DecoratedCommit history p b) :
    (advanceCommit h dc).commit.targetTile = dc.commit.targetTile := rfl

/-- **AdvanceCommit** (review the source analysis §6.4, exact statement): on one history, every decorated
Commit of an occurrence moves to every strictly later occurrence with the same target tile. -/
theorem advance_commit (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (p c : history.NonseedOccurrence) (b : Position 2)
    (h : history.rank p < history.rank c) (dc : DecoratedCommit history p b) :
    ∃ dc' : DecoratedCommit history c b, dc'.commit.targetTile = dc.commit.targetTile :=
  ⟨advanceCommit h dc, advanceCommit_targetTile h dc⟩

end

#print axioms Tile.Section4.Round3.R5StarHistory.SourceHistory.EarlierAtom.advance
#print axioms earlierAtom_present
#print axioms advanceCommit
#print axioms advanceCommit_targetTile
#print axioms advance_commit

end Tile.Section4.Round3.R5StarAdvanceCommit
