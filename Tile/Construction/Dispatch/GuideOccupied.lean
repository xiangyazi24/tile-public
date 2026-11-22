/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.GuideOccupied

/-!
# The station guides and the extra behind a registered dispatch CBP return are earlier cells

The dispatch analogue of `Tile.Construction.Select.GuideOccupied`.  A dispatch CBP phase of root
`root` runs its stations (`cbpStation root phase column trace`), the extra (`cbpExtra`) and the
keyed return (`cbpReturn`).  From the corrected tower alone:

* `station_anc`: below a registered dispatch station of column `c` every column `j < c` of the
  same root and phase has a registered last-slot station (parents: `SourceGraph.serial`,
  `pending` (same column), `join cbpNext` (previous column's last slot); `cbpPhase` and
  `selectDispatch` enter column `0`);
* `return_anc`: below a registered extra or return of exit `exit`, every column
  `j ≤ exit.column` has one, and below a return there is a registered extra of the same exit;
* `guide_mem_prior`: the guide `(31,8,6)` of a last-slot station is one of its source-earlier
  cells, hence (`prior_cells_earlier`) the cell of an occurrence of smaller rank.
-/

set_option autoImplicit false

namespace Tile.Construction.Dispatch.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Tower.EntryAncestry
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin
    EntryRef CbpColumn)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- A registered last-slot dispatch station of column `j` of phase `phase` of `root`. -/
def DLast (T : Tower raw n) (root : Root) (phase j : Nat) : Prop :=
  ∃ (d : Occurrence) (ph : Fin (root.content.n + 1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col),
    Reg T (.dispatch d : AuthSource code hcode hseed) ∧ d.source = .cbpStation root ph col tr ∧
    ph.val = phase ∧ col.val = j ∧ d.index.val + 1 = d.source.moves.length

/-- **Dispatch station ancestry.** -/
theorem station_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (d : Occurrence), (T.1 a ha).source = .dispatch d →
      ∀ (root : Root) (ph : Fin (root.content.n + 1))
        (col : Fin (root.phaseWord ph.val).bits.length)
        (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
          (root.phaseWord ph.val).bits col),
        d.source = .cbpStation root ph col tr →
      ∀ j, j < col.val → DLast T root ph.val j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk d hs root ph col tr hd j hj
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | selectDispatch before choice _ root' phase' column' trace' piece body last word sender job
        version anchor side parity frame phaseZero columnZero first pending =>
      rw [piece] at hd
      cases hd
      omega
    | dispatch before _ edge =>
      rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refine, choice⟩ |
        ⟨join, last, first, choice⟩ | ⟨branch⟩
      · exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph col tr
          (source.trans hd) j hj
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at refine
        split at refine
        next root₀ ph₀ col₀ tr₀ root' ph' col' tr' hb hc =>
          rw [hd] at hc
          cases hc
          obtain ⟨hroot, hph, hcol, -⟩ := refine
          subst hroot
          have hph' : ph₀ = ph := Fin.ext hph
          subst hph'
          exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root₀ ph₀ col₀ tr₀ hb j
            (by omega)
        · exact refine.elim
      · obtain ⟨bs, hb⟩ : ∃ bs, before.source = bs := ⟨_, rfl⟩
        rw [hd, hb] at join
        cases join with
        | cbpNext _ _ c _ before' _ column control written =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (column ▸ hj) with hlt | heq
          · exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph c before' hb j hlt
          · exact ⟨before, ph, c, before', ⟨p, _, hps⟩, hb, rfl, heq.symm, last⟩
        | cbpPhase _ _ next exit key step output c first trace =>
          omega
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at branch
        split at branch
        next _ _ _ _ _ _ h2 =>
          rw [hd] at h2
          cases h2
        · exact branch.elim

/-- **Dispatch extra/return ancestry.** -/
theorem return_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (d : Occurrence), (T.1 a ha).source = .dispatch d →
      ∀ (root : Root) (ph : Fin (root.content.n + 1))
        (exit : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
          (root.phaseStart ph.val)) (key : exit.key = root.phaseKey ph.val),
        (d.source = .cbpExtra root ph exit key ∨ d.source = .cbpReturn root ph exit key) →
      (∀ j, j ≤ exit.column.val → DLast T root ph.val j) ∧
      (d.source = .cbpReturn root ph exit key →
        ∃ e : Occurrence, Reg T (.dispatch e : AuthSource code hcode hseed) ∧
          e.source = .cbpExtra root ph exit key) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk d hs root ph exit key hd
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | selectDispatch before choice _ root' phase' column' trace' piece body last word sender job
        version anchor side parity frame phaseZero columnZero first pending =>
      rw [piece] at hd
      rcases hd with hd | hd <;> cases hd
    | dispatch before _ edge =>
      rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refine, choice⟩ |
        ⟨join, last, first, choice⟩ | ⟨branch⟩
      · have h := ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph exit key
          (by rw [source]; exact hd)
        refine ⟨h.1, fun hr => h.2 (source.trans hr)⟩
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at refine
        split at refine
        next _ _ _ _ _ _ _ _ _ hc =>
          rcases hd with hd | hd <;> rw [hd] at hc <;> cases hc
        · exact refine.elim
      · obtain ⟨bs, hb⟩ : ∃ bs, before.source = bs := ⟨_, rfl⟩
        rcases hd with hd | hd
        · rw [hd, hb] at join
          cases join with
          | cbpReset =>
            refine ⟨fun j hj => ?_, fun h => by rw [hd] at h; cases h⟩
            rcases Nat.lt_or_eq_of_le hj with hlt | heq
            · exact station_anc T (history.rank p) p _ rfl before hps root ph exit.column
                exit.trace hb j hlt
            · exact ⟨before, ph, exit.column, exit.trace, ⟨p, _, hps⟩, hb, rfl, heq.symm, last⟩
        · rw [hd, hb] at join
          cases join with
          | cbpBody =>
            have h := ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph exit key (Or.inl hb)
            exact ⟨h.1, fun _ => ⟨before, ⟨p, _, hps⟩, hb⟩⟩
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at branch
        split at branch
        next _ _ _ _ _ _ h2 =>
          rcases hd with hd | hd <;> rw [hd] at h2 <;> cases h2
        · exact branch.elim

/-- The guide of a last-slot dispatch station is one of its source-earlier cells. -/
theorem guide_mem_prior (d : Occurrence) (root : Root) (ph : Fin (root.content.n + 1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (hd : d.source = .cbpStation root ph col tr)
    (hlast : d.index.val + 1 = d.source.moves.length) :
    (root.phaseFrame ph.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length
          col.val) (Tile.Construction.Select.Select.pos 31 8 6)) ∈
      (AuthSource.dispatch d : AuthSource code hcode hseed).prior := by
  obtain ⟨x, hx, hx1⟩ := Tile.Construction.Select.GuideOccupied.guide_slot root.side
      (root.phaseParity ph.val)
    tr.row.b tr.row.bp
  change _ ∈ (d.source.moves.take d.index.val).map fun m => d.frame.place m.1
  have hframe : d.frame = root.phaseFrame ph.val := by
    unfold Occurrence.frame
    rw [hd]
    rfl
  rw [hframe]
  have hlen : d.source.moves.length =
      ((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).length := by
    rw [hd]
    simp [SourcePiece.moves]
  have hidx : d.index.val = ((cbpData root.side (root.phaseParity ph.val)).slots
      tr.row.b tr.row.bp).length - 1 := by omega
  rw [hidx]
  generalize hm : d.source.moves = M at hlen
  rw [hd] at hm
  simp only [SourcePiece.moves] at hm
  rw [← hm, ← List.map_take, List.map_map, ← List.dropLast_eq_take]
  exact List.mem_map.mpr ⟨x, hx, by simp [hx1]⟩

end

end Tile.Construction.Dispatch.GuideOccupied

#print axioms Tile.Construction.Dispatch.GuideOccupied.station_anc
#print axioms Tile.Construction.Dispatch.GuideOccupied.return_anc
#print axioms Tile.Construction.Dispatch.GuideOccupied.guide_mem_prior
