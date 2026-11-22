/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.OwnClearance
import Tile.Construction.Intake.DeliveryPrefixCube
import Tile.Construction.Prefix.StationCellBounds

/-! # The SELECT continuation and the dispatch trunk miss every own receiver role

`docs/r5-m3-proof.md` §7.5 (source past versus future dispatch) and §7.2 (losing-side intake
versus source SELECT/dispatch), in the lane coordinates of the source's incoming lane.

Fix a receiver context `c` whose SELECT data are those of the source selection's TAKE
(`ScriptRole c sel.role`). SELECT's frame is the lane translated by `(0,17,0)`
(`Tile.Construction.Select.Clearance.selectFrame_lane`), and every dispatch frame is that frame
shifted.

* **Trunk** (`trunk_lane`): every AL/PA, FUP and FAN cell of the root is a lane point of
  height `≥ -1` at lane row `≥ 33`, below the centre row `17h+56` and west of `32L+17`.
* **Own roles** (`role_lane`): every receiver role of `c` is a CHAIN key (lane row `≤ 25`), a
  point of height `≤ -2` (PROBE/reset bodies, APEX, claim, RET), a Q6 cell (lane row `≤ 25`)
  or a C′/D′ cell (lane rows `13…21`).
* **SELECT continuation**: its stations are native even stations of the TAKE's word
  (`Tile.Construction.Select.OwnClearance.station_ne_receiver`); its extra and keyed return are lane
  points `(x, 17+y, z)` of the fixed return polylines
  (`Tile.Construction.Return.RetSep.cell_cases`). Against CHAIN the only template coincidences
  modulo the column pitch are `M` with the head handoff (one column apart, excluded since `M`
  columns are `≤ C`) and `HE` with a reset segment (excluded since `HE` sits at column `1` and
  segments at shifts `≥ 1`); against Q6 the high cells sit at column offsets `≤ 30` and row `25`
  only at height `≤ -2`.
* **Losing sides**: every cell above is in the source side's strict band, so it misses every
  non-claim intake role of another incoming side (`Tile.Construction.Intake.Bands.band_apart`).

All finite checks scan fixed geometric source polylines and templates only.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.DeliveryOwnReceiverApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.Bands Tile.Construction.Intake.OwnIntakeRet
open Tile.Construction.Intake.OwnIntakeCd Tile.Construction.Select.Clearance
  Tile.Construction.Select.OwnClearance
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)
open Tile.Construction.Intake.DeliveryMoves
open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-! ## 1. Fixed template facts -/

section Templates
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Passes.Out.BtermLiftJ (Pt)
open Tile.Construction.Return.RetSep (G0 G1 G2)

/-- Every cell of a CHAIN template polyline (`Tile.Construction.Intake.OwnIntakeCd.chainCorners`) is
at row `≤ 25`. -/
theorem chain_turns_row : ∀ n < 9, ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners n),
    c.2.1 ≤ 25 := by
  decide +kernel

/-- Every CHAIN template cell is at template row `≤ 25`. -/
theorem chain_row_le (k : CKind) : ∀ t ∈ chainTmpl k, t.2.1 ≤ 25 :=
  fun _ ht => chain_turns_row (kindIdx k) (kindIdx_lt k) _ (tmpl_cell ht)

/-- Return polyline facts: height `≥ -1`, `x ∈ [-32,2]`, rows `2…25`; the low rows `≤ 7`
of `G0` are the tail columns `0,1` at height `≥ 0`; `G1`, `G2` start at row `8`. -/
theorem g0_facts : ∀ a ∈ G0, -1 ≤ a.2.2 ∧ a.2.2 ≤ 11 ∧ -32 ≤ a.1 ∧ a.1 ≤ 1 ∧ 2 ≤ a.2.1 ∧ a.2.1 ≤
    25 ∧
    (a.2.1 ≤ 7 → (a.1 = 0 ∨ a.1 = 1) ∧ 0 ≤ a.2.2) := by decide
theorem g1_facts : ∀ a ∈ G1, -1 ≤ a.2.2 ∧ a.2.2 ≤ 11 ∧ -32 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤
    25 := by
  decide
theorem g2_facts : ∀ a ∈ G2, -1 ≤ a.2.2 ∧ a.2.2 ≤ 11 ∧ -32 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤
    25 := by
  decide

/-- The CHAIN/return contacts modulo the column pitch. -/
def ContactB (k : CKind) (G : List Pt) (ok : CKind → ℤ → Bool) : Bool :=
  (chainTmpl k).all fun t => G.all fun a =>
    decide (t.2.1 = a.2.1 + 17 → t.2.2.1 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      ok k (t.1 - a.1 + 1) = true)

def ok0 (k : CKind) (d : ℤ) : Bool :=
  (decide (k = .M) && decide (d = 32)) || (decide (k = .HE) && decide (d = -32))
def ok1 (k : CKind) (d : ℤ) : Bool := decide (k = .HE) && decide (d = -32)
def ok2 (_ : CKind) (_ : ℤ) : Bool := false

def okN0 (n : ℕ) (d : ℤ) : Bool :=
  (decide (n = 2) && decide (d = 32)) || (decide (n = 3) && decide (d = -32))
def okN1 (n : ℕ) (d : ℤ) : Bool := decide (n = 3) && decide (d = -32)
def okN2 (_ : ℕ) (_ : ℤ) : Bool := false

/-- The same contacts on the template polylines
(`Tile.Construction.Intake.OwnIntakeCd.chainCorners`), with the kind given by its number
(`Tile.Construction.Intake.OwnIntakeCd.kindIdx`: `M` is `2`, `HE` is `3`). -/
theorem contactN0 : ∀ n < 9, ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners n), ∀ a ∈ G0,
    t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      okN0 n (t.1 - a.1 + 1) = true := by
  decide +kernel
theorem contactN1 : ∀ n < 9, ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners n), ∀ a ∈ G1,
    t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      okN1 n (t.1 - a.1 + 1) = true := by
  decide +kernel
theorem contactN2 : ∀ n < 9, ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners n), ∀ a ∈ G2,
    t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      okN2 n (t.1 - a.1 + 1) = true := by
  decide +kernel

theorem ok0_eq (k : CKind) (d : ℤ) : ok0 k d = okN0 (kindIdx k) d := by
  cases k <;> simp [ok0, okN0, kindIdx]
theorem ok1_eq (k : CKind) (d : ℤ) : ok1 k d = okN1 (kindIdx k) d := by
  cases k <;> simp [ok1, okN1, kindIdx]
theorem ok2_eq (k : CKind) (d : ℤ) : ok2 k d = okN2 (kindIdx k) d := by simp only [ok2, okN2]

/-- A contact check on the template polyline gives the check on the template entries
(`Tile.Construction.Intake.OwnIntakeCd.tmpl_cell`). -/
theorem contactB_of_N (k : CKind) (G : List Pt) (ok : CKind → ℤ → Bool) (okN : ℕ → ℤ → Bool)
    (hok : ∀ d, ok k d = okN (kindIdx k) d)
    (h : ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners (kindIdx k)), ∀ a ∈ G,
      t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
        okN (kindIdx k) (t.1 - a.1 + 1) = true) :
    ContactB k G ok = true := by
  simp only [ContactB, List.all_eq_true, decide_eq_true_eq]
  intro t ht a ha h1 h2 h3
  rw [hok]
  exact h _ (tmpl_cell ht) a ha h1 h2 h3

theorem contact0 (k : CKind) : ContactB k G0 ok0 = true :=
  contactB_of_N k G0 ok0 okN0 (ok0_eq k) (contactN0 (kindIdx k) (kindIdx_lt k))
theorem contact1 (k : CKind) : ContactB k G1 ok1 = true :=
  contactB_of_N k G1 ok1 okN1 (ok1_eq k) (contactN1 (kindIdx k) (kindIdx_lt k))
theorem contact2 (k : CKind) : ContactB k G2 ok2 = true :=
  contactB_of_N k G2 ok2 okN2 (ok2_eq k) (contactN2 (kindIdx k) (kindIdx_lt k))

end Templates

section Q6
/-- High Q6SER cells: from row `19` at height `≥ -1` the column offset is in `[-1,30]`;
from row `25` the height is `≤ -2` (the source station cells,
`Tile.Construction.Prefix.StationCellBounds.qgeom_cell`). -/
theorem q6_high {g : ℕ} (hg : g < 7) {u : Position 3}
    (hu : u ∈ Tile.Construction.Prefix.Q6serGen.qgeom g) :
    (19 ≤ u 1 → -1 ≤ u 2 → -1 ≤ u 0 ∧ u 0 ≤ 30) ∧ (25 ≤ u 1 → u 2 ≤ -2) ∧ u 1 ≤ 25 := by
  obtain ⟨-, -, h25, hhigh, hrow, -, -⟩ := Tile.Construction.Prefix.StationCellBounds.qgeom_cell hg
      hu
  exact ⟨hhigh, hrow, h25⟩

end Q6

/-! ## 2. Chain parts -/

section Parts
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Chain.Chain (mtail qtail wtail)

theorem mtail_le : ∀ (i : ℕ) (part : CKind × ℤ), part ∈ mtail i →
    (part.1 = .M → part.2 ≤ i) ∧ (part.1 = .HE → part.2 = 1)
  | 0, part, h => by
    simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  | i + 1, part, h => by
    simp only [mtail, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mtail_le i part h
      exact ⟨fun hk => by have := h1 hk; push_cast; omega, h2⟩

theorem qtail_kind : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ qtail c k →
    part.1 = .Q ∨ part.1 = .TC
  | 0, c, part, h => by
    simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  | k + 1, c, part, h => by
    simp only [qtail, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact qtail_kind k (c + 1) part h

theorem wtail_kind : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ wtail c k →
    part.1 = .W ∨ part.1 = .HS
  | 0, c, part, h => by
    simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  | k + 1, c, part, h => by
    simp only [wtail, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact wtail_kind k (c - 1) part h

/-- `M` columns are at most `C`, and `HE` sits at column `1`. -/
theorem parts_M_HE (C M : ℕ) (part : CKind × ℤ)
    (h : part ∈ ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)) : List (CKind × ℤ))) :
    (part.1 = .M → part.2 ≤ C) ∧ (part.1 = .HE → part.2 = 1) := by
  simp only [List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | h | h | h
  · simp
  · simp
  · exact mtail_le C part h
  · rcases qtail_kind C 2 part h with hk | hk <;> rw [hk] <;> simp
  · rcases wtail_kind M C part h with hk | hk <;> rw [hk] <;> simp

end Parts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 3. Own receiver roles in lane coordinates -/

section Roles
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Chain.Chain (mtail qtail wtail)

/-- The lane shape of an own receiver role: a CHAIN key, a point of height `≤ -2`, a Q6 cell
of a column `< C+2`, or a C′/D′ cell. -/
def RoleLane (n : ℕ) (q : Position 3) : Prop :=
  (∃ part ∈ ((.P, (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2) ::
      (.F, (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 1) ::
      (mtail (Tile.Construction.Model.PayloadScale.r5C n) ++
          (qtail 2 (Tile.Construction.Model.PayloadScale.r5C n) ++
        wtail (Tile.Construction.Model.PayloadScale.r5C n)
            (Tile.Construction.Model.PayloadScale.r5M n))) : List (CKind × ℤ)),
      ∃ t ∈ chainTmpl part.1, q 0 = 32 * part.2 + t.1 ∧ q 1 = t.2.1 ∧ q 2 = t.2.2.1) ∨
  q 2 ≤ -2 ∨
  (∃ g < 7, ∃ u ∈ Tile.Construction.Prefix.Q6serGen.qgeom g, ∃ j : ℕ, j <
      Tile.Construction.Model.PayloadScale.r5C n + 2 ∧
      q 0 = u 0 + 32 * (j : ℤ) ∧ q 1 = u 1 ∧ q 2 = u 2) ∨
  CdLane (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)
      (q 0) (q 1) (q 2)

theorem chainKey_lane (n : ℕ) (e : Tile.Construction.Probe.ScheduleIdx.IdxEntry)
    (he : e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)) :
    RoleLane n (Tile.Construction.Intake.LaneExtra.keyPos e.1) := by
  obtain ⟨part, hp, t, ht, hpt⟩ := chain_entry _ _ e he
  left
  refine ⟨part, hp, t, ht, ?_, ?_, ?_⟩ <;>
    simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
        Tile.Construction.Intake.LaneExtra.keyPos_1, Tile.Construction.Intake.LaneExtra.keyPos_2,
        hpt]

theorem completeS_roleLane (n : ℕ) {S : System 3 String} {s : Fin 4} {pl : S.Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n) (Tile.Construction.Seed.MacroSeedWord.seedProbe
          n)) :
    RoleLane n pl.position := by
  rcases completeS_chain_or_low n hmem with ⟨e, he, hpos⟩ | hz
  · rw [hpos]; exact chainKey_lane n e he
  · exact Or.inr (Or.inl (by omega))

/-- **Every own receiver role is a lane point of `RoleLane` shape.** -/
theorem role_lane (context : ReceiverContext code) (r : ReceiverRole hcode hseed context) :
    ∃ q : Position 3, r.move.1 = context.place q ∧ RoleLane code.tiles.length q := by
  cases r with
  | q6 column index =>
    show ∃ q, ((context.q6Moves column).get index).1 = _ ∧ _
    obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
      ⟨_,List.get_mem _ _,rfl⟩
    rw [← hmeq]
    unfold ReceiverContext.q6Moves at hm
    dsimp only at hm
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hg, hu⟩ := q6_piece_geom context.original.bits context.word_eq
      context.fields.fields_length column.val column.isLt hmv
    obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
    have hlen : context.original.bits.length = Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length + 2 := by
      rw [context.word_eq, ← receiverC_eq]
      exact context.fields.full_length
    have hcol : column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
      have := column.isLt; omega
    refine ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨g, hg, mv.1, hu, column.val, hcol, ?_, c1, c2⟩))⟩
    rw [c0]
  | chain index =>
    show ∃ q, (context.chainMoves.get index).1 = _ ∧ _
    obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
      ⟨_,List.get_mem _ _,rfl⟩
    rw [← hmeq]
    unfold ReceiverContext.chainMoves at hm
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
    simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
    have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
        (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map
          Prod.fst := List.mem_map_of_mem hmv
    rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
    obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
    obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
    have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
      rw [← hk, ← heq]
      funext i
      fin_cases i <;> rfl
    refine ⟨_, rfl, ?_⟩
    rw [hpt]
    exact chainKey_lane _ e he
  | probe row index =>
    show ∃ q, ((context.probeMoves hcode hseed row).get index).1 = _ ∧ _
    have hm := List.get_mem (context.probeMoves hcode hseed row) index
    unfold ReceiverContext.probeMoves at hm
    obtain ⟨pl,hpl,hpos⟩ := List.mem_map.mp hm
    unfold ReceiverContext.probeMoves
    rw [← hpos]
    have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
      have h := row.isLt
      simp only [ReceiverContext.height,receiverHeight_eq] at h
      rw [context.probe_eq,receiverProbe_eq,Tile.Construction.Intake.TailRuns.val_seedProbe]
      exact h
    have hmem := probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
    rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
      show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
          context.probe_eq,
      receiverProbe_eq] at hmem
    exact ⟨_, rfl, completeS_roleLane _ hmem⟩
  | reset row index =>
    show ∃ q, ((context.resetMoves hcode hseed row).get index).1 = _ ∧ _
    have hm := List.get_mem (context.resetMoves hcode hseed row) index
    unfold ReceiverContext.resetMoves at hm
    obtain ⟨pl,hpl,hpos⟩ := List.mem_map.mp hm
    unfold ReceiverContext.resetMoves
    rw [← hpos]
    have hrow := row.isLt
    simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq,context.probe_eq,
      receiverProbe_eq] at hpl
    simp only [ReceiverContext.height,receiverHeight_eq] at hrow
    rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
    have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
    exact ⟨_, rfl, completeS_roleLane _ hmem⟩
  | apex index =>
    obtain ⟨q, -, hz, hpos⟩ := apexClaim_far context (.apex index) (Or.inl ⟨index, rfl⟩)
    exact ⟨q, hpos, Or.inr (Or.inl (by omega))⟩
  | claim =>
    obtain ⟨q, -, hz, hpos⟩ := apexClaim_far context .claim (Or.inr rfl)
    exact ⟨q, hpos, Or.inr (Or.inl (by omega))⟩
  | ret index =>
    obtain ⟨en, hen, he⟩ := ret_site context index
    refine ⟨_, he, Or.inr (Or.inl ?_)⟩
    have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds (ret_cell_mem hen)
    simp only [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos,
      Tile.Construction.Return.Generated.cellPos_two, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    omega
  | cd index =>
    obtain ⟨c, hc, he⟩ := cd_site context index
    refine ⟨_, he, Or.inr (Or.inr (Or.inr ?_))⟩
    have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
            Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
      exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
          code.tiles.length)
    have hcd := cdLane_of _ c hc
    obtain ⟨cx, cy, cz⟩ := c
    simp only [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have e0 : 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length) +
        (-32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ)
          + cx) = cx := by omega
    simp only at hcd
    convert hcd using 1 <;> omega

end Roles

/-! ## 4. Lane points of the delivery prefix -/

/-- The trunk's lane shape. -/
def TrunkLane (n : ℕ) (q : Position 3) : Prop :=
  33 ≤ q 1 ∧ q 1 < 17 * hz n + 56 ∧ -1 ≤ q 2 ∧ q 0 ≤ 32 * Lz n + 17

/-- A trunk lane point is no own receiver role. -/
theorem trunk_not_role (n : ℕ) {q : Position 3} (ht : TrunkLane n q) : ¬RoleLane n q := by
  obtain ⟨h1, -, h2, -⟩ := ht
  rintro (⟨part, -, t, ht, -, hy, -⟩ | hz | ⟨g, hg, u, hu, j, -, -, hy, -⟩ | hcd)
  · have := chain_row_le part.1 t ht; omega
  · omega
  · have := (q6_high hg hu).2.2; omega
  · obtain ⟨-, hY, -⟩ := hcd; omega

/-- A trunk lane point is in the turned band of its side. -/
theorem trunk_band (context : ReceiverContext code) {q : Position 3}
    (ht : TrunkLane code.tiles.length q) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      context.place q = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (rotSide (opp context.side) u) :=
  lane_band context q ht.2.2.2 ht.2.1

/-- A turned band point of one side misses every non-claim intake role of another side. -/
theorem band_ne_losing (context other : ReceiverContext code) {p : Position 3}
    (hp : ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      p = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (rotSide (opp context.side) u))
    (r' : ReceiverRole hcode hseed other) (hrec : other.receiver = context.receiver)
    (hside : other.side ≠ context.side) (hi : IsIntake r') (hnc : ¬IsClaim r') :
    p ≠ r'.move.1 := by
  obtain ⟨u, hu, hp⟩ := hp
  obtain ⟨v, hv, hp'⟩ := intake_band other r' hi hnc
  rw [hrec] at hp'
  rw [hp, hp']
  intro he
  have hopp : opp context.side ≠ opp other.side := by
    intro h
    have := congrArg opp h
    rw [Tile.Construction.Model.ServiceInstallLayout.opp_opp,
        Tile.Construction.Model.ServiceInstallLayout.opp_opp] at this
    exact hside this.symm
  exact band_apart _ _ hopp u v hu hv (Tile.Construction.Intake.Bands.at_inj _ _ he)

/-! ## 5. Return cells -/

section Cells
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh routeM routeM_eq routeM_fst)
open Tile.Construction.Return.RetSep (G0 G1 G2 cell_cases)

/-- Return and handoff cells: height `-1…11`, `x ∈ [-33, 32(m+1)]`, rows `2…25`; the rows
`≤ 7` are the two tail columns `32(m+1)-1`, `32(m+1)` at height `≥ 0`. -/
theorem cell_facts (m : ℕ) (cl : Pt) (h : cl ∈ cellsM m ++ [headCell m]) :
    -1 ≤ cl.2.2 ∧ cl.2.2 ≤ 11 ∧ -33 ≤ cl.1 ∧ cl.1 ≤ 32 * ((m : ℤ) + 1) ∧
      2 ≤ cl.2.1 ∧ cl.2.1 ≤ 25 ∧
      (cl.2.1 ≤ 7 → (cl.1 = 32 * ((m : ℤ) + 1) - 1 ∨ cl.1 = 32 * ((m : ℤ) + 1)) ∧
        0 ≤ cl.2.2) := by
  rcases cell_cases m cl h with ⟨a, ha, rfl⟩ | ⟨k, hk1, hk2, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · obtain ⟨z0, z1, x0, x1, y0, y1, hlow⟩ := g0_facts a ha
    obtain ⟨ax, ay, az⟩ := a
    simp only [sh, Prod.mk_add_mk] at z0 z1 x0 x1 y0 y1 hlow ⊢
    push_cast
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun hy => ?_⟩
    obtain ⟨hx, hz⟩ := hlow (by omega)
    exact ⟨by omega, by omega⟩
  · obtain ⟨z0, z1, x0, x1, y0, y1⟩ := g1_facts a ha
    have hk : (k : ℤ) ≤ m := by exact_mod_cast hk2
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    obtain ⟨ax, ay, az⟩ := a
    simp only [sh, Prod.mk_add_mk] at z0 z1 x0 x1 y0 y1 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun hy => by omega⟩
  · obtain ⟨z0, z1, x0, x1, y0, y1⟩ := g2_facts a ha
    obtain ⟨ax, ay, az⟩ := a
    simp only [sh, Prod.mk_add_mk] at z0 z1 x0 x1 y0 y1 ⊢
    push_cast
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun hy => by omega⟩

variable {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4}
    {odd : Bool} {start : ℕ}

/-- Every keyed-return move is a return cell. -/
theorem return_cell (exit : CbpExit word side odd start) {C : ℕ} (hlen : word.bits.length = C + 2)
    {mv : StringMove} (hmv : mv ∈ exit.returnMoves) :
    ∃ cl ∈ cellsM (C + 1) ++ [headCell (C + 1)], mv.1 = P cl := by
  unfold CbpExit.returnMoves at hmv
  obtain ⟨mv0, hmv0, rfl⟩ := List.mem_map.mp hmv
  have hroute : mv0.1 ∈ (routeM (word.bits.length - 1)).map Prod.fst := by
    rw [routeM_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hmv0)
  rw [routeM_fst] at hroute
  obtain ⟨cl, hcl, hpc⟩ := List.mem_map.mp hroute
  have hm : word.bits.length - 1 = C + 1 := by omega
  rw [hm] at hcl
  exact ⟨cl, List.mem_append_left _ hcl, hpc.symm⟩

/-- The extra is the handoff head cell. -/
theorem extra_cell (exit : CbpExit word side odd start) {C : ℕ} (hlen : word.bits.length = C + 2)
    {mv : StringMove} (hmv : mv ∈ exit.extraMoves) :
    ∃ cl ∈ cellsM (C + 1) ++ [headCell (C + 1)], mv.1 = P cl := by
  unfold CbpExit.extraMoves at hmv
  rw [List.mem_singleton] at hmv
  subst hmv
  refine ⟨headCell (C + 1), List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  have hcol : exit.column.val = C + 1 := by have := exit.final; omega
  show Position.translate _ _ = _
  rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ exit.column.isLt, hcol]
  funext i
  fin_cases i <;>
    simp [headCell, sh, P, Tile.Checker.TreeStock.pos, Position.translate_apply] <;> ring

end Cells

/-! ## 6. The trunk is in the lane at rows `≥ 33` -/

section Trunk
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)
open Tile.Construction.Dispatch.Anchor (AnchoredRoot)
open Tile.Construction.Dispatch.Cube
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

/-- A lane point of trunk shape. -/
def LanePt (context : ReceiverContext code) (p : Position 3) : Prop :=
  ∃ q, TrunkLane code.tiles.length q ∧ p = context.place q

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (c : ReceiverContext code)
  (hf : root.frame = c.selectFrame hcode hseed)
include h hf

theorem root_point_lane (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        64)
    (h1 : 16 ≤ u 1 ∧ u 1 ≤ 17 * (root.content.n : ℤ) + 212)
    (h2 : -1 ≤ u 2 ∧ u 2 ≤ 80) : LanePt c (root.frame.place u) := by
  refine ⟨Position.translate ![0,17,0] u, ?_, by rw [hf, selectFrame_lane]⟩
  have hn := content_n_le h
  have hsc := scale_bound code.tiles.length
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hn' : (root.content.n : ℤ) ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    exact_mod_cast hn
  simp only [TrunkLane, Position.translate_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  unfold Lz hz
  rw [← hC]
  push_cast
  omega

theorem cbpStation_lane (phase : Fin (root.content.n+1))
    (col : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits col)
    {m : StringMove} (hm : m ∈ (SourcePiece.cbpStation root phase col trace).moves) :
    LanePt c ((root.phaseFrame phase.val).place m.1) := by
  have hc : col.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq col.isLt (phaseWord_length h phase.val)
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := cbp_slot_box _ _ _ _ hslot
  have hph := phase.isLt
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ col.isLt]
  apply root_point_lane h c hf <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cell_lane (phase : Fin (root.content.n+1)) (cl : Pt)
    (hcl : cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1) ++
      [headCell (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1)]) :
    LanePt c ((root.phaseFrame phase.val).place (P cl)) := by
  obtain ⟨z0, z1, x0, x1, y0, y1, -⟩ := cell_facts _ cl hcl
  have hph := phase.isLt
  unfold Root.phaseFrame
  rw [shift_place]
  obtain ⟨a, b, z⟩ := cl
  simp only at z0 z1 x0 x1 y0 y1
  push_cast at x1
  apply root_point_lane h c hf <;> simp [P, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpExtra_lane (phase : Fin (root.content.n+1))
    (exit : CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val) {m : StringMove}
    (hm : m ∈ (SourcePiece.cbpExtra root phase exit key).moves) :
    LanePt c ((root.phaseFrame phase.val).place m.1) := by
  obtain ⟨cl, hcl, he⟩ := extra_cell exit (phaseWord_length h phase.val) hm
  rw [he]; exact cell_lane h c hf phase cl hcl

theorem cbpReturn_lane (phase : Fin (root.content.n+1))
    (exit : CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val) {m : StringMove}
    (hm : m ∈ (SourcePiece.cbpReturn root phase exit key).moves) :
    LanePt c ((root.phaseFrame phase.val).place m.1) := by
  obtain ⟨cl, hcl, he⟩ := return_cell exit (phaseWord_length h phase.val) hm
  rw [he]; exact cell_lane h c hf phase cl hcl

theorem fup_point_lane (pass : Fin 9) (o : Position 3)
    {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
    (ho0 : 0 ≤ o 0 ∧ o 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 32)
    (ho1 : o 1 = 0) (ho2 : o 2 = 0)
    (he : -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18) :
    LanePt c ((root.fupFrame pass).place
      (Position.translate o (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry e).1)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 pass.val
  have hp := pass.isLt
  rw [fupFrame_place]
  apply root_point_lane h c hf <;>
    simp only [Pi.add_apply, Position.translate_apply, f0, f1, f2, ho1, ho2,
      Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_zero,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos_one,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_two,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;>
    simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fupStation_lane (pass : Fin 9) (col : Fin (root.fupWord pass).bits.length)
    {m : StringMove} (hm : m ∈ (SourcePiece.fupStation root pass col).moves) :
    LanePt c ((root.fupFrame pass).place m.1) := by
  have hc : col.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq col.isLt (fupWord_length h pass)
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if (root.fupWord pass).bits[col.val]'col.isLt then .st1 else .st0) := by
    cases hb : (root.fupWord pass).bits[col.val]'col.isLt <;> rw [hb] at he <;> exact he
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fup.All.fupDriver
      (root.fupParity pass))
    rfl rfl rfl _ _ col.isLt
  exact fup_point_lane h c hf pass _ ⟨by omega, by omega⟩ o1 o2 (fup_entry_box _ _ _ he')

theorem fupPrefix_lane (pass : Fin 9) {m : StringMove}
    (hm : m ∈ (SourcePiece.fupPrefix root pass).moves) :
    LanePt c ((root.fupFrame pass).place m.1) := by
  have hlen := fupWord_length h pass
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .pre :=
      he
  rw [columnOrigin_coords _ _ (by omega)]
  refine fup_point_lane h c hf pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;>
    simp [hlen] <;> omega

theorem fupSegment_lane (pass : Fin 9) (segment : Fin (root.fupWord pass).bits.length)
    {m : StringMove} (hm : m ∈ (SourcePiece.fupSegment root pass segment).moves) :
    LanePt c ((root.fupFrame pass).place m.1) := by
  have hlen := fupWord_length h pass
  have hs := segment.isLt
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if decide (segment.val = 0) then .segE else .segW) := by
    cases hb : decide (segment.val = 0) <;> rw [hb] at he <;> exact he
  set k := (root.fupWord pass).bits.length - 1 - segment.val with hkv
  have hk : (k : ℤ) + segment.val + 1 = (Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length : ℤ) + 2 := by
    have : k + segment.val + 1 = (root.fupWord pass).bits.length := by omega
    exact_mod_cast this.trans hlen
  have hor : ∀ i, (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
      k i =
      (k : ℤ) * (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).shift
          i :=
    fun i => Tile.Construction.Passes.Driver.Driver.origin_apply _ _ i
  refine fup_point_lane h c hf pass _ ⟨?_, ?_⟩ ?_ ?_ (fup_entry_box _ _ _ he') <;>
    rw [hor] <;> simp [Tile.Construction.Passes.Fup.Route.routeDriver,
                    Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> omega

theorem fupHead_lane (pass : Fin 9) {m : StringMove}
    (hm : m ∈ (SourcePiece.fupHead root pass).moves) :
    LanePt c ((root.fupFrame pass).place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .head :=
      he
  refine fup_point_lane h c hf pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;> simp <;> omega

theorem fan_point_lane (q : Position 3)
    (h0 : -3 ≤ q 0 ∧ q 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 64)
    (h1 : -1 ≤ q 1 ∧ q 1 ≤ 25) (h2 : -44 ≤ q 2 ∧ q 2 ≤ 11) :
    LanePt c (root.fanFrame.place q) := by
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  rw [fanFrame_place]
  apply root_point_lane h c hf <;>
    simp only [Pi.add_apply, f0, f1, f2] <;> simp [Tile.Checker.TreeStock.pos] <;> omega

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

theorem fanStation_lane (col : Fin root.fanWord.bits.length) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanStation root col).moves) :
    LanePt c (root.fanFrame.place m.1) := by
  have hc : col.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq col.isLt (fanWord_length h)
  simp only [SourcePiece.moves] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).template
      (root.fanStateAt col.val)
      (root.fanWord.bits[col.val]'col.isLt) := hq
  obtain ⟨g0, g1, -, -⟩ := Tile.Construction.Passes.Fan.Driver.template_geometry _ _ _ q hq'
  obtain ⟨⟨y1, y2, z1, z2⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.station_box _ _ _ q hq'
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fan.Driver.fanDriver
      root.fanParity)
    rfl rfl rfl _ _ col.isLt
  apply fan_point_lane h c hf <;> simp only [Position.translate_apply, o0, o1, o2] <;> omega

theorem fanReset_lane (live : root.fanFinalState = .done) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanReset root live).moves) :
    LanePt c (root.fanFrame.place m.1) := by
  have hlen := fanWord_length h
  have hx : ((root.fanWord.bits.length - 1 : ℕ) : ℤ) =
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) + 1 := by
    rw [hlen]; push_cast; ring
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hr with hr | hseg
  · rcases List.mem_append.mp hr with htail | hfork
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tail_box _ _ r htail
      rw [hx] at a0 a1
      apply fan_point_lane h c hf <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at hfork
      subst hfork
      apply fan_point_lane h c hf <;> simp [Tile.Checker.TreeStock.pos, hx] <;> omega
  · obtain ⟨i, hi, hrs⟩ := List.mem_flatMap.mp hseg
    have hi' : i < root.fanWord.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fan.SegmentSeparation.segment_x_bounds _ _ _ r hrs
    obtain ⟨y0, y1, z0, z1⟩ := segment_yz_any _ _ _ r hrs
    have hi2 : (i : ℤ) + 1 ≤ (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        2 := by
      have : i + 1 ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by omega
      exact_mod_cast this
    simp only [routeColumn] at x0 x1
    apply fan_point_lane h c hf <;> dsimp only <;> split_ifs at x1 <;> push_cast at x0 x1 <;> omega

theorem fanHead_lane (live : root.fanFinalState = .done) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanHead root live).moves) :
    LanePt c (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead] at hm
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hpos : (Tile.Checker.TreeStock.pos (point (headPoints (-1)) i).1
      (point (headPoints (-1)) i).2.1 (point (headPoints (-1)) i).2.2) =
        Tile.Construction.Passes.Fan.HeadSegments.headPositionNat i.val := by
    unfold Tile.Construction.Passes.Fan.HeadSegments.headPositionNat
    rw [dif_pos i.isLt]
    rfl
  obtain ⟨⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.head_box i.val i.isLt
  dsimp only
  rw [hpos]
  apply fan_point_lane h c hf <;> omega

theorem fanGate_lane (live : root.fanFinalState = .done) (bay : Fin 3)
    {m : StringMove} (hm : m ∈ (SourcePiece.fanGate root live bay).moves) :
    LanePt c (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hz : -42 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∧
      Tile.Construction.Passes.Fan.Core.bayZ bay ≤ 0 := by
    unfold Tile.Construction.Passes.Fan.Core.bayZ; split_ifs <;> omega
  apply fan_point_lane h c hf <;> simp [Tile.Checker.TreeStock.pos] <;> omega

omit h hf in
/-- **Every placed piece move of the root is a trunk lane point.** -/
theorem pieceMoves_lane {P : SourcePiece} {m : Tile.Construction.Intake.DeliveryLinks.Move}
    (hm : m ∈ pieceMoves P)
    (ha : AnchoredRoot code hcode hseed P.root) (c : ReceiverContext code)
    (hf : P.root.frame = c.selectFrame hcode hseed) : LanePt c m.1 := by
  obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm
  cases P with
  | cbpStation root phase col trace => exact cbpStation_lane ha c hf phase col trace ha'
  | cbpExtra root phase exit key => exact cbpExtra_lane ha c hf phase exit key ha'
  | cbpReturn root phase exit key => exact cbpReturn_lane ha c hf phase exit key ha'
  | fupStation root pass col => exact fupStation_lane ha c hf pass col ha'
  | fupPrefix root pass => exact fupPrefix_lane ha c hf pass ha'
  | fupSegment root pass segment => exact fupSegment_lane ha c hf pass segment ha'
  | fupHead root pass => exact fupHead_lane ha c hf pass ha'
  | fanStation root col => exact fanStation_lane ha c hf col ha'
  | fanReset root live => exact fanReset_lane ha c hf live ha'
  | fanHead root live => exact fanHead_lane ha c hf live ha'
  | fanGate root live bay => exact fanGate_lane ha c hf live bay ha'

omit hf in
/-- **The whole dispatch trunk is in trunk lane shape.** -/
theorem trunk_lane (bay : Fin 3) (c : ReceiverContext code)
    (hf : root.frame = c.selectFrame hcode hseed) :
    ∀ m ∈ trunkMoves root bay, LanePt c m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨phase, -, hm⟩ := List.mem_flatMap.mp hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
          exact pieceMoves_lane hm h c hf
        · exact pieceMoves_lane hm h c hf
      · exact pieceMoves_lane hm h c hf
    · obtain ⟨pass, -, hm⟩ := List.mem_flatMap.mp hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
            exact pieceMoves_lane hm h c hf
          · exact pieceMoves_lane hm h c hf
        · obtain ⟨segment, -, hm⟩ := List.mem_flatMap.mp hm
          exact pieceMoves_lane hm h c hf
      · exact pieceMoves_lane hm h c hf
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
          exact pieceMoves_lane hm h c hf
        · exact pieceMoves_lane hm h c hf
      · exact pieceMoves_lane (List.mem_of_mem_take hm) h c hf
    · exact pieceMoves_lane hm h c hf

end Trunk

/-! ## 7. The SELECT continuation -/

section SelectCells
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh)
open Tile.Construction.Return.RetSep (G0 G1 G2 cell_cases)
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

theorem mod_zero (a b : ℤ) (h : a = 32 * b) : a % 32 = 0 := by
  rw [h]; simp

/-- **A SELECT extra/return cell is no own receiver role** (M3 §7.5 items 2–4). -/
theorem selCell_not_role (n : ℕ) (cl : Pt)
    (hcl : cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C n + 1) ++
        [headCell (Tile.Construction.Model.PayloadScale.r5C n + 1)]) :
    ¬RoleLane n ![cl.1, 17 + cl.2.1, cl.2.2] := by
  obtain ⟨z0, z1, x0, x1, y0, y1, hlow⟩ := cell_facts _ cl hcl
  have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  rintro (⟨part, hpart, t, ht, hx, hy, hz⟩ | hz | ⟨g, hg, u, hu, j, hj, hx, hy, hz⟩ | hcd)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hx hy hz
    obtain ⟨hMc, hHE⟩ := parts_M_HE _ _ part hpart
    rcases cell_cases _ cl hcl with ⟨a, ha, rfl⟩ | ⟨k, hk1, hk2, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have hc := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp (contact0 part.1) t ht) a ha)
      simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hx hy hz
      push_cast at hx
      have hc' := hc (by omega) hz.symm
        (mod_zero _ ((Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 1 + 1 - part.2)
            (by linarith))
      simp only [ok0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc'
      rcases hc' with ⟨hk, hd⟩ | ⟨hk, hd⟩
      · have := hMc hk; omega
      · have := hHE hk; omega
    · have hc := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp (contact1 part.1) t ht) a ha)
      simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hx hy hz
      have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
      have hc' := hc (by omega) hz.symm (mod_zero _ ((k : ℤ) - part.2) (by linarith))
      simp only [ok1, Bool.and_eq_true, decide_eq_true_eq] at hc'
      obtain ⟨hk, hd⟩ := hc'
      have := hHE hk; omega
    · have hc := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp (contact2 part.1) t ht) a ha)
      simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hx hy hz
      have hc' := hc (by omega) hz.symm (mod_zero _ (-part.2) (by push_cast at hx; linarith))
      simp [ok2] at hc'
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hx hy hz
    obtain ⟨hhigh, hrow25, hrow⟩ := q6_high hg hu
    have hj' : (j : ℤ) ≤ Tile.Construction.Model.PayloadScale.r5C n + 1 := by
      have : j ≤ Tile.Construction.Model.PayloadScale.r5C n + 1 := by omega
      exact_mod_cast this
    by_cases h8 : cl.2.1 ≤ 7
    · obtain ⟨hxl, -⟩ := hlow h8
      obtain ⟨-, hu0⟩ := hhigh (by omega) (by omega)
      push_cast at hxl
      omega
    · have := hrow25 (by omega)
      omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hcd
    obtain ⟨hY1, hY2, -, -, hX, -⟩ := hcd
    have hK : ((Tile.Construction.Model.PayloadScale.r5C n -
        Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) ≤
        Tile.Construction.Model.PayloadScale.r5C n := by
      exact_mod_cast Nat.sub_le _ _
    obtain ⟨hxl, -⟩ := hlow (by omega)
    push_cast at hxl
    omega

/-- A SELECT extra/return lane cell is in the source side's band. -/
theorem selCell_band (context : ReceiverContext code) (cl : Pt)
    (hcl : cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1) ++
      [headCell (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1)]) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      context.place ![cl.1, 17 + cl.2.1, cl.2.2] = Tile.Construction.Chain.RetentionCommit.at_
          code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (rotSide (opp context.side) u) := by
  obtain ⟨z0, z1, x0, x1, y0, y1, -⟩ := cell_facts _ cl hcl
  have hsc := Tile.Construction.Dispatch.Cube.scale_bound code.tiles.length
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  apply lane_band
  · simp only [Matrix.cons_val_zero]
    unfold Lz; rw [← hC]; push_cast at x1 ⊢; omega
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    unfold hz; omega

/-- The lane point of a SELECT-frame cell. -/
theorem selectFrame_cell (context : ReceiverContext code) (cl : Pt) :
    (context.selectFrame hcode hseed).place (P cl) = context.place
        ![cl.1, 17 + cl.2.1, cl.2.2] := by
  rw [selectFrame_lane]
  congr 1
  funext i
  fin_cases i <;> simp [P, Position.translate_apply] <;> ring

end SelectCells

section Select
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- A raw station move of a role's word is the position of a native station role with the same
word, side, parity and frame. -/
theorem station_role (role : SelectStationRole) (col : Fin role.word.bits.length)
    (trace : SelectColumn role.side role.odd role.word.bits col) {mv : StringMove}
    (hmv : mv ∈ stationRaw role.side role.odd role.word.bits.length col.val trace.row) :
    ∃ role' : SelectStationRole, role'.word = role.word ∧ role'.side = role.side ∧
      role'.odd = role.odd ∧ role'.frame = role.frame ∧ role.frame.place mv.1 = role'.position := by
  unfold stationRaw at hmv
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hslot
  refine ⟨⟨role.word, role.side, role.odd, col, trace, ⟨i, hi⟩, role.frame, role.frame_eq⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  unfold SelectStationRole.position SelectStationRole.localPosition SelectStationRole.station
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
  simp only [hget]

theorem scriptRole_of {c : ReceiverContext code} {role role' : SelectStationRole}
    (hr : ScriptRole hcode hseed c role) (hw : role'.word = role.word) (hs : role'.side = role.side)
    (ho : role'.odd = role.odd) (hf : role'.frame = role.frame) : ScriptRole hcode hseed c role' :=
  ⟨hw.trans hr.1, hs.trans hr.2.1, ho.trans hr.2.2.1, hf.trans hr.2.2.2⟩

/-- Every SELECT continuation move is a native station or a lane return cell. -/
theorem selectContinuation_cases (sel : Tile.Construction.Intake.SourceSelection.SourceSelection
    cert x u)
    (c : ReceiverContext code) (hr : ScriptRole hcode hseed c sel.role)
    {m : Tile.Construction.Intake.DeliveryLinks.Move} (hm : m ∈ selectContinuation sel) :
    (∃ role' : SelectStationRole, ScriptRole hcode hseed c role' ∧ m.1 = role'.position) ∨
      ∃ cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1) ++
          [headCell (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1)],
        m.1 = c.place ![cl.1, 17 + cl.2.1, cl.2.2] := by
  have hlen : sel.role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length + 2 := by
    rw [hr.1]; exact Tile.Construction.Select.Cube.selectWord_length c
  unfold selectContinuation at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · unfold takeRest placed at hm
        obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
        obtain ⟨role', hw, hs, ho, hf, he⟩ := station_role sel.role sel.role.column sel.role.trace
          (List.mem_of_mem_drop hmv)
        exact Or.inl ⟨role', scriptRole_of hr hw hs ho hf, he⟩
      · unfold laterStations at hm
        obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
        unfold placed at hm
        obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
        obtain ⟨role', hw, hs, ho, hf, he⟩ := station_role sel.role col
          (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt) hmv
        exact Or.inl ⟨role', scriptRole_of hr hw hs ho hf, he⟩
    · unfold placed at hm
      obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
      obtain ⟨cl, hcl, he⟩ := extra_cell sel.exit hlen hmv
      refine Or.inr ⟨cl, hcl, ?_⟩
      show sel.role.frame.place mv.1 = _
      rw [he, hr.2.2.2, selectFrame_cell]
  · unfold placed at hm
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨cl, hcl, he⟩ := return_cell sel.exit hlen hmv
    refine Or.inr ⟨cl, hcl, ?_⟩
    show sel.role.frame.place mv.1 = _
    rw [he, hr.2.2.2, selectFrame_cell]

/-- **The delivery prefix before the arm misses every own receiver role.** -/
theorem delivery_ne_own (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3)
    (c : ReceiverContext code) (hr : ScriptRole hcode hseed c sel.role)
    (r : ReceiverRole hcode hseed c) : ∀ m ∈ delivery sel bay, m.1 ≠ r.move.1 := by
  intro m hm
  obtain ⟨q', hq', hrl⟩ := role_lane c r
  rw [hq']
  rcases List.mem_append.mp hm with hm | hm
  · rcases selectContinuation_cases sel c hr hm with ⟨role', hr', he⟩ | ⟨cl, hcl, he⟩
    · rw [he, ← hq']; exact station_ne_receiver c role' hr' r
    · rw [he]
      intro heq
      rw [← place_inj c heq] at hrl
      exact selCell_not_role _ cl hcl hrl
  · obtain ⟨q, hq, he⟩ := trunk_lane sel.anchored bay c (sel.root_frame.trans hr.2.2.2) m hm
    rw [he]
    intro heq
    rw [place_inj c heq] at hq
    exact trunk_not_role _ hq hrl

/-- **The delivery prefix before the arm misses every non-claim intake role of another incoming
side of the same receiver.** -/
theorem delivery_ne_losing (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3)
    (c other : ReceiverContext code) (hr : ScriptRole hcode hseed c sel.role)
    (r' : ReceiverRole hcode hseed other) (hrec : other.receiver = c.receiver)
    (hside : other.side ≠ c.side) (hi : IsIntake r') (hnc : ¬IsClaim r') :
    ∀ m ∈ delivery sel bay, m.1 ≠ r'.move.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases selectContinuation_cases sel c hr hm with ⟨role', hr', he⟩ | ⟨cl, hcl, he⟩
    · rw [he]; exact station_ne_losing_intake c other role' hr' r' hrec hside hi hnc
    · rw [he]; exact band_ne_losing c other (selCell_band c cl hcl) r' hrec hside hi hnc
  · obtain ⟨q, hq, he⟩ := trunk_lane sel.anchored bay c (sel.root_frame.trans hr.2.2.2) m hm
    rw [he]
    exact band_ne_losing c other (trunk_band c hq) r' hrec hside hi hnc

end Select

end
end Tile.Construction.Intake.DeliveryOwnReceiverApart

#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.chain_row_le
#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.contact0
#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.q6_high
#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.role_lane
#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.trunk_lane
#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.selCell_not_role
#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_own
#print axioms Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_losing
