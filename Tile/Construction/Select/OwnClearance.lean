/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.Clearance
import Tile.Construction.Intake.OwnIntakeCd
import Tile.Construction.Passes.Lift.SemanticGeometry
import Tile.Construction.Prefix.PathGeometry
import Tile.Construction.Family.SelectStock
import Tile.Construction.Progress.CaseEntrySf

/-! # Same-input SELECT clearance from every own receiver role

The common incoming-lane frame reduces clearance to source coordinates.
The only possible Q6 contact is the opposite-read guard. The per-column
`q6Run` output identifies the SELECT read bit with Q6's written bit.
All finite checks below scan fixed geometric source paths, never stocks or
control-state tables, and each resulting geometric fact is used structurally.
-/
set_option autoImplicit false
namespace Tile.Construction.Select.OwnClearance
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseEntry Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.OwnIntakeRet Tile.Construction.Intake.OwnIntakeCd
open Tile.Construction.Select.Clearance
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The high nonnegative Q6 slice, recording x modulo the column pitch. -/
def QHigh (w : Bool) (x y z : ℤ) : Prop :=
  (x = 31 ∧ z = 2 ∧ y ≤ 19) ∨
  ((x = 31 ∨ 0 ≤ x ∧ x ≤ 2) ∧ z = 1 ∧ y = if w then 17 else 19) ∨
  (2 ≤ x ∧ x ≤ 4 ∧ z = 0 ∧ y = if w then 17 else 19) ∨
  (x = 4 ∧ 1 ≤ z ∧ z ≤ 3 ∧ y = if w then 17 else 19) ∨
  (x = 4 ∧ z = 3 ∧ y ≤ 20) ∨ (x = 5 ∧ z = 3 ∧ y ≤ 20)

instance (w : Bool) (x y z : ℤ) : Decidable (QHigh w x y z) := by
  unfold QHigh
  infer_instance

def sourceHighB (b w tail trigger : Bool) : Bool :=
  (Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger).all fun q =>
    decide (16 ≤ q 1 → 0 ≤ q 2 →
      -1 ≤ q 0 ∧ q 0 ≤ 5 ∧ QHigh w (q 0 % 32) (q 1) (q 2))

/-- The eight source reader cells are below SELECT's lane-height floor. -/
theorem reader_low (b : Bool) : ∀ q ∈
    ([.lu,.ln,.pb,.bl,.en,.branch,.branchBack,.branchLow] :
        List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
      (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b), q 1 < 16 := by
  cases b <;> decide +kernel

/-- The source store's only high cells lie on its written-bit wire strips. -/
theorem store_high (b w : Bool) : ∀ q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.store b w,
    16 ≤ q 1 → 0 ≤ q 2 → -1 ≤ q 0 ∧ q 0 ≤ 5 ∧ QHigh w (q 0 % 32) (q 1) (q 2) := by
  cases b <;> cases w <;> decide +kernel

/-- The source return's high cells lie on its two narrow vertical strips. -/
theorem returning_high (w : Bool) : ∀ q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.returning
    w,
    16 ≤ q 1 → 0 ≤ q 2 → -1 ≤ q 0 ∧ q 0 ≤ 5 ∧ QHigh w (q 0 % 32) (q 1) (q 2) := by
  cases w <;> decide +kernel

theorem guide_low : ∀ q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.guide, q 1 < 16 := by
  decide +kernel

theorem double_negative (w : Bool) : ∀ q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.double w,
    q 2 < 0 := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have hp := Tile.Construction.Prefix.PathGeometry.doublePoints_rectangle
    (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
    (Tile.Construction.Prefix.Tail.doublePoint (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
        i)
    (List.getElem_mem _)
  simpa only [Tile.Checker.TreeStock.pos,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
    using (lt_of_le_of_lt hp.2.2.2 (by norm_num : (-1 : ℤ) < 0))

theorem marker_negative : ∀ q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.marker, q 2 < 0 := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact Tile.Construction.Prefix.PathGeometry.marker_z_neg
      (Tile.Construction.Prefix.Tail.markerPoint i) (List.getElem_mem _)

theorem backwrite_negative : ∀ q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.backwrite, q 2 <
    0 := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact Tile.Construction.Prefix.PathGeometry.backwrite_z_neg
      (Tile.Construction.Prefix.Backwrite.backwritePoint i)
    (List.getElem_mem _)

/-- Source components supply the slice; long negative-z detours use structural bounds. -/
theorem sourceHighB_true (b w tail trigger : Bool) : sourceHighB b w tail trigger = true := by
  apply List.all_eq_true.mpr
  intro q hq
  simp only [decide_eq_true_eq]
  intro hy hz
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions at hq
  simp only [List.mem_append] at hq
  rcases hq with ((((((((hR | hS) | hD) | hRet) | hLo) | hM) | hB) | hG) | hLast)
  · exact (by have := reader_low b q hR; omega)
  · exact store_high b w q hS hy hz
  · cases tail <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte,List.not_mem_nil] at hD
    have := double_negative w q hD
    omega
  · exact returning_high w q hRet hy hz
  · rw [List.mem_singleton] at hLo
    subst q
    cases w <;> norm_num [Tile.Construction.Prefix.StationShift.northShift,
        Tile.Construction.Prefix.Store.sourceStoreY,
      Tile.Checker.TreeStock.pos] at hy
  · cases tail <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte,List.not_mem_nil] at hM
    have := marker_negative q hM
    omega
  · cases trigger <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte,List.not_mem_nil] at hB
    have := backwrite_negative q hB
    omega
  · have := guide_low q hG
    omega
  · rw [List.mem_singleton] at hLast
    subst q
    norm_num [Tile.Checker.TreeStock.pos] at hy

/-- SELECT slot restrictions used at the Q6, CD and CHAIN contacts. -/
def SlotFacts (b : Bool) (a : Position 3) : Prop :=
  ((QHigh false (a 0 % 32) (17 + a 1) (a 2) →
      a 0 = 2 ∧ a 1 = (if b then 2 else 0) ∧ a 2 = 0 ∧ b ≠ false) ∧
    (QHigh true (a 0 % 32) (17 + a 1) (a 2) →
      a 0 = 2 ∧ a 1 = (if b then 2 else 0) ∧ a 2 = 0 ∧ b ≠ true)) ∧
  (a 2 = 0 → 0 ≤ a 0 ∧
    ¬(2 ≤ a 1 ∧ a 1 ≤ 4 ∧
      (a 0 % 32 = 29 ∨ a 0 % 32 = 30 ∨ a 0 % 32 = 31)) ∧
    ¬(a 1 = 4 ∧ a 0 % 32 = 0)) ∧
  (a 1 = 1 → 0 < a 2 → a 0 ≤ 29) ∧
  (a 1 = 2 → 0 ≤ a 2 → a 2 ≤ 7 → a 0 % 32 ≠ 30 ∧ a 0 % 32 ≠ 31) ∧
  (a 1 = 8 → -1 ≤ a 0 → a 0 ≤ 1 → a 0 = 0 ∧ a 2 = 2)

instance (b : Bool) (a : Position 3) : Decidable (SlotFacts b a) := by
  letI : Decidable (QHigh false (a 0 % 32) (17 + a 1) (a 2) →
      a 0 = 2 ∧ a 1 = (if b then 2 else 0) ∧ a 2 = 0 ∧ b ≠ false) := by infer_instance
  letI : Decidable (QHigh true (a 0 % 32) (17 + a 1) (a 2) →
      a 0 = 2 ∧ a 1 = (if b then 2 else 0) ∧ a 2 = 0 ∧ b ≠ true) := by infer_instance
  letI : Decidable (a 2 = 0 → 0 ≤ a 0 ∧
      ¬(2 ≤ a 1 ∧ a 1 ≤ 4 ∧ (a 0 % 32 = 29 ∨ a 0 % 32 = 30 ∨ a 0 % 32 = 31)) ∧
      ¬(a 1 = 4 ∧ a 0 % 32 = 0)) := by infer_instance
  letI : Decidable (a 1 = 1 → 0 < a 2 → a 0 ≤ 29) := by infer_instance
  letI : Decidable (a 1 = 2 → 0 ≤ a 2 → a 2 ≤ 7 →
      a 0 % 32 ≠ 30 ∧ a 0 % 32 ≠ 31) := by infer_instance
  letI : Decidable (a 1 = 8 → -1 ≤ a 0 → a 0 ≤ 1 → a 0 = 0 ∧ a 2 = 2) := by infer_instance
  unfold SlotFacts
  infer_instance

theorem SlotFacts.contact {b : Bool} {a : Position 3} (h : SlotFacts b a) (w : Bool)
    (hw : QHigh w (a 0 % 32) (17 + a 1) (a 2)) :
    a 0 = 2 ∧ a 1 = (if b then 2 else 0) ∧ a 2 = 0 ∧ b ≠ w := by
  cases w
  · exact h.1.1 hw
  · exact h.1.2 hw

def slotsFactsB (side : Fin 4) (b bp : Bool) : Bool :=
  ((Tile.Construction.Family.Select.evenData side).slots b bp).all fun a => decide (SlotFacts b a.1)

/-- Every cell of the even station polyline
(`Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners`) satisfies the slot restrictions. -/
theorem corner_slotFacts (b bp : Bool) :
    ∀ q ∈ Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners
        false b bp),
      SlotFacts b (Tile.Construction.Select.Select.pos q.1 q.2.1 q.2.2) := by
  cases b <;> cases bp <;> decide +kernel

/-- The four native even source shapes satisfy the local contact restrictions: their slots are
the cells of the even station polyline (`Tile.Construction.Select.SlotGeometry.even_points`). -/
theorem slotsFactsB_true (side : Fin 4) (b bp : Bool) : slotsFactsB side b bp = true := by
  unfold slotsFactsB
  rw [Tile.Construction.Family.Select.evenData_slots side]
  refine List.all_eq_true.mpr fun a ha => decide_eq_true ?_
  have hq := Tile.Construction.Select.SlotGeometry.mem_points
      (Tile.Construction.Select.SlotGeometry.even_points b bp) ha
  have hpos : Tile.Construction.Select.Select.pos (Tile.Construction.Passes.Cbp.Level.toPt a.1).1
      (Tile.Construction.Passes.Cbp.Level.toPt a.1).2.1
      (Tile.Construction.Passes.Cbp.Level.toPt a.1).2.2 = a.1 :=
    Tile.Construction.Select.SlotGeometry.toPt_inj (Tile.Construction.Select.SlotGeometry.toPt_pos _
        _ _)
  rw [← hpos]
  exact corner_slotFacts b bp _ hq

theorem slot_facts (role : SelectStationRole) (hodd : role.odd = false) :
    SlotFacts role.trace.row.b role.station.localPosition := by
  have hm : role.station.sourceSlot ∈
      (Tile.Construction.Family.Select.evenData role.side).slots role.trace.row.b
          role.trace.row.bp := by
    have := List.getElem_mem (l := (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side
        role.odd).slots
      role.trace.row.b role.trace.row.bp) role.slot.isLt
    simpa only
        [SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
      Tile.Construction.Passes.Out.OutgoingSource.cbpData,hodd,Bool.false_eq_true,
          ↓reduceIte] using this
  exact of_decide_eq_true (List.all_eq_true.mp
    (slotsFactsB_true role.side role.trace.row.b role.trace.row.bp) _ hm)

/-- SELECT's column origin is `(32i,0,0)`. -/
theorem station_coordinates (role : SelectStationRole) :
    role.localPosition 0 = 32 * (role.column.val : ℤ) + role.station.localPosition 0 ∧
    role.localPosition 1 = role.station.localPosition 1 ∧
    role.localPosition 2 = role.station.localPosition 2 := by
  unfold SelectStationRole.localPosition
  rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
  simp [Position.translate_apply]

/-- The written bit at a column is the bit of the complete output at that column. -/
theorem q6Run_getD : ∀ (word : List Bool) (state : Tile.Construction.Prefix.State.State)
    (j : Nat) (hj : j < word.length),
    (q6Run state word).1.getD j false =
      (Tile.Construction.Prefix.Transition.step (q6Run state (word.take j)).2
        (word.getD j false)).1
  | [], _, _, hj => by simp at hj
  | b :: word, state, 0, _ => by simp [q6Run]
  | b :: word, state, j + 1, hj => by
    simpa [q6Run] using q6Run_getD word (Tile.Construction.Prefix.Transition.step state b).2 j (by
      simp only [List.length_cons] at hj; omega)

/-- Nonnegative high CHAIN points: only F, M and HE can meet SELECT's height slab. -/
def ChainHigh : Tile.Construction.Prefix.Q6serGen.CKind → ℤ → ℤ → ℤ → Prop
  | .F, x,y,z =>
      (x = 30 ∧ y = 18 ∧ 1 ≤ z ∧ z ≤ 7) ∨
      (x = 31 ∧ y = 18 ∧ z = 1) ∨ (x = 32 ∧ y = 18 ∧ (z = 0 ∨ z = 1))
  | .M, x,y,z =>
      (x = 30 ∧ y = 19 ∧ 0 ≤ z ∧ z ≤ 7) ∨ (x = 31 ∧ y = 19 ∧ z = 0)
  | .HE, x,y,z =>
      (x = -35 ∧ y = 24 ∧ 4 ≤ z ∧ z ≤ 7) ∨
      (-35 ≤ x ∧ x ≤ -31 ∧ y = 25 ∧ z = 4) ∨
      (x = -31 ∧ y = 25 ∧ 0 ≤ z ∧ z ≤ 4)
  | _, _,_,_ => False

instance (k : Tile.Construction.Prefix.Q6serGen.CKind) (x y z : ℤ) :
    Decidable (ChainHigh k x y z) := by
  cases k <;> unfold ChainHigh <;> infer_instance

/-! The high nonnegative cells of the chain polylines, on their turning points
(`Tile.Construction.Intake.OwnIntakeCd.chainCorners`, kinds `P, F, M, HE, Q, TC, W, HS, X` = `0 …
8`). -/

theorem chainHigh_F : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 1),
    16 ≤ c.2.1 → 0 ≤ c.2.2 → c.2.2 ≤ 7 →
      (c.1 = 30 ∧ c.2.1 = 18 ∧ 1 ≤ c.2.2 ∧ c.2.2 ≤ 7) ∨
      (c.1 = 31 ∧ c.2.1 = 18 ∧ c.2.2 = 1) ∨ (c.1 = 32 ∧ c.2.1 = 18 ∧ (c.2.2 = 0 ∨ c.2.2 = 1)) := by
  decide +kernel
theorem chainHigh_M : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 2),
    16 ≤ c.2.1 → 0 ≤ c.2.2 → c.2.2 ≤ 7 →
      (c.1 = 30 ∧ c.2.1 = 19 ∧ 0 ≤ c.2.2 ∧ c.2.2 ≤ 7) ∨ (c.1 = 31 ∧ c.2.1 = 19 ∧ c.2.2 = 0) := by
  decide +kernel
theorem chainHigh_HE : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 3),
    16 ≤ c.2.1 → 0 ≤ c.2.2 → c.2.2 ≤ 7 →
      (c.1 = -35 ∧ c.2.1 = 24 ∧ 4 ≤ c.2.2 ∧ c.2.2 ≤ 7) ∨
      (-35 ≤ c.1 ∧ c.1 ≤ -31 ∧ c.2.1 = 25 ∧ c.2.2 = 4) ∨
      (c.1 = -31 ∧ c.2.1 = 25 ∧ 0 ≤ c.2.2 ∧ c.2.2 ≤ 4) := by
  decide +kernel
/-- The other kinds have no high nonnegative cell. -/
theorem chainHigh_other : ∀ n ∈ ([0, 4, 5, 6, 7, 8] : List ℕ),
    ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners n),
      16 ≤ c.2.1 → 0 ≤ c.2.2 → c.2.2 ≤ 7 → False := by
  decide +kernel

theorem chain_high (k : Tile.Construction.Prefix.Q6serGen.CKind) : ∀ t ∈
    Tile.Construction.Prefix.Q6serGen.chainTmpl k,
    16 ≤ t.2.1 → 0 ≤ t.2.2.1 → t.2.2.1 ≤ 7 →
      ChainHigh k t.1 t.2.1 t.2.2.1 := by
  intro t ht hy hz hz'
  have hc := tmpl_cell ht
  cases k with
  | F => exact chainHigh_F _ hc hy hz hz'
  | M => exact chainHigh_M _ hc hy hz hz'
  | HE => exact chainHigh_HE _ hc hy hz hz'
  | P => exact (chainHigh_other 0 (by simp) _ hc hy hz hz').elim
  | Q => exact (chainHigh_other 4 (by simp) _ hc hy hz hz').elim
  | TC => exact (chainHigh_other 5 (by simp) _ hc hy hz hz').elim
  | W => exact (chainHigh_other 6 (by simp) _ hc hy hz hz').elim
  | HS => exact (chainHigh_other 7 (by simp) _ hc hy hz hz').elim
  | X => exact (chainHigh_other 8 (by simp) _ hc hy hz hz').elim

/-- The zero-height CD head/period residues, excluding its two negative-x tail cells. -/
def CdZero (x y : ℤ) : Prop :=
  (x = -1 ∧ (y = 1 ∨ y = 2)) ∨
  (2 ≤ y ∧ y ≤ 4 ∧ (x % 32 = 29 ∨ x % 32 = 30 ∨ x % 32 = 31)) ∨
  (y = 4 ∧ x % 32 = 0)

theorem cd_head_zero : ∀ c ∈ Tile.Construction.Return.CdNativeJ.headC, c.2.2 = 0 →
    2 ≤ c.2.1 ∧ c.2.1 ≤ 4 ∧ (c.1 % 32 = 29 ∨ c.1 % 32 = 30 ∨ c.1 % 32 = 31) := by
  decide +kernel
theorem cd_per_zero : ∀ c ∈ Tile.Construction.Return.CdNativeJ.perC, c.2.2 = 0 →
    (c.2.1 = 3 ∨ c.2.1 = 4) ∧ (c.1 % 32 = 31 ∨ (c.2.1 = 4 ∧ c.1 % 32 = 0)) := by
  decide +kernel

theorem cd_zero (K : Nat) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK K)
    (hz : c.2.2 = 0) : CdZero c.1 c.2.1 := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have hf := cd_head_zero a ha
    simp only [Tile.Construction.Return.CdNativeJ.sh, Prod.fst_add, Prod.snd_add, add_zero] at hz ⊢
    obtain ⟨h1,h2,h3⟩ := hf hz
    right; left
    refine ⟨h1,h2,?_⟩
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j,hj,hjK,a,ha,rfl⟩ := Tile.Construction.Return.CdNativeJ.mem_persC hc
    have hf := cd_per_zero a ha
    simp only [Tile.Construction.Return.CdNativeJ.sh, Prod.fst_add, Prod.snd_add, add_zero] at hz ⊢
    obtain ⟨hy,hx⟩ := hf hz
    rcases hx with hx | ⟨hy4,hx⟩
    · right; left
      refine ⟨by omega,by omega,?_⟩
      omega
    · right; right
      exact ⟨hy4, by omega⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hx,hz',hy⟩ := tail_facts a ha
    left
    simpa only [Tile.Construction.Return.CdNativeJ.sh, Nat.cast_zero, mul_zero, Prod.fst_add,
        Prod.snd_add,
      add_zero] using And.intro hx hy

/-- Cancellation of the common lane map gives SELECT's source coordinates. -/
theorem station_eq_lane_coords (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (q : Position 3)
    (he : role.position = context.place q) :
    32 * (role.column.val : ℤ) + role.station.localPosition 0 = q 0 ∧
      17 + role.station.localPosition 1 = q 1 ∧ role.station.localPosition 2 = q 2 := by
  rw [station_lane context role hr] at he
  have hc := place_coords context he
  have hs := station_coordinates role
  simp only [Position.translate_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  omega

theorem slot_bounds (role : SelectStationRole) (hodd : role.odd = false) :
    -1 ≤ role.station.localPosition 0 ∧ role.station.localPosition 0 ≤ 31 ∧
      -1 ≤ role.station.localPosition 1 ∧ role.station.localPosition 1 ≤ 20 ∧
      0 ≤ role.station.localPosition 2 ∧ role.station.localPosition 2 ≤ 7 :=
  Tile.Construction.Select.Cube.even_slot_box role.side role.odd hodd role.trace.row.b
      role.trace.row.bp
    (x := role.station.sourceSlot) (List.getElem_mem _)

/-- A native SELECT station misses every key of the literal CHAIN route. -/
theorem station_ne_chain_key (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (e : Tile.Construction.Probe.ScheduleIdx.IdxEntry)
    (he : e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx
        (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
      (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)) :
    role.position ≠ context.place (Tile.Construction.Intake.LaneExtra.keyPos e.1) := by
  intro heq
  obtain ⟨h0,h1,h2⟩ := station_eq_lane_coords context role hr _ heq
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := slot_bounds role hr.2.2.1
  obtain ⟨qfact,zfact,ffact,mfact,hfact⟩ := slot_facts role hr.2.2.1
  obtain ⟨part,hpart,t,ht,hcell⟩ := chain_entry _ _ e he
  simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
      Tile.Construction.Intake.LaneExtra.keyPos_1,Tile.Construction.Intake.LaneExtra.keyPos_2,hcell]
      at h0 h1 h2
  have hh := chain_high part.1 t ht (by omega) (by omega) (by omega)
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hr.1]; exact Tile.Construction.Select.Cube.selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
    rw [← hbits]; exact role.column.isLt
  rcases parts_facts _ _ (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length) part
      hpart with
    hp | hp | ⟨hk,hp⟩ | hp | ⟨hk,hp⟩ | hp | ⟨hk,hp⟩
  · subst hp
    exact hh.elim
  · subst hp
    simp only [ChainHigh] at hh
    have hc : (role.column.val : ℤ) ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        1 := by
      exact_mod_cast (by omega : role.column.val ≤ Tile.Construction.Model.PayloadScale.r5C
                          code.tiles.length + 1)
    rcases hh with ⟨hx,hy,hz,hz'⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz | hz⟩
    · have := ffact (by omega) (by omega); simp only at h0; omega
    · have := ffact (by omega) (by omega); simp only at h0; omega
    · simp only at h0; omega
    · simp only at h0; omega
  · rw [hk] at hh
    simp only [ChainHigh] at hh
    obtain ⟨hm0,hm1⟩ := mfact (by omega) z0 z1
    rcases hh with ⟨hx,hy,hz,hz'⟩ | ⟨hx,hy,hz⟩ <;> omega
  · subst hp
    simp only [ChainHigh] at hh
    rcases hh with ⟨hx,hy,hz,hz'⟩ | ⟨hx,hx',hy,hz⟩ | ⟨hx,hy,hz,hz'⟩
    · simp only at h0; omega
    · have hc : role.station.localPosition 0 ≤ 1 := by simp only at h0; omega
      obtain ⟨ha,hz2⟩ := hfact (by omega) x0 hc
      omega
    · have hc : role.station.localPosition 0 ≤ 1 := by simp only at h0; omega
      obtain ⟨ha,hz2⟩ := hfact (by omega) x0 hc
      simp only at h0; omega
  · rw [hk] at hh; exact hh.elim
  · subst hp; exact hh.elim
  · rcases hk with hk | hk <;> rw [hk] at hh <;> exact hh.elim

theorem station_ne_chain (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (index : Fin context.chainMoves.length) :
    role.position ≠ (ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := context) (.chain index)).1 := by
  show role.position ≠ (context.chainMoves.get index).1
  have hm := List.get_mem context.chainMoves index
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,hmq⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map Prod.fst :=
    List.mem_map_of_mem hmv
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',hpos⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hkey⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  have heq : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hkey, ← hpos]
    funext i; fin_cases i <;> rfl
  unfold ReceiverContext.chainMoves
  rw [← hmq, heq]
  exact station_ne_chain_key context role hr e he

/-- SELECT reads exactly Q6's emitted output, so its guard cannot meet Q6. -/
theorem station_ne_q6 (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    role.position ≠ (ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := context) (.q6 column index)).1 := by
  show role.position ≠ ((context.q6Moves column).get index).1
  have hm := List.get_mem (context.q6Moves column) index
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,hmq⟩ := List.mem_map.mp hm
  unfold ReceiverContext.q6Moves
  dsimp only
  rw [← hmq]
  intro heq
  obtain ⟨h0,h1,h2⟩ := station_eq_lane_coords context role hr _ heq
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  rw [c0] at h0
  rw [c1] at h1
  rw [c2] at h2
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := slot_bounds role hr.2.2.1
  unfold q6SourcePiece at hmv
  rw [if_pos rfl] at hmv
  obtain ⟨qt,hqt,rfl⟩ := List.mem_map.mp hmv
  change 32 * (role.column.val : ℤ) + role.station.localPosition 0 =
    qt.1 0 + 32 * (column.val : ℤ) at h0
  change 17 + role.station.localPosition 1 = qt.1 1 at h1
  change role.station.localPosition 2 = qt.1 2 at h2
  have hp : qt.1 ∈ (Tile.Construction.Prefix.Station.stationPiece true
      (q6StateBefore context.original.bits column.val) (context.original.bits.get column)).map
        Prod.fst := List.mem_map_of_mem hqt
  rw [Tile.Construction.Passes.Lift.SemanticGeometry.station_positions] at hp
  have hs := of_decide_eq_true (List.all_eq_true.mp
    (sourceHighB_true (context.original.bits.get column)
      (Tile.Construction.Prefix.Transition.step (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).1
      (Tile.Construction.Prefix.Transition.hasTail (q6StateBefore context.original.bits column.val))
      (Tile.Construction.Prefix.Transition.isTrigger (q6StateBefore context.original.bits
          column.val)
        (context.original.bits.get column))) qt.1 hp)
  obtain ⟨qx0,qx1,hhigh⟩ := hs (by omega) (by omega)
  have hmod : role.station.localPosition 0 % 32 = qt.1 0 % 32 := by omega
  have hh : QHigh
      (Tile.Construction.Prefix.Transition.step (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).1
      (role.station.localPosition 0 % 32) (17 + role.station.localPosition 1)
        (role.station.localPosition 2) := by
    rw [hmod,h1,h2]
    exact hhigh
  obtain ⟨ha0,hay,haz,hne⟩ := SlotFacts.contact (slot_facts role hr.2.2.1) _ hh
  have hij : role.column.val = column.val := by omega
  have hread : role.trace.row.b = role.word.bits.getD role.column.val false := by
    rw [List.getD_eq_getElem _ _ role.column.isLt]
    exact role.trace.read_eq
  have hwget := congrArg (fun w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion =>
    w.bits.getD role.column.val false) hr.1
  have hread' := hread.trans hwget
  change role.trace.row.b = (q6Run .head context.original.bits).1.getD role.column.val false
      at hread'
  rw [hij] at hread'
  have hout := q6Run_getD context.original.bits .head column.val column.isLt
  rw [List.getD_eq_getElem _ _ column.isLt] at hout
  exact hne (hread'.trans hout)

theorem station_ne_ret (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (index : Fin (context.retMoves hcode hseed).length) :
    role.position ≠ (ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := context) (.ret index)).1 := by
  obtain ⟨en,hen,he⟩ := ret_site context index
  rw [he]
  intro heq
  have hz := (station_eq_lane_coords context role hr _ heq).2.2
  have hs := slot_bounds role hr.2.2.1
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds (ret_cell_mem hen)
  simp only [Position.translate_apply,retBase,Tile.Checker.TreeStock.pos,
    Tile.Construction.Return.Generated.cellPos_two,Matrix.cons_val_two,Matrix.tail_cons,
        Matrix.head_cons] at hz
  omega

theorem station_ne_cd (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (index : Fin (context.cdMoves hcode hseed).length) :
    role.position ≠ (ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := context) (.cd index)).1 := by
  obtain ⟨c,hc,he⟩ := cd_site context index
  rw [he]
  intro heq
  obtain ⟨h0,h1,h2⟩ := station_eq_lane_coords context role hr _ heq
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
        code.tiles.length)
  obtain ⟨cx,cy,cz⟩ := c
  simp only [Position.translate_apply,retBase,Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P,
    Tile.Checker.TreeStock.pos,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons] at h0 h1 h2
  have hs := slot_bounds role hr.2.2.1
  have hbox := Tile.Construction.Native.ClaimFactsS4.cellsK_box _ (cx,cy,cz) hc
  have hcz : cz = 0 := by simp only at hbox; omega
  have hzslot : role.station.localPosition 2 = 0 := by omega
  obtain ⟨ax,hres,hres0⟩ := (slot_facts role hr.2.2.1).2.1 hzslot
  have hp := cd_zero _ (cx,cy,cz) hc hcz
  simp only [CdZero] at hp
  rcases hp with ⟨hx,hy⟩ | ⟨hy,hy',hx⟩ | ⟨hy,hx⟩
  · have hi : (0 : ℤ) ≤ role.column.val := by positivity
    omega
  · apply hres
    refine ⟨by omega,by omega,?_⟩
    omega
  · apply hres0
    exact ⟨by omega,by omega⟩

/-- The complete P5 chronology consists of CHAIN keys and negative-height cells. -/
theorem completeS_chain_or_low (n : Nat) {S : System 3 String} {s : Fin 4}
    {pl : S.Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n) (Tile.Construction.Seed.MacroSeedWord.seedProbe
          n)) :
    (∃ e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n),
      pl.position = Tile.Construction.Intake.LaneExtra.keyPos e.1) ∨ pl.position 2 ≤ -3 := by
  have hp := List.mem_map_of_mem (f := fun pl : S.Placement => pl.position) hmem
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Native.ProbeTailLawU.refP5] at hp
  obtain ⟨pl0,hpl0,hpos⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _
      hpl0
  obtain ⟨e,he,hek⟩ := List.mem_map.mp hcell
  rw [hpos] at hek
  have hkey : pl.position = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [hek]
    funext i; fin_cases i <;> rfl
  rcases complete_cases _ _ _ e he with hc | hz
  · exact Or.inl ⟨e,hc,hkey⟩
  · right
    rw [hkey]
    exact hz

theorem station_ne_completeS (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role)
    {pl : (simulator code hcode hseed).Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed)
        context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) : role.position ≠
          context.place pl.position := by
  rcases completeS_chain_or_low _ hmem with ⟨e,he,hpos⟩ | hz
  · rw [hpos]
    exact station_ne_chain_key context role hr e he
  · intro heq
    have hs := (station_eq_lane_coords context role hr _ heq).2.2
    have hb := slot_bounds role hr.2.2.1
    omega

theorem station_ne_probe (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    role.position ≠ (ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := context) (.probe row index)).1 := by
  show role.position ≠ ((context.probeMoves hcode hseed row).get index).1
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
  exact station_ne_completeS context role hr hmem

theorem station_ne_reset (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    role.position ≠ (ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := context) (.reset row index)).1 := by
  show role.position ≠ ((context.resetMoves hcode hseed row).get index).1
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
  exact station_ne_completeS context role hr hmem

/-- Claim and APEX are at lane height -14, below SELECT. -/
theorem station_ne_apexClaim (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (r : ReceiverRole hcode hseed context)
    (h : (∃ i, r = .apex i) ∨ r = .claim) : role.position ≠ r.move.1 := by
  obtain ⟨q,-,hz,hpos⟩ := apexClaim_far context r h
  rw [hpos]
  intro heq
  have hs := (station_eq_lane_coords context role hr _ heq).2.2
  have hb := slot_bounds role hr.2.2.1
  omega

/-- Every native even SELECT station misses every own receiver role. -/
theorem station_ne_receiver (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (r : ReceiverRole hcode hseed context) :
    role.position ≠ r.move.1 := by
  cases r with
  | q6 column index => exact station_ne_q6 context role hr column index
  | chain index => exact station_ne_chain context role hr index
  | probe row index => exact station_ne_probe context role hr row index
  | reset row index => exact station_ne_reset context role hr row index
  | apex index => exact station_ne_apexClaim context role hr _ (Or.inl ⟨index,rfl⟩)
  | claim => exact station_ne_apexClaim context role hr _ (Or.inr rfl)
  | ret index => exact station_ne_ret context role hr index
  | cd index => exact station_ne_cd context role hr index

/-- Any list of native even SELECT roles has own-receiver clearance. -/
theorem ownReceiverClear (S : ReceiverContext code → List SelectStationRole)
    (hS : ∀ c r, r ∈ S c → ScriptRole hcode hseed c r) :
    OwnReceiverClear code hcode hseed S := by
  intro st placements run raw ancestry materials child c hclaim hsel hund r' r hr
  exact station_ne_receiver c r (hS c r hr) r'

end
end Tile.Construction.Select.OwnClearance

#print axioms Tile.Construction.Select.OwnClearance.sourceHighB_true
#print axioms Tile.Construction.Select.OwnClearance.slotsFactsB_true
#print axioms Tile.Construction.Select.OwnClearance.q6Run_getD
#print axioms Tile.Construction.Select.OwnClearance.station_ne_receiver
#print axioms Tile.Construction.Select.OwnClearance.ownReceiverClear
