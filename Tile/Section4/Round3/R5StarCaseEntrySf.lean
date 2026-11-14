/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCaseEntry
import Tile.Section4.Round3.R5StarSelectTakeRealized
import Tile.Section4.Round3.R5StarSelectTakeRealizedForced
import Tile.Section4.Round3.R5StarHeadBinder
import Tile.Section4.Round3.R5StarReceiverGeometry
import Tile.Section4.Round3.R5StarSelectClearance
import Tile.Section4.Round3.R5StarCbpStock
import Tile.Section4.Round3.R5StarSelectEntryRoot
import Tile.Section4.Round3.R5StarFupLinks

/-! # Prospective final-binder SELECT script

The actual authenticated HEAD supplies the encoded input and a final binder. The installed
SELECT option path skips earlier eligible flags and takes this binder; no actual exit is
assumed. All station roles through that prospective TAKE form `S_f`. Holding these tiles
and the claim forces a decoder witness, independently of the other CaseEntry residuals.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCaseEntrySf
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4 Tile.Section4.Paper Tile.Section4.Paper.SideEncoder
open R5StarHistory R5StarSource R5StarAdm0 R5StarCaseEntry R5StarCaseHeadNoClaim
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
abbrev sfW : Nat := (ScaleR5.widths code.tiles.length).1

/-- A final binder together with its prospective installed SELECT TAKE. The TAKE trace
retains the complete option path of all preceding columns. -/
structure SfPlan (c : ReceiverContext code) where
  p : Nat
  s : Fin 4
  hEnc : R5SelectPayload.Encodes code hcode (sfW (code := code)) c.original.bits p s
  jf : Fin code.tiles.length
  isF : markAt code hcode (CarriedWordSelection.recTile code p hEnc.1)
    (CarriedWordSelection.segDir s) jf = Mark.f
  take : SelectStationRole
  take_role : ScriptRole hcode hseed c take
  take_isTake : take.IsTake
  take_column : take.column.val = R5SelectSites.siteBit code.tiles.length (sfW (code := code))
    (R5StarSelectPrefixStations.bindingSite code.tiles.length p s jf.val)
  /-- At the final binder every installed current option emits TAKE. -/
  take_all_named : ∀ r ∈ (R5StarOutgoingSource.cbpData take.side take.odd).rows,
    r.s = take.trace.state → r.b = false →
    SelectPrefixEffect.namedTakeB r.s r.b r.bp r.t = true

/-- The installed even SELECT realizes the final binder's TAKE from the encoded input. -/
theorem SfPlan.nonempty_of_input_f (c : ReceiverContext code)
    (p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode (sfW (code := code)) c.original.bits p s)
    (jf : Fin code.tiles.length)
    (hf : markAt code hcode (CarriedWordSelection.recTile code p hEnc.1)
      (CarriedWordSelection.segDir s) jf = Mark.f) :
    Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) := by
  obtain ⟨take,hrole,htake,hcol,hall⟩ :=
    R5StarSelectTakeRealizedForced.takeRoleF_allOptions_exists
      (hcode := hcode) (hseed := hseed) c hEnc jf hf
  exact ⟨⟨p,s,hEnc,jf,hf,take,hrole,htake,hcol,hall⟩⟩


theorem prefixColumn_exists (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    ∃ tr : SelectColumn role.side role.odd role.word.bits
        ⟨j, lt_trans hj role.column.isLt⟩,
      tr.writtenPrefix = role.trace.writtenPrefix.take j ∧
      role.trace.writtenPrefix[j]? = some tr.row.bp ∧
      4 ≤ (R5StarOutgoingSource.cbpData role.side role.odd).keyOf tr.state := by
  have hjl : j < role.word.bits.length := lt_trans hj role.column.isLt
  have htake : role.word.bits.take role.column.val =
      role.word.bits.take j ++
        (role.word.bits[j] :: (role.word.bits.drop (j + 1)).take (role.column.val - j - 1)) := by
    have h1 : role.column.val = j + (role.column.val - j) := by omega
    have h2 : role.column.val - j = (role.column.val - j - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_add, List.drop_eq_getElem_cons hjl, h2, List.take_succ_cons]
  have hP := role.trace.path
  rw [htake] at hP
  obtain ⟨o₁, o₂, u, ho, P₁, P₂⟩ := R5StarSelectPrefixStations.outputPath_split _ _ hP
  cases P₂ with
  | cons _ _ _ out _ r hr hs hb hk _ =>
    refine ⟨⟨o₁, u, P₁, r, hr, hs, hb⟩, ?_, ?_, hk⟩
    · have hlen : o₁.length = j := by
        rw [P₁.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl)]
      change o₁ = role.trace.writtenPrefix.take j
      rw [ho, ← hlen, List.take_left]
    · have hlen : o₁.length = j := by
        rw [P₁.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl)]
      rw [ho, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
      rfl

/-- The column trace of an earlier column `j`, from `role`'s own option path. -/
def prefixColumn (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    SelectColumn role.side role.odd role.word.bits ⟨j, lt_trans hj role.column.isLt⟩ :=
  Classical.choose (prefixColumn_exists role j hj)

theorem prefixColumn_bp (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    role.trace.writtenPrefix[j]? = some (prefixColumn role j hj).row.bp :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).2.1

/-- The complete output history is retained, so each column belongs to the same option path. -/
theorem prefixColumn_writtenPrefix (role : SelectStationRole) (j : Nat)
    (hj : j < role.column.val) :
    (prefixColumn role j hj).writtenPrefix = role.trace.writtenPrefix.take j :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).1

/-- Every retained prefix column has a live installed table key. -/
theorem prefixColumn_key_live (role : SelectStationRole) (j : Nat)
    (hj : j < role.column.val) :
    4 ≤ (R5StarOutgoingSource.cbpData role.side role.odd).keyOf
      (prefixColumn role j hj).state :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).2.2

/-- The station of the earlier column `j` at `slot`, with `role`'s word, side, parity
and frame. -/
def prefixStation (role : SelectStationRole) (j : Nat) (hj : j < role.column.val)
    (slot : Fin ((R5StarOutgoingSource.cbpData role.side role.odd).slots
      (prefixColumn role j hj).row.b (prefixColumn role j hj).row.bp).length) :
    SelectStationRole where
  word := role.word
  side := role.side
  odd := role.odd
  column := ⟨j, lt_trans hj role.column.isLt⟩
  trace := prefixColumn role j hj
  slot := slot
  frame := role.frame
  frame_eq := role.frame_eq


def currentStation (take : SelectStationRole)
    (i : Fin (take.slot.val + 1)) : SelectStationRole where
  word := take.word
  side := take.side
  odd := take.odd
  column := take.column
  trace := take.trace
  slot := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_iff.mpr take.slot.isLt)⟩
  frame := take.frame
  frame_eq := take.frame_eq

def priorColumnRoles (take : SelectStationRole)
    (j : Fin take.column.val) : List SelectStationRole :=
  let tr := prefixColumn take j.val j.isLt
  (List.finRange
    ((R5StarOutgoingSource.cbpData take.side take.odd).slots
      tr.row.b tr.row.bp).length).map fun i =>
        prefixStation take j.val j.isLt i

def currentColumnRoles (take : SelectStationRole) : List SelectStationRole :=
  (List.finRange (take.slot.val + 1)).map (currentStation take)

def rolesThroughTake (take : SelectStationRole) : List SelectStationRole :=
  (List.finRange take.column.val).flatMap (priorColumnRoles take) ++
    currentColumnRoles take

theorem rolesThroughTake_scriptRole {c : ReceiverContext code} (P : SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∀ r ∈ rolesThroughTake P.take, ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, prefixStation] using P.take_role
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, currentStation] using P.take_role

theorem take_mem_rolesThroughTake {c : ReceiverContext code} (P : SfPlan (hcode := hcode) (hseed := hseed) c) :
    P.take ∈ rolesThroughTake P.take := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨⟨P.take.slot.val, Nat.lt_succ_self _⟩, List.mem_finRange _, ?_⟩
  cases P.take
  rfl

theorem pass_mem_rolesThroughTake {c : ReceiverContext code} (P : SfPlan (hcode := hcode) (hseed := hseed) c)
    (k : Nat)
    (hk : k < R5StarSelectPrefixStations.bindingSite
      code.tiles.length P.p P.s P.jf.val)
    (hlt : R5SelectSites.siteBit code.tiles.length (sfW (code := code)) k < P.take.column.val)
    (h8 : 8 < ((R5StarOutgoingSource.cbpData P.take.side P.take.odd).slots
      (prefixColumn P.take _ hlt).row.b
      (prefixColumn P.take _ hlt).row.bp).length) :
    prefixStation P.take _ hlt ⟨8,h8⟩ ∈
      rolesThroughTake P.take := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨⟨R5SelectSites.siteBit code.tiles.length (sfW (code := code)) k,hlt⟩,
    List.mem_finRange _, ?_⟩
  apply List.mem_map.mpr
  exact ⟨⟨8,h8⟩,List.mem_finRange _,rfl⟩

noncomputable def S_f (c : ReceiverContext code) : List SelectStationRole := by
  classical
  exact if h : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) then
    rolesThroughTake (Classical.choice h).take
  else []

/-- Every station selected by `S_f` belongs to the context's native even SELECT. -/
theorem S_f_scriptRole (c : ReceiverContext code) (r : SelectStationRole)
    (hr : r ∈ S_f (hcode := hcode) (hseed := hseed) c) :
    ScriptRole hcode hseed c r := by
  classical
  by_cases hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c)
  · simp only [S_f, dif_pos hp] at hr
    exact rolesThroughTake_scriptRole (Classical.choice hp) r hr
  · simp only [S_f, dif_neg hp, List.not_mem_nil] at hr

/-- The prescribed SELECT script misses losing sides' nonclaim intake material. -/
theorem losingIntakeSelectClear_sf : LosingIntakeSelectClear code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) :=
  R5StarSelectClearance.losingIntakeSelectClear _ S_f_scriptRole

/-- Every prescribed station lies in the strict block interior. -/
theorem deep_sf (c : ReceiverContext code) (r : SelectStationRole)
    (hr : r ∈ S_f (hcode := hcode) (hseed := hseed) c) :
    R5StarSeedInterior.Deep code.tiles.length r.position :=
  R5StarSelectClearance.station_deep c r (S_f_scriptRole c r hr)

/-- Every prospective station tile belongs to the repaired installed stock. -/
theorem station_mem_stock (r : SelectStationRole) :
    r.tile ∈ DelayDepositRepairStock.starInventory.stock := by
  change FrozenFrames.tile (CBPElbow.cbpFrameIndex r.side)
    (GlueLift.liftTile (fun l => FamilySelectSpelling.spell r.side (r.odd,l))
      ((R5StarOutgoingSource.cbpData r.side r.odd).tile r.station.sourceSlot.2.1
        r.trace.row)) ∈ _
  rw [R5StarCbpStock.render_eq]
  apply R5StarCbpStock.render_mem_star r.side r.odd
  exact (R5StarOutgoingSource.cbpData r.side r.odd).tile_mem_stock
    r.trace.row r.trace.row_mem r.station.sourceSlot
    (List.getElem_mem r.slot.isLt)

/-- Every positioned tile of the prescribed script belongs to the installed stock. -/
theorem entryScript_stock (c : ReceiverContext code) :
    ∀ a ∈ entryScript (S_f (hcode := hcode) (hseed := hseed) c),
      a.2 ∈ DelayDepositRepairStock.starInventory.stock := by
  intro a ha
  obtain ⟨r,_,rfl⟩ := mem_entryScript ha
  exact station_mem_stock r

/-- A positive finite range starts at zero. -/
theorem finRange_first {n : Nat} (hn : 0 < n) :
    ∃ (j : Fin n) (rest : List (Fin n)), List.finRange n = j :: rest ∧ j.val = 0 := by
  cases n with
  | zero => omega
  | succ n => exact ⟨0, (List.finRange n).map Fin.succ, List.finRange_succ, rfl⟩

/-- The prospective role list begins with column zero, slot zero. -/
theorem rolesThroughTake_first (take : SelectStationRole) (hcol : 0 < take.column.val) :
    ∃ (r : SelectStationRole) (rest : List SelectStationRole),
      rolesThroughTake take = r :: rest ∧ r.column.val = 0 ∧ r.slot.val = 0 := by
  obtain ⟨j,js,hjs,hj⟩ := finRange_first hcol
  let tr := prefixColumn take j.val j.isLt
  have hn : 0 < ((R5StarOutgoingSource.cbpData take.side take.odd).slots
      tr.row.b tr.row.bp).length := by
    obtain ⟨y,hy,-⟩ := (R5StarCbpStationLinks.cbp_good take.side take.odd).head
      tr.row.b tr.row.bp
    by_contra h
    have he : (R5StarOutgoingSource.cbpData take.side take.odd).slots
        tr.row.b tr.row.bp = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he] at hy
    simp only [List.head?_nil, reduceCtorEq] at hy
  obtain ⟨i,is,his,hi⟩ := finRange_first hn
  refine ⟨prefixStation take j.val j.isLt i,
    is.map (prefixStation take j.val j.isLt) ++
      (js.flatMap (priorColumnRoles take) ++ currentColumnRoles take), ?_, hj, hi⟩
  simp only [rolesThroughTake, hjs, List.flatMap_cons, priorColumnRoles, tr, his,
    List.map_cons, List.cons_append, List.append_assoc]

/-- The first entry of `S_f` is the native SELECT launch role. -/
theorem S_f_firstRole (c : ReceiverContext code)
    (i : Fin (S_f (hcode := hcode) (hseed := hseed) c).length) (hi : i.val = 0) :
    R5StarCaseClaimNoEntry.IsEntryRole hcode hseed c
      ((S_f (hcode := hcode) (hseed := hseed) c).get i) := by
  classical
  by_cases hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c)
  · let P := Classical.choice hp
    have hc : 0 < P.take.column.val := by
      rw [P.take_column]
      unfold R5SelectSites.siteBit
      omega
    obtain ⟨r,rest,hrs,hrcol,hrslot⟩ := rolesThroughTake_first P.take hc
    have hlist : S_f (hcode := hcode) (hseed := hseed) c = r :: rest := by
      simpa only [S_f, dif_pos hp] using hrs
    have he : (S_f (hcode := hcode) (hseed := hseed) c).get i = r := by
      simp only [List.get_eq_getElem, hi, hlist, List.getElem_cons_zero]
    have hr := S_f_scriptRole c r (by rw [hlist]; exact List.mem_cons_self)
    rw [he]
    exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,hrcol,hrslot⟩
  · have hz : (S_f (hcode := hcode) (hseed := hseed) c).length = 0 := by
      simp only [S_f, dif_neg hp, List.length_nil]
    have := i.isLt
    omega

/-- The actual entry ancestor supplies the first prescribed station's parent. -/
theorem entryRootPresent_sf : EntryRootPresent code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) :=
  R5StarSelectEntryRoot.entryRootPresent _ S_f_firstRole

/-- An empty-input installed path emits nothing and keeps its control. -/
theorem outputPath_nil {D : PassDriverSelect.Data} {s t : Nat} {out : List Bool}
    (h : SelectPrefixEffect.OutputPath D s [] out t) : out = [] ∧ s = t := by
  cases h
  exact ⟨rfl,rfl⟩

/-- Two consecutive columns that retain the same complete output history have
matching control states. This uses option functionality, not output-only station aliases. -/
theorem column_state_join (side : Fin 4) (odd : Bool) (hW :
    (R5StarOutgoingSource.cbpData side odd).WF) (word : List Bool) (j : Nat)
    (hj : j < word.length) (hnext : j + 1 < word.length)
    (a : SelectColumn side odd word ⟨j,hj⟩)
    (b : SelectColumn side odd word ⟨j+1,hnext⟩)
    (hout : b.writtenPrefix = a.writtenPrefix ++ [a.row.bp]) :
    b.row.s = a.row.t := by
  have hpath := b.path
  rw [List.take_succ_eq_append_getElem hj] at hpath
  obtain ⟨o₁,o₂,u,ho,P₁,P₂⟩ := R5StarSelectPrefixStations.outputPath_split _ _ hpath
  cases P₂ with
  | cons _ _ _ out _ r hr hs hb hk hn =>
    obtain ⟨ho0,hend⟩ := outputPath_nil hn
    have hlen : a.writtenPrefix.length = o₁.length := by rw [a.path.length, P₁.length]
    have hp := List.append_inj (hout.symm.trans (by simpa only [ho0] using ho)) hlen
    have hstate := R5StarReturnTake.outputPath_unique hW a.path P₁ hp.1
    have hbp : r.bp = a.row.bp := by exact (List.cons.inj hp.2).1.symm
    have hrow : r = a.row := PassDriverSelect.Data.row_eq_of_opts _ hW.optsFun_prop
      a.row r a.row_mem hr (hs.trans (hstate.symm.trans a.source_eq.symm))
      (hb.trans a.read_eq.symm) hbp
    exact b.source_eq.trans (hend.symm.trans (congrArg PassDriverSelect.Row.t hrow))

/-- The selected prefix trace, including the TAKE column itself. -/
def columnTrace (take : SelectStationRole) (j : Nat) (hj : j ≤ take.column.val) :
    SelectColumn take.side take.odd take.word.bits ⟨j,lt_of_le_of_lt hj take.column.isLt⟩ :=
  if h : j < take.column.val then prefixColumn take j h else by
    have he : j = take.column.val := le_antisymm hj (Nat.le_of_not_gt h)
    subst j
    exact take.trace

theorem columnTrace_of_lt (take : SelectStationRole) (j : Nat) (hj : j < take.column.val) :
    columnTrace take j (Nat.le_of_lt hj) = prefixColumn take j hj := by
  simp only [columnTrace, dif_pos hj]

theorem columnTrace_last (take : SelectStationRole) :
    columnTrace take take.column.val le_rfl = take.trace := by
  simp only [columnTrace, dif_neg (Nat.lt_irrefl _)]

/-- Every selected column retains the complete emitted prefix of the final TAKE. -/
theorem columnTrace_writtenPrefix (take : SelectStationRole) (j : Nat)
    (hj : j ≤ take.column.val) :
    (columnTrace take j hj).writtenPrefix = take.trace.writtenPrefix.take j := by
  by_cases hlt : j < take.column.val
  · simpa only [columnTrace, dif_pos hlt] using prefixColumn_writtenPrefix take j hlt
  · have he : j = take.column.val := le_antisymm hj (Nat.le_of_not_gt hlt)
    subst j
    rw [columnTrace_last]
    have hlen : take.trace.writtenPrefix.length = take.column.val := by
      rw [take.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact (List.take_of_length_le (Nat.le_of_eq hlen)).symm

/-- Consecutive retained columns are consecutive states of the same installed path. -/
theorem columnTrace_join (take : SelectStationRole) (hodd : take.odd = false)
    (j : Nat) (hj : j < take.column.val) :
    (columnTrace take (j+1) (Nat.succ_le_iff.mpr hj)).row.s =
      (columnTrace take j (Nat.le_of_lt hj)).row.t := by
  apply column_state_join take.side take.odd
    (by rw [hodd]; exact R5StarSelectExitTake.evenData_wf take.side)
    take.word.bits j (lt_trans hj take.column.isLt)
    (lt_of_le_of_lt (Nat.succ_le_iff.mpr hj) take.column.isLt)
  rw [columnTrace_writtenPrefix, columnTrace_writtenPrefix]
  have hjout : j < take.trace.writtenPrefix.length := by
    rw [take.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact hj
  rw [List.take_succ_eq_append_getElem hjout]
  have hb := prefixColumn_bp take j hj
  rw [List.getElem?_eq_getElem hjout] at hb
  rw [columnTrace_of_lt, Option.some.inj hb]

/-- The full placed station list at any retained column. -/
def columnMoves (take : SelectStationRole) (j : Fin (take.column.val+1)) :
    List R5StarDeliveryLinks.Move :=
  R5StarCbpStationLinks.stationMoves take.side take.odd take.frame take.word.bits.length j.val
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row

/-- Every retained column is nonempty, by the installed launch slot. -/
theorem columnMoves_pos (take : SelectStationRole) (j : Fin (take.column.val+1)) :
    0 < (columnMoves take j).length := by
  unfold columnMoves R5StarCbpStationLinks.stationMoves
  rw [List.length_map]
  obtain ⟨y,hy,-⟩ := (R5StarCbpStationLinks.cbp_good take.side take.odd).head
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.b
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.bp
  by_contra hn
  have he : (R5StarOutgoingSource.cbpData take.side take.odd).slots
      (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.b
      (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.bp = [] :=
    List.length_eq_zero_iff.mp (by omega)
  simp only [he, List.head?_nil, reduceCtorEq] at hy

/-- All full columns through the final TAKE form one serial chain. -/
theorem fullColumns_serial (take : SelectStationRole) (hodd : take.odd = false) :
    R5StarDeliveryLinks.Serial ((List.finRange (take.column.val+1)).flatMap (columnMoves take)) := by
  refine (R5StarFupLinks.serial_flatMap_succ take.column.val (columnMoves take)
    (fun j => R5StarCbpStationLinks.station_serial take.side take.odd take.frame take.frame_eq
      take.word.bits.length j.val _)
    (fun j => List.ne_nil_of_length_pos (columnMoves_pos take j)) ?_).1
  intro j a b ha hb
  have h₁ := columnMoves_pos take j.castSucc
  have h₂ := columnMoves_pos take j.succ
  have hg₁ : (columnMoves take j.castSucc)[(columnMoves take j.castSucc).length-1]'(by omega) = a := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    exact Option.some.inj ha
  have hg₂ : (columnMoves take j.succ)[0]'h₂ = b := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h₂] at hb
    exact Option.some.inj hb
  rw [← hg₁, ← hg₂]
  exact R5StarCbpStationLinks.column_seam take.side take.odd take.frame take.frame_eq
    take.word.bits.length j.val (lt_of_le_of_lt (Nat.succ_le_iff.mpr j.isLt) take.column.isLt)
    _ _ (columnTrace_join take hodd j.val j.isLt) h₁ h₂

/-- Enumerating a list by its finite indices preserves its mapped contents. -/
theorem map_finRange_get {α β : Type*} (l : List α) (f : α → β) :
    (List.finRange l.length).map (fun i : Fin l.length => f (l.get i)) = l.map f := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem]
    rfl

/-- Finite indices through a cut enumerate precisely the corresponding list prefix. -/
theorem map_finRange_take {α β : Type*} (l : List α) (f : α → β)
    (k : Nat) (hk : k ≤ l.length) :
    (List.finRange k).map (fun i : Fin k => f (l.get ⟨i.val,Nat.lt_of_lt_of_le i.isLt hk⟩)) =
      (l.map f).take k := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_take,
      Nat.min_eq_left hk]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_take, List.get_eq_getElem]
    rfl

/-- A completed earlier role column is exactly its positioned station list. -/
theorem entryScript_priorColumn (take : SelectStationRole) (j : Fin take.column.val) :
    entryScript (priorColumnRoles take j) = columnMoves take j.castSucc := by
  let tr := prefixColumn take j.val j.isLt
  let f := fun slot : PassDriverSelect.Slot =>
    (take.frame.place (Position.translate
        (R5StarOutgoingSource.cbpStationOrigin take.side take.odd take.word.bits.length j.val)
        slot.1),
      FrozenFrames.tile (CBPElbow.cbpFrameIndex take.side)
        (GlueLift.liftTile (fun l => FamilySelectSpelling.spell take.side (take.odd,l))
          ((R5StarOutgoingSource.cbpData take.side take.odd).tile slot.2.1 tr.row)))
  have he := map_finRange_get
    ((R5StarOutgoingSource.cbpData take.side take.odd).slots tr.row.b tr.row.bp) f
  calc
    entryScript (priorColumnRoles take j) =
        (List.finRange ((R5StarOutgoingSource.cbpData take.side take.odd).slots
          tr.row.b tr.row.bp).length).map (fun i => f
            (((R5StarOutgoingSource.cbpData take.side take.odd).slots tr.row.b tr.row.bp).get i)) := by
      unfold entryScript priorColumnRoles
      rw [List.map_map]
      rfl
    _ = ((R5StarOutgoingSource.cbpData take.side take.odd).slots tr.row.b tr.row.bp).map f := he
    _ = columnMoves take j.castSucc := by
      unfold columnMoves
      simp only [Fin.val_castSucc]
      rw [columnTrace_of_lt take j.val j.isLt]
      rfl

/-- The roles in the TAKE column enumerate its positioned station prefix. -/
theorem entryScript_currentColumn (take : SelectStationRole) :
    entryScript (currentColumnRoles take) =
      (columnMoves take (Fin.last take.column.val)).take (take.slot.val+1) := by
  let f := fun slot : PassDriverSelect.Slot =>
    (take.frame.place (Position.translate
        (R5StarOutgoingSource.cbpStationOrigin take.side take.odd take.word.bits.length
          take.column.val) slot.1),
      FrozenFrames.tile (CBPElbow.cbpFrameIndex take.side)
        (GlueLift.liftTile (fun l => FamilySelectSpelling.spell take.side (take.odd,l))
          ((R5StarOutgoingSource.cbpData take.side take.odd).tile slot.2.1 take.trace.row)))
  have he := map_finRange_take
    ((R5StarOutgoingSource.cbpData take.side take.odd).slots take.trace.row.b take.trace.row.bp)
    f (take.slot.val+1) (Nat.succ_le_iff.mpr take.slot.isLt)
  calc
    entryScript (currentColumnRoles take) =
        (List.finRange (take.slot.val+1)).map (fun i => f
          (((R5StarOutgoingSource.cbpData take.side take.odd).slots
            take.trace.row.b take.trace.row.bp).get
              ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_iff.mpr take.slot.isLt)⟩)) := by
      unfold entryScript currentColumnRoles
      rw [List.map_map]
      rfl
    _ = (((R5StarOutgoingSource.cbpData take.side take.odd).slots
      take.trace.row.b take.trace.row.bp).map f).take (take.slot.val+1) := he
    _ = (columnMoves take (Fin.last take.column.val)).take (take.slot.val+1) := by
      congr 1
      unfold columnMoves
      simp only [Fin.val_last,columnTrace_last]
      rfl

/-- The prescribed physical list is a prefix of all full columns through the TAKE. -/
theorem entryScript_throughTake_prefix (take : SelectStationRole) :
    ∃ k, entryScript (rolesThroughTake take) =
      ((List.finRange (take.column.val+1)).flatMap (columnMoves take)).take k := by
  let prior := entryScript ((List.finRange take.column.val).flatMap (priorColumnRoles take))
  have hprior : prior = (List.finRange take.column.val).flatMap
      (fun j => columnMoves take j.castSucc) := by
    simp only [prior, entryScript, List.map_flatMap]
    congr 1
    funext j
    exact entryScript_priorColumn take j
  have hfull : (List.finRange (take.column.val+1)).flatMap (columnMoves take) =
      prior ++ columnMoves take (Fin.last take.column.val) := by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hprior]
  refine ⟨prior.length + (take.slot.val+1), ?_⟩
  rw [hfull, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [← entryScript_currentColumn]
  simp only [rolesThroughTake, entryScript, List.map_append, prior]

/-- Every prescribed move links positively to its predecessor in the physical list. -/
theorem rolesThroughTake_serial (take : SelectStationRole) (hodd : take.odd = false) :
    R5StarDeliveryLinks.Serial (entryScript (rolesThroughTake take)) := by
  obtain ⟨k,hk⟩ := entryScript_throughTake_prefix take
  rw [hk]
  exact (fullColumns_serial take hodd).take k

/-- At simulator temperature one a serial chain supplies all nonfirst script parents. -/
theorem scriptParent_of_serial (script : List R5StarDeliveryLinks.Move)
    (hs : R5StarDeliveryLinks.Serial script) (i : Fin script.length) (hi : 0 < i.val) :
    R5StarFirstMissing.ScriptParent (simulator code hcode hseed) script i := by
  have hp : i.val-1+1 = i.val := Nat.sub_add_cancel hi
  have hlt : i.val-1 < i.val := Nat.sub_lt hi Nat.zero_lt_one
  have hslt : i.val-1+1 < script.length := by rw [hp]; exact i.isLt
  obtain ⟨e,he,hbond⟩ := hs (i.val-1) hslt
  refine ⟨e,⟨i.val-1,lt_trans hlt i.isLt⟩,hlt,?_,?_⟩
  · simpa only [List.get_eq_getElem, hp] using he.symm
  · rw [R5StarConstruction.simulator_temperature, R5StarConstruction.simulator_glue]
    simpa only [List.get_eq_getElem, hp] using (Nat.succ_le_iff.mpr hbond)

/-- Every CaseEntry context has the final-binder plan, from its actual HEAD. -/
theorem sfPlanExists : Setting4 code hcode hseed fun _ _ _ _ _ c =>
    Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
  obtain ⟨head, -, ⟨col,idx,hreg,hcol,hidx⟩, -⟩ :=
    R5StarReceiverIdentity.receiver_head_root ancestry hclaim
  obtain ⟨p,s,hEnc,⟨jf,hf⟩,-⟩ := R5StarHeadBinder.actualHeadHasBinder
    (R5StarReceiverGeometry.receiverGeometry code hcode hseed)
    ancestry head c col idx hreg hcol hidx
  exact SfPlan.nonempty_of_input_f c p s hEnc jf hf

/-- The final-binder list has installed tiles, earlier positive parents and strict depth. -/
theorem entryScript_sf : EntryScript code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
  refine ⟨S_f_scriptRole c, entryScript_stock c, ?_, deep_sf c⟩
  have hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) :=
    sfPlanExists st placements run raw ancestry materials child c hclaim hsel hund
  have hS : S_f (hcode := hcode) (hseed := hseed) c =
      rolesThroughTake (Classical.choice hp).take := by simp only [S_f, dif_pos hp]
  rw [hS]
  intro i hi
  exact scriptParent_of_serial _
    (rolesThroughTake_serial (Classical.choice hp).take (Classical.choice hp).take_role.2.2.1) i hi

theorem passStation_facts (context : ReceiverContext code) (take : SelectStationRole)
    (hrole : R5StarCaseEntry.ScriptRole hcode hseed context take)
    (j : Nat) (hlt : R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 j <
      take.column.val)
    (hb : (prefixColumn take _ hlt).row.b = false) (hbp : (prefixColumn take _ hlt).row.bp = false)
    (h8 : 8 < ((R5StarOutgoingSource.cbpData take.side take.odd).slots
      (prefixColumn take _ hlt).row.b (prefixColumn take _ hlt).row.bp).length) :
    (prefixStation take _ hlt ⟨8, h8⟩).position =
        Blocks.cellOf (ReprR5.blockScale code.tiles.length)
          (Paper.GridLayout.slice.embed context.receiver)
          (R5SelectSites.station code.tiles.length (2 + context.side) j) ∧
      (R5StarConstruction.layout code hcode hseed 0 []).IsPass (2 + context.side) j
        (prefixStation take _ hlt ⟨8, h8⟩).tile := by
  obtain ⟨hw, hs, hodd, hframe⟩ := hrole
  set r := prefixStation take _ hlt ⟨8, h8⟩ with hr
  have hodd' : r.odd = false := hodd
  have hb' : r.trace.row.b = false := hb
  have hbp' : r.trace.row.bp = false := hbp
  have hslot : r.slot.val = 8 := rfl
  have hloc := R5StarStationCell.commit_slot_eight r hodd' hb' hslot
  have hlenw : take.word.bits.length = ScaleR5.wordLengthR5 code.tiles.length := by
    rw [hw]; exact R5StarFirstDecodeChronology.selectWord_length context
  have hm : r.column.val < ScaleR5.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact lt_trans hlt take.column.isLt
  have hpos := R5StarStationCell.commit_position hcode hseed context r hframe hloc hm
  refine ⟨hpos, ?_⟩
  rw [R5StarConstruction.pass_iff]
  have hside : r.side = MacroSeedR5Lane.sideIdx (2 + context.side) := by
    change take.side = _
    rw [hs]; rfl
  rw [← hside]
  exact R5StarTakeDecode.pass_tile r hodd' hb' hslot hbp'

/-- **Exact decode of a prospective SELECT** (`ScriptDecodesExact`, ∀-context form):
a receiver context whose input encodes a SELECT row, an even TAKE station of its native
SELECT at site `k` with positional candidate `t`, and any raw assembly holding the claim,
the TAKE tile and the PASS tiles of every earlier site: the receiver decodes to `t`. -/
theorem take_decodes_exact (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      context.original.bits p s)
    (take : SelectStationRole) (hrole : R5StarCaseEntry.ScriptRole hcode hseed context take)
    (htake : take.IsTake) (k : Nat) (hk : k < R5SelectSites.siteCount code.tiles.length)
    (hcol : take.column.val =
      R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k)
    (t : TileType 2 (GluePort code.Label))
    (hcand : R5SelectSites.cand code code.tiles.length (2 + context.side) k = some t)
    (X : RawAssembly 3 (GluePort String))
    (hclaim : X (context.centre hcode hseed) = some context.claimTile)
    (htakeX : X take.position = some take.tile)
    (hpassX : ∀ j, j < k → ∀ (hlt : R5SelectSites.siteBit code.tiles.length
        (ScaleR5.widths code.tiles.length).1 j < take.column.val)
      (h8 : 8 < ((R5StarOutgoingSource.cbpData take.side take.odd).slots
        (prefixColumn take _ hlt).row.b (prefixColumn take _ hlt).row.bp).length),
      X (prefixStation take _ hlt ⟨8, h8⟩).position =
        some (prefixStation take _ hlt ⟨8, h8⟩).tile) :
    (representation code hcode hseed).represented Paper.GridLayout.slice X context.receiver =
      some t := by
  have hrole' := hrole
  obtain ⟨hw, hs, hodd, hframe⟩ := hrole'
  have hsideIdx : take.side = MacroSeedR5Lane.sideIdx (2 + context.side) := by rw [hs]; rfl
  change (R5StarConstruction.layout code hcode hseed 0 []).decode
    (Blocks.extract (ReprR5.blockScale code.tiles.length) X
      (Paper.GridLayout.slice.embed context.receiver)) = some t
  have hns : R5StarCbpTakeExclusion.NSTile context.claimTile :=
    (R5StarTakeClassification.receiver_excl hcode hseed context .claim).1
  apply CommitDecoder.CommitLayout.decode_commit _ (τ := context.claimTile)
    (d := 2 + context.side) (k := k)
  · rw [Blocks.extract_apply, R5StarRootOwnership.layout_center,
      ← R5StarReceiverCube.context_centre (hcode := hcode) (hseed := hseed) context]
    exact hclaim
  · rw [R5StarTakeDecode.layout_seedOf]
    change R5CommonSeedSourceDecoder.sourceSeedOf code hseed context.claimTile = none
    unfold R5CommonSeedSourceDecoder.sourceSeedOf
    rw [if_neg hns.ne_sourceCentre]
  · exact R5StarTakeDecode.claim_sideOf context
  · refine ⟨by rw [R5StarRootOwnership.layout_entryCount]; exact hk, ⟨take.tile, ?_, ?_⟩, ?_⟩
    · rw [Blocks.extract_apply, R5StarRootOwnership.layout_station,
        ← R5StarTakeAddress.take_position hcode hseed context take hodd hframe htake k hk hcol]
      exact htakeX
    · rw [R5StarConstruction.take_iff, ← hsideIdx]
      exact R5StarTakeDecode.take_tile_prime take hodd htake k
    · intro j hj
      obtain ⟨hlt, hbOld, hbpOld⟩ := R5StarSelectPrefixStations.site_bits
        context hEnc take hw hodd htake k hk hcol j hj
      have hb : (prefixColumn take _ hlt).row.b = false := by
        have hread := (prefixColumn take _ hlt).read_eq
        have hold := R5StarSelectPrefixStations.prefixColumn_b take _ hlt
        exact hread.trans (hold.symm.trans hbOld)
      have hbp : (prefixColumn take _ hlt).row.bp = false := by
        have hnew := prefixColumn_bp take _ hlt
        have hold := R5StarSelectPrefixStations.prefixColumn_bp take _ hlt
        rw [hbpOld] at hold
        exact Option.some.inj (hnew.symm.trans hold)
      have h8 := R5StarSelectPrefixStations.slot_eight_lt take.side take.odd _ (prefixColumn take _ hlt).row.bp hodd hb
      obtain ⟨hpos, hpass⟩ := passStation_facts context take hrole j hlt hb hbp h8
      refine ⟨_, ?_, hpass⟩
      rw [Blocks.extract_apply, R5StarRootOwnership.layout_station, ← hpos]
      exact hpassX j hj hlt h8
  · rw [R5StarTakeDecode.layout_entry]; exact hcand


theorem scriptForcesDecode_sf :
    ScriptForcesDecode code hcode hseed
      (S_f (code := code) (hcode := hcode) (hseed := hseed)) := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
  have hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) :=
    sfPlanExists st placements run raw ancestry materials child c hclaim hsel hund
  let P := Classical.choice hp
  simp only [S_f, dif_pos hp]
  intro X hclaimX hall

  let k := R5StarSelectPrefixStations.bindingSite
    code.tiles.length P.p P.s P.jf.val
  have hk : k < R5SelectSites.siteCount code.tiles.length :=
    R5StarSelectPrefixStations.bindingSite_lt P.hEnc.1 P.s P.jf.isLt
  have hcand : R5SelectSites.cand code code.tiles.length (2 + c.side) k =
      some (SideEncoder.tileAt code P.jf) :=
    R5StarSelectPrefixStations.cand_bindingSite P.hEnc.1 P.s (2 + c.side) P.jf

  have hclaimX' : X (c.centre hcode hseed) = some c.claimTile := by
    change X (c.centre hcode hseed) = some c.claimTile at hclaimX
    exact hclaimX

  have htakeX : X P.take.position = some P.take.tile := by
    exact hall _ (List.mem_map.mpr ⟨P.take, take_mem_rolesThroughTake P, rfl⟩)

  have hpassX : ∀ j, j < k →
      ∀ (hlt : R5SelectSites.siteBit code.tiles.length (sfW (code := code)) j < P.take.column.val)
        (h8 : 8 < ((R5StarOutgoingSource.cbpData P.take.side P.take.odd).slots
          (prefixColumn P.take _ hlt).row.b
          (prefixColumn P.take _ hlt).row.bp).length),
        X (prefixStation P.take _ hlt ⟨8,h8⟩).position =
          some (prefixStation P.take _ hlt ⟨8,h8⟩).tile := by
    intro j hj hlt h8
    exact hall _ (List.mem_map.mpr
      ⟨_, pass_mem_rolesThroughTake P j hj hlt h8, rfl⟩)

  have hdec := take_decodes_exact
    (hcode := hcode) (hseed := hseed) c P.hEnc P.take P.take_role P.take_isTake
    k hk P.take_column (SideEncoder.tileAt code P.jf) hcand
    X hclaimX' htakeX hpassX
  rw [hdec]
  exact Option.some_ne_none _

#print axioms entryScript_sf
#print axioms column_state_join
#print axioms columnTrace_join
#print axioms fullColumns_serial
#print axioms station_mem_stock
#print axioms S_f_firstRole
#print axioms entryRootPresent_sf
#print axioms losingIntakeSelectClear_sf
#print axioms deep_sf
#print axioms sfPlanExists
#print axioms scriptForcesDecode_sf
end
end Tile.Section4.Round3.R5StarCaseEntrySf
