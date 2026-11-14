/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectClearance
import Tile.Section4.Round3.R5SelectRowGeom
import Tile.Section4.Round3.R5SelectBondGraph

/-! # Geometry and the first eight full tiles of an anchored SELECT station

The even slot range and its unique left endpoint make station columns
disjoint. Before read-zero's SA slot, both write shapes have the same eight
whole slots; their kinds read only the source-state selector. A single
prospective shape's position Nodup supplies index uniqueness.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSelectPrefixGeometry
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarCaseEntry R5StarOwnIntakeRet R5StarSelectClearance
open PassDriverSelect
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem slotPos (r : SelectStationRole) (hodd : r.odd = false) :
    R5SelectRowGeom.SlotPos r.side r.station.localPosition := by
  refine ⟨r.trace.row.b,r.trace.row.bp,r.station.sourceSlot,?_,rfl⟩
  have h : r.station.sourceSlot ∈
      (R5StarOutgoingSource.cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp :=
    List.getElem_mem _
  simpa only [R5StarOutgoingSource.cbpData,hodd,Bool.false_eq_true,↓reduceIte] using h

theorem station_origin (r : SelectStationRole) :
    r.localPosition = ![32 * (r.column.val : ℤ),0,0] + r.station.localPosition := by
  unfold SelectStationRole.localPosition
  rw [R5StarTakeAddress.cbpStationOrigin_eq _ _ _ _ r.column.isLt]
  rfl

/-- Equal anchored station positions fix both the column and the local source slot. -/
theorem anchored_position_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (h : a.position = b.position) :
    a.column.val = b.column.val ∧ a.station.localPosition = b.station.localPosition := by
  rw [station_lane c a ha,station_lane c b hb] at h
  have hq := place_inj c h
  have hloc : a.localPosition = b.localPosition := by
    funext i
    have hi := congrFun hq i
    simp only [Position.translate_apply] at hi
    omega
  rw [station_origin a,station_origin b] at hloc
  have h0 := congrFun hloc 0
  have h1 := congrFun hloc 1
  have h2 := congrFun hloc 2
  simp only [Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons,zero_add] at h0 h1 h2
  obtain ⟨⟨ax0,ax1,-⟩,aw,a31,-⟩ := R5SelectRowGeom.slotPos_range _ _ (slotPos a ha.2.2.1)
  obtain ⟨⟨bx0,bx1,-⟩,bw,b31,-⟩ := R5SelectRowGeom.slotPos_range _ _ (slotPos b hb.2.2.1)
  have hc : a.column.val = b.column.val := by
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
    · have hb0 : b.station.localPosition 0 = -1 := by omega
      have ha0 : a.station.localPosition 0 = 31 := by omega
      rcases bw with bw | bw
      · exact bw hb0
      · apply a31
        funext i
        fin_cases i
        · simpa [PassDriverSelect.pos] using ha0
        · have := congrFun bw 1
          simp [PassDriverSelect.pos] at this ⊢
          omega
        · have := congrFun bw 2
          simp [PassDriverSelect.pos] at this ⊢
          omega
    · have ha0 : a.station.localPosition 0 = -1 := by omega
      have hb0 : b.station.localPosition 0 = 31 := by omega
      rcases aw with aw | aw
      · exact aw ha0
      · apply b31
        funext i
        fin_cases i
        · simpa [PassDriverSelect.pos] using hb0
        · have := congrFun aw 1
          simp [PassDriverSelect.pos] at this ⊢
          omega
        · have := congrFun aw 2
          simp [PassDriverSelect.pos] at this ⊢
          omega
  refine ⟨hc,?_⟩
  funext i
  fin_cases i <;> simp at * <;> omega

private def pref8 (d : Fin 4) : List Slot :=
  ((FamilySelect.evenData d).slots false false).take 8

private theorem pref8_eq (d : Fin 4) (bp : Bool) :
    ((FamilySelect.evenData d).slots false bp).take 8 = pref8 d := by
  fin_cases d <;> cases bp <;> decide +kernel

private theorem pref8_closed (d : Fin 4) :
    (pref8 d).all (fun z => Data.closedB z.2.1 [Sel.s]) = true := by
  fin_cases d <;> decide +kernel

theorem pref8_get (d : Fin 4) (bp bp' : Bool) (i : Nat) (hi : i < 8) :
    ((FamilySelect.evenData d).slots false bp)[i]? =
      ((FamilySelect.evenData d).slots false bp')[i]? := by
  have h := congrArg (fun l : List Slot => l[i]?)
    ((pref8_eq d bp).trans (pref8_eq d bp').symm)
  simpa only [List.getElem?_take_of_lt hi] using h

/-- First-eight symbolic full tiles depend only on the row's source state. -/
theorem preSA_symbolic (d : Fin 4) (r r' : Row)
    (hs : r.s = r'.s) (i : Nat) (hi : i < 8) (x x' : Slot)
    (hx : ((FamilySelect.evenData d).slots false r.bp)[i]? = some x)
    (hx' : ((FamilySelect.evenData d).slots false r'.bp)[i]? = some x') :
    x = x' ∧ (FamilySelect.evenData d).tile x.2.1 r =
      (FamilySelect.evenData d).tile x'.2.1 r' := by
  have he : x = x' := Option.some.inj
    (hx.symm.trans ((pref8_get d r.bp r'.bp i hi).trans hx'))
  subst x'
  have hpref : (pref8 d)[i]? = some x := by
    have h := congrArg (fun l : List Slot => l[i]?) (pref8_eq d r.bp)
    rw [List.getElem?_take_of_lt hi] at h
    exact h.symm.trans hx
  have hc := List.all_eq_true.mp (pref8_closed d) x (List.mem_of_getElem? hpref)
  refine ⟨rfl,?_⟩
  apply (FamilySelect.evenData d).closedB_sound x.2.1 [Sel.s] hc r' r
  change [r.s] = [r'.s]
  rw [hs]

theorem trace_read_getD (r : SelectStationRole) :
    r.trace.row.b = r.word.bits.getD r.column.val false := by
  rw [List.getD_eq_getElem _ _ r.column.isLt]
  exact r.trace.read_eq

/-- At a shared anchored position before SA, even read-zero full physical tiles agree.
Written bits and target states remain unrestricted. -/
theorem preSA_tile_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (hpos : a.position = b.position) (hsource : a.trace.row.s = b.trace.row.s)
    (hread : a.trace.row.b = false) (hslot : a.slot.val < 8) : a.tile = b.tile := by
  obtain ⟨hcol,hloc⟩ := anchored_position_eq c a b ha hb hpos
  have hside : a.side = b.side := ha.2.1.trans hb.2.1.symm
  have hread' : b.trace.row.b = false := by
    have hreads : a.trace.row.b = b.trace.row.b := by
      rw [trace_read_getD a,trace_read_getD b]
      have haw := congrArg (fun w : R5StarOutgoingSource.WordVersion => w.bits.getD a.column.val false) ha.1
      have hbw := congrArg (fun w : R5StarOutgoingSource.WordVersion => w.bits.getD b.column.val false) hb.1
      exact haw.trans ((congrArg (fun k => c.selectWord.bits.getD k false) hcol).trans hbw.symm)
    exact hreads.symm.trans hread
  have hDa : R5StarOutgoingSource.cbpData a.side a.odd = FamilySelect.evenData a.side := by
    rw [ha.2.2.1]; rfl
  have hDb : R5StarOutgoingSource.cbpData b.side b.odd = FamilySelect.evenData a.side := by
    rw [hb.2.2.1,← hside]; rfl
  have hga : ((FamilySelect.evenData a.side).slots false a.trace.row.bp)[a.slot.val]? =
      some a.station.sourceSlot := by
    have h : ((R5StarOutgoingSource.cbpData a.side a.odd).slots
        a.trace.row.b a.trace.row.bp)[a.slot.val]? = some a.station.sourceSlot :=
      List.getElem?_eq_getElem a.slot.isLt
    simpa only [hDa,hread] using h
  have hgb : ((FamilySelect.evenData a.side).slots false b.trace.row.bp)[b.slot.val]? =
      some b.station.sourceSlot := by
    have h : ((R5StarOutgoingSource.cbpData b.side b.odd).slots
        b.trace.row.b b.trace.row.bp)[b.slot.val]? = some b.station.sourceSlot :=
      List.getElem?_eq_getElem b.slot.isLt
    simpa only [hDb,hread'] using h
  have hmatch : ((FamilySelect.evenData a.side).slots false b.trace.row.bp)[a.slot.val]? =
      some a.station.sourceSlot := (pref8_get a.side a.trace.row.bp b.trace.row.bp _ hslot).symm.trans hga
  have hn : (((FamilySelect.evenData a.side).slots false b.trace.row.bp).map Prod.fst).Nodup :=
    R5SelectBondGraph.shape_pos_nodup a.side false b.trace.row.bp
  have hi : a.slot.val < (((FamilySelect.evenData a.side).slots false b.trace.row.bp).map Prod.fst).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hmatch).1
  have hidx : a.slot.val = b.slot.val := by
    apply (List.getElem?_inj hi hn).mp
    rw [List.getElem?_map,hmatch,List.getElem?_map,hgb]
    exact congrArg some hloc
  rw [← hidx] at hgb
  have hraw := (preSA_symbolic a.side a.trace.row b.trace.row hsource
    a.slot.val hslot a.station.sourceSlot b.station.sourceSlot hga hgb).2
  have hraw' : a.station.rawTile = b.station.rawTile := by
    unfold R5StarOutgoingSource.CbpStationRole.rawTile
    change (R5StarOutgoingSource.cbpData a.side a.odd).tile a.station.sourceSlot.2.1 a.trace.row =
      (R5StarOutgoingSource.cbpData b.side b.odd).tile b.station.sourceSlot.2.1 b.trace.row
    rw [hDa,hDb]
    exact hraw
  unfold SelectStationRole.tile R5StarOutgoingSource.CbpStationRole.fullTile
    R5StarOutgoingSource.CbpStationRole.sourceTile
  change FrozenFrames.tile (CBPElbow.cbpFrameIndex a.side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell a.side (a.odd,l)) a.station.rawTile) =
    FrozenFrames.tile (CBPElbow.cbpFrameIndex b.side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell b.side (b.odd,l)) b.station.rawTile)
  rw [ha.2.2.1,hb.2.2.1,hside,hraw']

/-- A shared anchored position in the same complete row has the same full tile. -/
theorem sameRow_tile_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (hpos : a.position = b.position) (hrow : a.trace.row = b.trace.row) :
    a.tile = b.tile := by
  obtain ⟨hcol,hloc⟩ := anchored_position_eq c a b ha hb hpos
  have hside : a.side = b.side := ha.2.1.trans hb.2.1.symm
  have hDa : R5StarOutgoingSource.cbpData a.side a.odd = FamilySelect.evenData a.side := by
    rw [ha.2.2.1]; rfl
  have hDb : R5StarOutgoingSource.cbpData b.side b.odd = FamilySelect.evenData a.side := by
    rw [hb.2.2.1,← hside]; rfl
  have hga : ((FamilySelect.evenData a.side).slots a.trace.row.b a.trace.row.bp)[a.slot.val]? =
      some a.station.sourceSlot := by
    have h : ((R5StarOutgoingSource.cbpData a.side a.odd).slots
        a.trace.row.b a.trace.row.bp)[a.slot.val]? = some a.station.sourceSlot :=
      List.getElem?_eq_getElem a.slot.isLt
    simpa only [hDa] using h
  have hgb : ((FamilySelect.evenData a.side).slots a.trace.row.b a.trace.row.bp)[b.slot.val]? =
      some b.station.sourceSlot := by
    have h : ((R5StarOutgoingSource.cbpData b.side b.odd).slots
        b.trace.row.b b.trace.row.bp)[b.slot.val]? = some b.station.sourceSlot :=
      List.getElem?_eq_getElem b.slot.isLt
    simpa only [hDb,← hrow] using h
  have hn : (((FamilySelect.evenData a.side).slots a.trace.row.b a.trace.row.bp).map Prod.fst).Nodup :=
    R5SelectBondGraph.shape_pos_nodup a.side a.trace.row.b a.trace.row.bp
  have hi : a.slot.val < (((FamilySelect.evenData a.side).slots
      a.trace.row.b a.trace.row.bp).map Prod.fst).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hga).1
  have hidx : a.slot.val = b.slot.val := by
    apply (List.getElem?_inj hi hn).mp
    rw [List.getElem?_map,hga,List.getElem?_map,hgb]
    exact congrArg some hloc
  have hslot : a.station.sourceSlot = b.station.sourceSlot := by
    apply Option.some.inj
    exact hga.symm.trans (by rw [hidx]; exact hgb)
  have hraw : a.station.rawTile = b.station.rawTile := by
    unfold R5StarOutgoingSource.CbpStationRole.rawTile
    change (R5StarOutgoingSource.cbpData a.side a.odd).tile a.station.sourceSlot.2.1 a.trace.row =
      (R5StarOutgoingSource.cbpData b.side b.odd).tile b.station.sourceSlot.2.1 b.trace.row
    rw [hDa,hDb,hrow,hslot]
  unfold SelectStationRole.tile R5StarOutgoingSource.CbpStationRole.fullTile
    R5StarOutgoingSource.CbpStationRole.sourceTile
  change FrozenFrames.tile (CBPElbow.cbpFrameIndex a.side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell a.side (a.odd,l)) a.station.rawTile) =
    FrozenFrames.tile (CBPElbow.cbpFrameIndex b.side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell b.side (b.odd,l)) b.station.rawTile)
  rw [ha.2.2.1,hb.2.2.1,hside,hraw]

end
end Tile.Section4.Round3.R5StarSelectPrefixGeometry

#print axioms Tile.Section4.Round3.R5StarSelectPrefixGeometry.anchored_position_eq
#print axioms Tile.Section4.Round3.R5StarSelectPrefixGeometry.preSA_symbolic
#print axioms Tile.Section4.Round3.R5StarSelectPrefixGeometry.preSA_tile_eq
#print axioms Tile.Section4.Round3.R5StarSelectPrefixGeometry.sameRow_tile_eq
