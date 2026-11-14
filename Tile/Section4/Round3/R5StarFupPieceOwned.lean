/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.MigratedCore
import Tile.Section4.Round3.R5StarFupLinks

/-! # Ownership of the four emitted FUP tables

Each checked table is extended by its genuine successor. Internal entries
have two distinct receiver directions, which excludes either bonus row.
Only the two relevant port buckets and the first-row selectors are reduced.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFupPieceOwned
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverFUPPieceGenerated
open MigratedCore
open R5FupFanJForm (refFup refFup_glue fupIndex_checkRef)
noncomputable section

private theorem bonus_xm_4537 : (portXmRows[4537]?).getD #[] = #[] := by decide +kernel
private theorem bonus_xm_4556 : (portXmRows[4556]?).getD #[] = #[] := by decide +kernel

private theorem launch_indices_empty (p : Bool) (d : Direction 3) (hd : d ≠ zm) :
    receiverIndices (fupLaunchTile p) d = #[] := by
  rcases d with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;> cases p <;>
    simp [receiverIndices, fupLaunchTile_row, TileRow.toPhysical,
      PassDriverFUPPieceGenerated.mk, decodePort, faceCode, directionRows,
      indexBucket, xm, xp, ym, yp, zm, zp, Direction.opposite, AxisSign.opposite,
      bonus_xm_4537, bonus_xm_4556] at hd ⊢

private theorem launch_incoming_only_zm (p : Bool) (d : Direction 3)
    (h : (incomingTiles refFup (fupLaunchTile p) d).Nonempty) : d = zm := by
  by_contra hd
  rw [← indexedIncoming_eq_incomingTiles refFup portIndex fupIndex_checkRef,
    ← receivers_eq refFup refFup_glue, receivers_indices,
    launch_indices_empty p d hd] at h
  simpa using h

private theorem checked_middle_owned (occ : List Cell) (a b c : Entry)
    (rest : List Entry) (ha : inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock)
    (hc : rawRouteCheck occ (a :: b :: c :: rest) = true) :
    inventoryTileAt b.row ∈ FupRestrict.fupFamily.stock := by
  have hr := rawRouteCheck_sound refFup refFup_glue _ _ hc
  change (∃ d, LocalStepOK refFup portIndex (occ.map cellPos).toFinset
      ⟨decodeEntry a,d,decodeEntry b⟩) ∧ _ at hr
  obtain ⟨⟨d,hd⟩,hr⟩ := hr
  obtain ⟨⟨e,he⟩,hr⟩ := hr
  have haRef : inventoryTileAt a.row ∈ refFup.tileSet := by
    rw [FupRestrict.fupFamily_eq,Family.stock_ofFinset] at ha
    exact (Finset.mem_sdiff.mp ha).1
  have htwo := route_middle_two_receiver_directions refFup portIndex fupIndex_checkRef
    (occ.map cellPos).toFinset (decodeEntry a) (decodeEntry b) (decodeEntry c)
    d e haRef hd he
  have hbRef : inventoryTileAt b.row ∈ refFup.tileSet := by
    have hm : (decodeEntry b).2 ∈ incomingTiles refFup (decodeEntry a).2 d := by
      rw [← indexedIncoming_eq_incomingTiles refFup portIndex fupIndex_checkRef,hd.2.2.1]
      exact Finset.mem_singleton_self _
    exact (mem_incomingTiles.mp hm).1
  apply R5NativeDispDataPB.fup_owned_of_ref hbRef
  rw [excludedTiles_eq_launch]
  intro hb
  have hbonus : ∃ p, inventoryTileAt b.row = fupLaunchTile p := by
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact ⟨false,hb⟩
    · exact ⟨true,Finset.mem_singleton.mp hb⟩
  obtain ⟨p,hp⟩ := hbonus
  obtain ⟨d',e',hne,hd',he'⟩ := htwo
  change (incomingTiles refFup (inventoryTileAt b.row) d').Nonempty at hd'
  change (incomingTiles refFup (inventoryTileAt b.row) e').Nonempty at he'
  rw [hp] at hd' he'
  exact hne ((launch_incoming_only_zm p d' hd').trans
    (launch_incoming_only_zm p e' he').symm)

/-- The appended successor supplies the final emitted entry's forward step;
it is not itself required to be owned or emitted. -/
theorem checked_table_owned (occ : List Cell) (tbl : List Entry) (ex : Entry)
    (hc : rawRouteCheck occ (tbl ++ [ex]) = true)
    (hf : ∀ a, tbl.head? = some a → inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock) :
    ∀ a ∈ tbl, inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock := by
  induction tbl generalizing occ with
  | nil => simp
  | cons a rest ih =>
      have ha := hf a rfl
      cases rest with
      | nil => simpa using ha
      | cons b rest =>
          have hb : inventoryTileAt b.row ∈ FupRestrict.fupFamily.stock := by
            cases rest with
            | nil => exact checked_middle_owned occ a b ex [] ha hc
            | cons c rest => exact checked_middle_owned occ a b c (rest ++ [ex]) ha hc
          have ht := R5StarFupLinks.check_tail hc
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ha
          · exact ih (a.cell :: occ) ht (by intro v hv; cases hv; exact hb) m hm


private theorem resetRow_lt (j : Fin 9) (p : Bool) :
    PassDriverFupTables.resetRow j p < 7884 := by
  fin_cases j <;> cases p <;> decide

private theorem segRow_lt (j : Fin 9) (p east : Bool) :
    PassDriverFupRouteTables.segRow j p east < 7884 := by
  fin_cases j <;> cases p <;> cases east <;> decide

private theorem headRow_lt (j : Fin 9) (p : Bool) :
    PassDriverFupRouteTables.headRow j p < 7884 := by
  fin_cases j <;> cases p <;> decide

theorem station_owned (j : Fin 9) (p b : Bool) :
    ∀ a ∈ PassDriverFupTables.stationTable j p b,
      inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock := by
  apply checked_table_owned _ _ _ (PassDriverFupAll.stationTable_route j p b true)
  intro a ha
  have he := Option.some.inj ((PassDriverFupTables.stationTable_head j p b).symm.trans ha)
  cases he
  exact fupFirst_owned p j b

theorem prefix_owned (j : Fin 9) (p : Bool) :
    ∀ a ∈ PassDriverFupRouteTables.prefixTable j p,
      inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock := by
  apply checked_table_owned _ _ _ (PassDriverFupRoute.prefix_check j p)
  intro a ha
  have he := Option.some.inj ((PassDriverFupRouteTables.prefixTable_head j p).symm.trans ha)
  cases he
  exact inventoryTileAt_owned _ (resetRow_lt j p)

theorem segment_owned (j : Fin 9) (p east : Bool) :
    ∀ a ∈ PassDriverFupRouteTables.segTable j p east,
      inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock := by
  apply checked_table_owned _ _ _ (PassDriverFupRoute.seg_check j p east false)
  intro a ha
  have he := Option.some.inj ((PassDriverFupRouteTables.segTable_head j p east).symm.trans ha)
  cases he
  exact inventoryTileAt_owned _ (segRow_lt j p east)

private theorem head_first_owned (j : Fin 9) (p : Bool) (a : Entry)
    (ha : (PassDriverFupRouteTables.headTable j p).head? = some a) :
    inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock := by
  have he := Option.some.inj ((PassDriverFupRouteTables.headTable_head j p).symm.trans ha)
  cases he
  exact inventoryTileAt_owned _ (headRow_lt j p)

/-- The last emitted head tile is internal to the checked handoff; its
proof-only successor may be the excluded FAN launch bonus. -/
theorem head_owned (j : Fin 9) (p : Bool) :
    ∀ a ∈ PassDriverFupRouteTables.headTable j p,
      inventoryTileAt a.row ∈ FupRestrict.fupFamily.stock := by
  by_cases hj : j.val < 8
  · exact checked_table_owned _ _ _
      (PassDriverFupHandoffCheck.handoff_check j p hj) (head_first_owned j p)
  · have he : j = (8 : Fin 9) := Fin.ext (by have := j.isLt; omega)
    subst j
    exact checked_table_owned _ _ _
      (PassDriverFupFanTables.fan_handoff_check p) (head_first_owned 8 p)

#print axioms checked_table_owned
#print axioms station_owned
#print axioms prefix_owned
#print axioms segment_owned
#print axioms head_owned
end
end Tile.Section4.Round3.R5StarFupPieceOwned
