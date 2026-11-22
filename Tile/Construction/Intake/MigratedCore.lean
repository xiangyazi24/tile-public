/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DispEnvTail
import Tile.Construction.Labels.StringReplaceCertificate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.TraceProved

set_option autoImplicit false

namespace Tile.Construction.Intake.MigratedCore

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Family)
open Tile.Construction.Native.DispDataPB (CbpSourceTileS)
open Tile.Construction.Dispatch.PresenterChainA
  (fupRender fupRender_mem)
open Tile.Construction.Passes.Fup.FanJForm (refFup)
open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Platform.TileNumbering.platform Tile.Construction.Passes.Fup.FanJForm.refFup
      Tile.Construction.Passes.Fup.PieceGenerated.tileSet

/-- The bonus receiver row used only at the FUP-to-FAN boundary. The
argument is the outgoing FUP parity; FAN starts at its negation. -/
def fupLaunchTile (p : Bool) :=
  (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry
      (Tile.Construction.Passes.Fup.FanTables.fanLU p)).2

private theorem inventoryTileAt_of_lookup (i : Nat)
    (r : Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
    (h : Tile.Construction.Passes.Fup.PieceGenerated.tileRows[i]? = some r) :
    Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i = r.toPhysical := by
  unfold Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
      Tile.Construction.Passes.Fup.PieceGenerated.tileRowArray
  rw [List.getElem?_toArray, h]
  rfl

/-- FAN's two launch rows `7884 + k` of the encoded stock (no other row is read). -/
private theorem tileRows_fan (k : Nat) (hk : k < 2) :
    Tile.Construction.Passes.Fup.PieceGenerated.tileRows[7884 + k]? =
      some (Tile.Construction.Passes.Fup.G4Rows.encodeRow
        ([Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even,
            Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd].getD k [])) := by
  have hlt : 7884 + k < Tile.Construction.Passes.Fup.G4Rows.stockRowsT.length := by
    rw [Tile.Construction.Passes.Fup.G4Rows.stockRowsT_length]
    omega
  change Tile.Construction.Passes.Fup.G4Rows.tileRowsG[7884 + k]? = _
  unfold Tile.Construction.Passes.Fup.G4Rows.tileRowsG
  rw [List.getElem?_map,
      List.getElem?_eq_getElem hlt, ← Tile.Construction.Passes.Fup.G4Rows.getD_of_lt _ [] _ hlt,
    Tile.Construction.Passes.Fup.G4Rows.stockRowsT_fan k] <;> rfl

/-- Only the two boundary rows are read, through FAN's typed launch rows. -/
theorem fupLaunchTile_row (p : Bool) :
    fupLaunchTile p =
      (if p then (⟨0, 7887, 0, 0, 7885, 0⟩ : Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
        else ⟨0, 7888, 0, 0, 7886, 0⟩).toPhysical := by
  cases p
  · change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7885 = _
    apply inventoryTileAt_of_lookup
    exact (tileRows_fan 1 (by decide)).trans (by decide)
  · change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7884 = _
    apply inventoryTileAt_of_lookup
    exact (tileRows_fan 0 (by decide)).trans (by decide)

/-- Both boundary placeholders are exactly the removed reference rows. -/
theorem fupLaunchTile_excluded (p : Bool) :
    fupLaunchTile p ∈ Tile.Construction.Passes.Fup.Restrict.excludedTiles := by
  unfold Tile.Construction.Passes.Fup.Restrict.excludedTiles
  rw [Tile.Construction.Passes.Fup.Restrict.excludedRows_eq, List.mem_toFinset]
  cases p
  · have h : fupLaunchTile false =
        (Tile.Construction.Passes.Fup.G4Rows.encodeRow
            (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd)).toPhysical := by
      change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7885 = _
      exact inventoryTileAt_of_lookup _ _ (tileRows_fan 1 (by omega))
    rw [h]
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  · have h : fupLaunchTile true =
        (Tile.Construction.Passes.Fup.G4Rows.encodeRow
            (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even)).toPhysical := by
      change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7884 = _
      exact inventoryTileAt_of_lookup _ _ (tileRows_fan 0 (by omega))
    rw [h]
    exact List.mem_map_of_mem List.mem_cons_self

private theorem fupLaunchTile_ne : fupLaunchTile false ≠ fupLaunchTile true := by
  rw [fupLaunchTile_row, fupLaunchTile_row]
  intro h
  have hx := congrFun h Tile.Checker.TreeStock.xp
  revert hx
  decide +kernel

/-- The existing cardinality theorem and the two literal memberships identify
all excluded receivers without scanning the inventory. -/
theorem excludedTiles_eq_launch : Tile.Construction.Passes.Fup.Restrict.excludedTiles =
    {fupLaunchTile false, fupLaunchTile true} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact fupLaunchTile_excluded false
    · have he := Finset.mem_singleton.mp ht
      subst t
      exact fupLaunchTile_excluded true
  · rw [Tile.Construction.Passes.Fup.Restrict.excludedTiles_card, Finset.card_pair fupLaunchTile_ne]

private theorem take_not_mem_drop {α : Type} {x : α}
    (xs : List α) (k : Nat) (hn : xs.Nodup) (hx : x ∈ xs.take k) :
    x ∉ xs.drop k := by
  induction k generalizing xs with
  | zero => simp at hx
  | succ k ih =>
      cases xs with
      | nil => simp at hx
      | cons y ys =>
          have hnd := List.nodup_cons.mp hn
          simp only [List.take_succ_cons, List.mem_cons] at hx
          simp only [List.drop_succ_cons]
          rcases hx with rfl | hx
          · intro hd
            exact hnd.1 (List.Sublist.mem hd (List.drop_sublist k ys))
          · exact ih ys hnd.2 hx

/-- A numeric row in the genuine source prefix is owned. The proof uses the
already checked physical-row nodup theorem, not a new stock comparison. -/
theorem inventoryTileAt_owned (i : Nat) (hi : i < 7884) :
    Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  have hil : i < Tile.Construction.Passes.Fup.PieceGenerated.tileRows.length := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length]
    change i < 7886
    omega
  have htake : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i ∈
      (Tile.Construction.Passes.Fup.PieceGenerated.tileRows.take 7884).map
        Tile.Construction.Passes.Fup.PieceGenerated.TileRow.toPhysical := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_eq_get i hil]
    apply List.mem_map.mpr
    refine ⟨Tile.Construction.Passes.Fup.PieceGenerated.tileRows[i], ?_, rfl⟩
    have hk : i < (Tile.Construction.Passes.Fup.PieceGenerated.tileRows.take 7884).length := by
      simp only [List.length_take]
      omega
    have hm := List.getElem_mem hk
    simpa only [List.getElem_take] using hm
  rw [List.map_take] at htake
  have hn := Tile.Construction.Passes.Fup.RestrictPhysicalCore.physicalRows_nodup
    Tile.Construction.Passes.Fup.RestrictAnchorCert.generated_anchor_nodup
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset]
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_mem i (by
      change i < 7886
      omega)
  · intro he
    change _ ∈ ((Tile.Construction.Passes.Fup.PieceGenerated.tileRows.drop 7884).map
      Tile.Construction.Passes.Fup.PieceGenerated.TileRow.toPhysical).toFinset at he
    have hd := List.mem_toFinset.mp he
    rw [List.map_drop] at hd
    exact take_not_mem_drop _ 7884 hn htake hd

#print axioms inventoryTileAt_owned

/-- Every station starts in the genuine FUP prefix, independently of its
bit. This supplies the initial membership needed by the route induction. -/
theorem fupFirst_owned (p : Bool) (j : Fin 9) (b : Bool) :
    ((Tile.Construction.Passes.Fup.All.fupDriver p).first j b).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
    (Tile.Construction.Passes.Fup.Tables.launchRow j p) ∈ _
  apply inventoryTileAt_owned
  fin_cases j <;> cases p <;> decide

#print axioms fupFirst_owned

/-- An internal tile of a checked route has two distinct receiver directions.
The backward receiver is the already placed predecessor, so the forward
singleton cannot point back into that occupied cell. -/
theorem route_middle_two_receiver_directions
    {L : Type} [DecidableEq L] (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position 3))
    (first middle last : Position 3 × PhysicalTile 3 L)
    (d e : Direction 3) (hfirst : first.2 ∈ S.tileSet)
    (hleft : LocalStepOK S index occupied ⟨first, d, middle⟩)
    (hright : LocalStepOK S index (insert first.1 occupied) ⟨middle, e, last⟩) :
    ∃ d' e', d' ≠ e' ∧ (incomingTiles S middle.2 d').Nonempty ∧
      (incomingTiles S middle.2 e').Nonempty := by
  have hmiddle : middle.2 ∈ incomingTiles S first.2 d := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hleft.2.2.1]
    exact Finset.mem_singleton_self _
  have hback : first.2 ∈ incomingTiles S middle.2 d.opposite := by
    apply mem_incomingTiles.mpr
    refine ⟨hfirst, ?_⟩
    rw [Direction.opposite_opposite, S.glue.interactionLaw.symmetric]
    exact (mem_incomingTiles.mp hmiddle).2
  have hforward : last.2 ∈ incomingTiles S middle.2 e := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hright.2.2.1]
    exact Finset.mem_singleton_self _
  refine ⟨d.opposite, e, ?_, ⟨first.2, hback⟩, ⟨last.2, hforward⟩⟩
  intro he
  have hpos : last.1 = first.1 := by
    rw [← hright.1, ← he, ← hleft.1, nbr_nbr_opposite]
  apply hright.2.1
  rw [hpos]
  exact Finset.mem_insert_self first.1 occupied

#print axioms route_middle_two_receiver_directions

end
end Tile.Construction.Intake.MigratedCore
