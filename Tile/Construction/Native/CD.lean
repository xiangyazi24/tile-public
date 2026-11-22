/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.BoardS
public import Tile.Construction.Return.CdInstalledRepair
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import Tile.Construction.Return.RetRows
import Tile.Construction.Race.Race55SourcePorts
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Native.CD

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.CDprime (xm sourceFaces)
open Tile.Construction.Return.Generated
  (inventoryTileAt startT)
open Tile.Construction.Return.CdNativeJ (konnTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The RACE55 `start k` tile is a serial tile entering at `sIn k` and leaving at `sOut k`: for
`k < 42` neither port is `+x`, and for `k ≥ 42` the exit port is `-x`. -/
private theorem start_tile_shape (k : Fin 92) :
    Tile.Construction.Race.Race55Source.nativeTile (.start k)
        Tile.Construction.Race.Race55Source.xp = none ∨
      (Tile.Construction.Race.Race55Source.nativeTile (.start k)
          Tile.Construction.Race.Race55Source.xm).isSome = true := by
  by_cases hk : k.val < 42
  · left
    have hi : Tile.Construction.Race.Race55Source.sIn k ≠
        Tile.Construction.Race.Race55Source.xp := by
      unfold Tile.Construction.Race.Race55Source.sIn
      split_ifs with h1 h2
      · decide
      · decide
      · exfalso
        omega
    have ho : Tile.Construction.Race.Race55Source.sOut k ≠
        Tile.Construction.Race.Race55Source.xp := by
      unfold Tile.Construction.Race.Race55Source.sOut
      rw [if_pos hk]
      split_ifs with h1
      · decide
      · decide
    change Tile.Construction.Race.Race55Source.serial (Tile.Construction.Race.Race55Source.sIn k)
        (Tile.Construction.Race.Race55Source.sOut k)
      (Tile.Construction.Race.Race55Source.sInLabel k)
          (Tile.Construction.Race.Race55Source.sOutLabel k) Tile.Construction.Race.Race55Source.xp =
          none
    simp only [Tile.Construction.Race.Race55Source.serial]
    rw [if_neg (Ne.symm hi), if_neg (Ne.symm ho)]
  · right
    have ho : Tile.Construction.Race.Race55Source.sOut k =
        Tile.Construction.Race.Race55Source.xm := by
      unfold Tile.Construction.Race.Race55Source.sOut
      rw [if_neg (show ¬ k.val < 11 by omega), if_neg hk]
    change (Tile.Construction.Race.Race55Source.serial (Tile.Construction.Race.Race55Source.sIn k)
        (Tile.Construction.Race.Race55Source.sOut k)
      (Tile.Construction.Race.Race55Source.sInLabel k)
          (Tile.Construction.Race.Race55Source.sOutLabel k)
          Tile.Construction.Race.Race55Source.xm).isSome = true
    simp only [Tile.Construction.Race.Race55Source.serial]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd ho.symm h2

/-- Every RET_START row has a blank `+x` face or a nonblank `-x` face: the rows are the coded
RACE55 `start k` tiles (`Tile.Construction.Return.RetRows.start_faces`), whose shape is
`start_tile_shape`. -/
theorem start_shape92 : Tile.Construction.Return.CdInstalledRepair.StartShape := by
  unfold Tile.Construction.Return.CdInstalledRepair.StartShape
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hi' : i < 92 := by
    rw [Tile.Construction.Return.RetRows.startT_length] at hi
    exact hi
  have hrow : (startT[i]'hi).row = Tile.Construction.Return.RetRows.startRow ⟨i, hi'⟩ := by
    rw [Tile.Construction.Return.RetRows.startRow_eq]
  rw [hrow, Tile.Construction.Return.RetRows.start_faces,
      Tile.Construction.Return.RetRows.start_faces, Option.isSome_map]
  rcases start_tile_shape ⟨i, hi'⟩ with h | h
  · exact Or.inl ((congrArg (Option.map Tile.Construction.Return.RetRows.code) h).trans rfl)
  · exact Or.inr h

/-- The KONN row `299` is a repaired walk row, hence not a RET_START row. -/
private theorem row299_not_start_row :
    Tile.Construction.Return.CdInstalledRepair.row299.val ∉
        startT.map Tile.Construction.Return.Generated.Entry.row := by
  apply Tile.Construction.Return.RetRows.repair_not_start
  have hr : Tile.Construction.Return.CdInstalledRepair.row299 ∈
      Tile.Construction.Return.RoleData.walk11Continuation := by
    simp [Tile.Construction.Return.CdInstalledRepair.row299,
        Tile.Construction.Return.RoleData.walk11Continuation,
      Tile.Construction.Return.RoleData.emitRepair, Tile.Construction.Return.RoleData.walkSpans,
          Tile.Construction.Return.RoleData.RepairSpan.rows]
  exact List.mem_append_left _ (List.mem_append_left _ hr)

/-- No RET_START row is the KONN tile: the stock rows are distinct tiles
(`Tile.Construction.Return.RetRows.inventoryTileAt_inj`) and `299` is not a start row. -/
private theorem start_ne_299
    (e : Tile.Construction.Return.Generated.Entry) (he : e ∈ startT) :
    inventoryTileAt e.row ≠
      inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val := by
  intro h
  have hrow : e.row = Tile.Construction.Return.CdInstalledRepair.row299.val :=
    Tile.Construction.Return.RetRows.inventoryTileAt_inj
        (Tile.Construction.Return.RetRows.start_row_lt e he)
        Tile.Construction.Return.CdInstalledRepair.row299.isLt h
  have hm : e.row ∈ startT.map Tile.Construction.Return.Generated.Entry.row :=
      List.mem_map_of_mem he
  rw [hrow] at hm
  exact row299_not_start_row hm

/-- Source-map equality does not require enumerating 305 tile functions. -/
private theorem findIdx_none_of_false {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) →
      xs.findIdx? p = none
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = false := h x List.mem_cons_self
      have ht : xs.findIdx? p = none :=
        findIdx_none_of_false p xs
          (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.findIdx?_cons, hx, ht, Bool.false_eq_true,
        if_false, Option.map_none]

private theorem row299_not_start :
    startT.findIdx?
      (fun e => decide (inventoryTileAt e.row =
        inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val)) = none := by
  apply findIdx_none_of_false
  intro e he
  simp only [start_ne_299 e he, decide_false]

private theorem row299_ne_ain0 :
    inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val ≠
      inventoryTileAt Tile.Construction.Return.RoleData.ain0.val := by
  intro h
  have he := congrArg
    (fun t : Tile.Construction.Return.CdInstalledRepair.RawTile => t xm) h
  have hleft : inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val xm =
      some (288 : Fin 290) := by decide +kernel
  have hright : inventoryTileAt Tile.Construction.Return.RoleData.ain0.val xm =
      some (41 : Fin 290) := by decide +kernel
  rw [hleft, hright] at he
  cases he

theorem fS299_eq_fN (s : Fin 4) :
    Tile.Construction.Return.RetResidue.fS 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val) =
    Tile.Construction.Return.RetNativeJ.fN 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val) := by
  unfold Tile.Construction.Return.RetResidue.fS
  rw [row299_not_start]
  exact if_neg row299_ne_ain0

theorem nativeKonn_eq_carrier (s : Fin 4) :
    Tile.Construction.Native.BoardS.nativeKonn s =
      Tile.Construction.Return.CdInstalledRepair.konnCarrier s := by
  change Tile.Construction.Return.RetResidue.fS 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val) =
    Tile.Construction.Return.RetNativeJ.fN 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val)
  exact fS299_eq_fN s

theorem nativeCd_eq_repaired (s : Fin 4) :
    Tile.Construction.Native.BoardS.nativeCd s =
      Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s) := by
  funext t
  change Tile.Construction.Native.BoardS.fCS' s (Tile.Construction.Return.CdCoherence.spellCD 2 s)
      t =
    Tile.Construction.Return.CdInstalledRepair.fCS' s (Tile.Construction.Return.CdCoherence.spellCD
        2 s) t
  by_cases hk : t = konnTile
  · subst t
    rw [Tile.Construction.Native.BoardS.fCS'_konn,
      Tile.Construction.Return.CdInstalledRepair.fCS'_konn]
    exact nativeKonn_eq_carrier s
  · rw [Tile.Construction.Return.CdInstalledRepair.fCS'_off s _ t hk]
    unfold Tile.Construction.Native.BoardS.fCS' Tile.Construction.Family.GateFibre3.fCS
    split_ifs <;> simp [Tile.Construction.Native.BoardS.konnPatch, hk]

/-- The reference-RT / typed-port half of C21, now for the actual
    BOARD map rather than an unconnected replacement spelling. -/
theorem native_hit_board (s : Fin 4) (a : Tile.Construction.Return.CdNativeJ.RT)
    (e : Direction 3) (p : Tile.Construction.Labels.CDprime.Port) :
    Tile.Construction.Native.BoardS.nativeCd s (Tile.Construction.Return.CdNativeJ.tileOf a)
      (Tile.Construction.Return.RetNativeJ.rotD 2 s e) =
        some (Tile.Construction.Return.CdInstalledRepair.cdLabel s p) ↔
    Tile.Construction.Return.CdNativeJ.tileOf a e = some p := by
  rw [nativeCd_eq_repaired s]
  exact Tile.Construction.Return.CdInstalledRepair.native_hit start_shape92 s a e p

end
end Tile.Construction.Native.CD

#print axioms Tile.Construction.Native.CD.start_shape92
#print axioms Tile.Construction.Native.CD.fS299_eq_fN
#print axioms Tile.Construction.Native.CD.nativeCd_eq_repaired
#print axioms Tile.Construction.Native.CD.native_hit_board
