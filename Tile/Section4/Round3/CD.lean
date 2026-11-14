/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeBoardS
public import Tile.Section4.Round3.R5CdInstalledRepair
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.CD

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.CDprimeStructural (xm sourceFaces)
open Tile.Section4.Round3.PassDriverReturnGenerated
  (inventoryTileAt startT)
open Tile.Section4.Round3.R5CdNativeJ (konnTile)

noncomputable section

attribute [local irreducible] Inventory.stock

theorem start_shape92 : R5CdInstalledRepair.StartShape := by
  unfold R5CdInstalledRepair.StartShape
  decide +kernel

private theorem start_xm_ne_299 :
    ∀ e ∈ startT,
      inventoryTileAt e.row xm ≠
        inventoryTileAt R5CdInstalledRepair.row299.val xm := by
  decide +kernel

private theorem start_ne_299
    (e : PassDriverReturnGenerated.Entry) (he : e ∈ startT) :
    inventoryTileAt e.row ≠
      inventoryTileAt R5CdInstalledRepair.row299.val := by
  intro h
  exact start_xm_ne_299 e he
    (congrArg (fun t : R5CdInstalledRepair.RawTile => t xm) h)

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
        inventoryTileAt R5CdInstalledRepair.row299.val)) = none := by
  apply findIdx_none_of_false
  intro e he
  simp only [start_ne_299 e he, decide_false]

private theorem row299_ne_ain0 :
    inventoryTileAt R5CdInstalledRepair.row299.val ≠
      inventoryTileAt ReturnRoleData.ain0.val := by
  intro h
  have he := congrArg
    (fun t : R5CdInstalledRepair.RawTile => t xm) h
  have hleft : inventoryTileAt R5CdInstalledRepair.row299.val xm =
      some (288 : Fin 290) := by decide +kernel
  have hright : inventoryTileAt ReturnRoleData.ain0.val xm =
      some (41 : Fin 290) := by decide +kernel
  rw [hleft, hright] at he
  cases he

theorem fS299_eq_fN (s : Fin 4) :
    R5RetResidue.fS 2 s
      (inventoryTileAt R5CdInstalledRepair.row299.val) =
    R5RetNativeJ.fN 2 s
      (inventoryTileAt R5CdInstalledRepair.row299.val) := by
  unfold R5RetResidue.fS
  rw [row299_not_start]
  exact if_neg row299_ne_ain0

theorem nativeKonn_eq_carrier (s : Fin 4) :
    R5NativeBoardS.nativeKonn s =
      R5CdInstalledRepair.konnCarrier s := by
  change R5RetResidue.fS 2 s
      (inventoryTileAt R5CdInstalledRepair.row299.val) =
    R5RetNativeJ.fN 2 s
      (inventoryTileAt R5CdInstalledRepair.row299.val)
  exact fS299_eq_fN s

theorem nativeCd_eq_repaired (s : Fin 4) :
    R5NativeBoardS.nativeCd s =
      R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s) := by
  funext t
  change R5NativeBoardS.fCS' s (R5CdCoherence.spellCD 2 s) t =
    R5CdInstalledRepair.fCS' s (R5CdCoherence.spellCD 2 s) t
  by_cases hk : t = konnTile
  · subst t
    rw [R5NativeBoardS.fCS'_konn,
      R5CdInstalledRepair.fCS'_konn]
    exact nativeKonn_eq_carrier s
  · rw [R5CdInstalledRepair.fCS'_off s _ t hk]
    unfold R5NativeBoardS.fCS' R5GateFibre3.fCS
    split_ifs <;> simp [R5NativeBoardS.konnPatch, hk]

theorem cdRel_native :
    ∀ s, R5GateFibre4.CdSpellRel s
      (R5NativeBoardS.nativeCd s) := by
  intro s
  rw [nativeCd_eq_repaired s]
  exact R5CdInstalledRepair.cdSpellRel_native start_shape92 s

/-- The reference-RT / typed-port half of C21, now for the actual
    BOARD map rather than an unconnected replacement spelling. -/
theorem native_hit_board (s : Fin 4) (a : R5CdNativeJ.RT)
    (e : Direction 3) (p : CDprimeStructural.Port) :
    R5NativeBoardS.nativeCd s (R5CdNativeJ.tileOf a)
      (R5RetNativeJ.rotD 2 s e) =
        some (R5CdInstalledRepair.cdLabel s p) ↔
    R5CdNativeJ.tileOf a e = some p := by
  rw [nativeCd_eq_repaired s]
  exact R5CdInstalledRepair.native_hit start_shape92 s a e p

end
end Tile.Section4.Round3.CD

#print axioms Tile.Section4.Round3.CD.start_shape92
#print axioms Tile.Section4.Round3.CD.fS299_eq_fN
#print axioms Tile.Section4.Round3.CD.nativeCd_eq_repaired
#print axioms Tile.Section4.Round3.CD.cdRel_native
#print axioms Tile.Section4.Round3.CD.native_hit_board
