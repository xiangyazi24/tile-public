/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.OwnIntakeRet
import Tile.Construction.Native.GateFibre4

/-! # M4 §2.3: the RET and CD lists are position-injective and miss LU

`docs/r5-m4-proof.md` §2.3 lines 131–133, `M4-CLAIMED-PREENTRY.md` §1 ("Source
route self-separation (`Tile.Construction.Return.WinnerReturnForced.nodup_all`,
`Tile.Construction.Return.CdNativeJ.cellsK_nodup`) and RET–CD separation make Π
position-injective").

* `ret_pos_nodup`: RET sites are pairwise distinct (`nodup_all`, injective frame);
* `cd_pos_nodup`: CD sites are pairwise distinct (`routeJ_cells`, `cellsK_nodup`);
* `ret_ne_cd`: a RET lane cell has `z = -14 + c.z ≤ -2` and `x ≥ 32(C-M)-2`; a CD cell
  at `z ≤ -2` is the low head cell at `x = 32K-3` (`Tile.Construction.Native.GateFibre4.cellsK_low`,
  `Tile.Construction.Native.GateFibre4.walk_bounds`);
* RET (`z ≤ -2`) and CD (`z ≤ 0`) miss LU `(-1,18,1)`.

Hence `retCdFunctional : RetCdFunctional`. -/
set_option autoImplicit false
namespace Tile.Construction.Return.RetCdFunctional
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.OwnIntakeRet
open Tile.Construction.Chain.RetentionHome (Lz hz)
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

section Ret
open Tile.Construction.Return.RetNativeJ
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced

theorem cellPos_injective : Function.Injective Tile.Construction.Return.Generated.cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [cellPos_zero, cellPos_zero] at h0
  rw [cellPos_one, cellPos_one] at h1
  rw [cellPos_two, cellPos_two] at h2
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only at h0 h1 h2
  rw [h0, h1, h2]

/-- RET sites are pairwise distinct. -/
theorem ret_pos_nodup (context : ReceiverContext code) :
    ((context.retMoves hcode hseed).map Prod.fst).Nodup := by
  unfold ReceiverContext.retMoves
  simp only [schedR, mv, List.map_map]
  have hall := nodup_all (context.retWidth) (context.height)
  rw [List.nodup_append] at hall
  have hw : ((walk context.retWidth context.height).map Entry.cell).Nodup := by
    have h := hall.2.1
    rw [List.map_append] at h
    exact (List.nodup_append.mp h).1
  have hinj : Function.Injective fun c : Tile.Construction.Return.Generated.Cell =>
      (context.retFrame hcode hseed).ρ (cellPos c) :=
    (context.retFrame hcode hseed).inj.comp cellPos_injective
  have heq : (walk context.retWidth context.height).map
      (Prod.fst ∘ Tile.Construction.Passes.Choice.mapMoveR (context.retFrame hcode hseed).ρ
        (Tile.Construction.Return.RetResidue.fS 2 context.side) ∘ decodeEntry) =
      ((walk context.retWidth context.height).map Entry.cell).map
        (fun c => (context.retFrame hcode hseed).ρ (cellPos c)) := by
    simp only [List.map_map]
    rfl
  rw [heq]
  exact hw.map hinj

/-- A RET site is no CD site. -/
theorem ret_ne_cd (context : ReceiverContext code)
    (i : Fin (context.retMoves hcode hseed).length) (j : Fin (context.cdMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret i)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd j)).1 := by
  obtain ⟨en, hen, he⟩ := ret_site context i
  obtain ⟨c, hc, hc'⟩ := cd_site context j
  rw [he, hc']
  intro h
  obtain ⟨h0, -, h2⟩ := place_coords context h
  have hw := Tile.Construction.Native.GateFibre4.walk_bounds hen
  have hlow := Tile.Construction.Native.GateFibre4.cellsK_low _ c hc
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P,
    Tile.Checker.TreeStock.pos, c0, c2] at h0 h2 hlow
  omega

/-- A RET site is not the LU site. -/
theorem ret_ne_lu (context : ReceiverContext code) (lu : SelectStationRole)
    (hlu : IsEntryRole hcode hseed context lu) (i : Fin (context.retMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret i)).1 ≠
      lu.position := by
  obtain ⟨en, hen, he⟩ := ret_site context i
  rw [he, lu_lane context lu hlu]
  intro h
  obtain ⟨-, -, h2⟩ := place_coords context h
  have hw := Tile.Construction.Native.GateFibre4.walk_bounds hen
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c2] at h2
  omega

end Ret

section Cd
open Tile.Construction.Return.CdNativeJ

theorem cdPlace_injective (context : ReceiverContext code) :
    Function.Injective (context.cdPlace hcode hseed) := by
  intro a b h
  unfold ReceiverContext.cdPlace at h
  have := (context.retFrame hcode hseed).inj h
  simpa [Position.translate] using this

/-- CD sites are pairwise distinct. -/
theorem cd_pos_nodup (context : ReceiverContext code) :
    ((context.cdMoves hcode hseed).map Prod.fst).Nodup := by
  unfold ReceiverContext.cdMoves
  have h1 : (cdFullJ (Tile.Construction.Native.BoardS.nativeCd context.side)
      (context.cdPlace hcode hseed)
      context.cdWidth).map Prod.fst =
      routeJ (Tile.Construction.Native.BoardS.nativeCd context.side) (context.cdPlace hcode hseed)
          context.cdWidth ++
        [gateJ (Tile.Construction.Native.BoardS.nativeCd context.side)
            (context.cdPlace hcode hseed)] := by
    simp [cdFullJ, cdSchedJ, List.map_map, Function.comp_def]
  rw [h1, routeJ_cells]
  exact (cellsK_nodup _).map ((cdPlace_injective context).comp
      Tile.Construction.Passes.Out.BtermLiftJ.P_injective)

/-- A CD site is not the LU site. -/
theorem cd_ne_lu (context : ReceiverContext code) (lu : SelectStationRole)
    (hlu : IsEntryRole hcode hseed context lu) (j : Fin (context.cdMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd j)).1 ≠
      lu.position := by
  obtain ⟨c, hc, hc'⟩ := cd_site context j
  rw [hc', lu_lane context lu hlu]
  intro h
  obtain ⟨-, -, h2⟩ := place_coords context h
  have hz := cellsK_z _ c hc
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, cdOff, Tile.Construction.Passes.Out.BtermLiftJ.P,
    Tile.Checker.TreeStock.pos] at h2 hz
  omega

end Cd

/-- **`RetCdFunctional`**: RET/CD sites carry one tile each, and none is the LU site. -/
theorem retCdFunctional : RetCdFunctional code hcode hseed := by
  intro st placements run raw ancestry _ child c _ _ _
  refine ⟨fun r r' hr hr' heq => ?_, fun lu hlu r hr => ?_⟩
  · cases r with
    | ret i =>
      cases r' with
      | ret j =>
        exact congrArg Prod.snd (List.inj_on_of_nodup_map (ret_pos_nodup c)
          (List.get_mem _ i) (List.get_mem _ j) heq)
      | cd j => exact absurd heq (ret_ne_cd c i j)
      | _ => exact hr'.elim
    | cd i =>
      cases r' with
      | ret j => exact absurd heq.symm (ret_ne_cd c j i)
      | cd j =>
        exact congrArg Prod.snd (List.inj_on_of_nodup_map (cd_pos_nodup c)
          (List.get_mem _ i) (List.get_mem _ j) heq)
      | _ => exact hr'.elim
    | _ => exact hr.elim
  · cases r with
    | ret i => exact ret_ne_lu c lu hlu i
    | cd j => exact cd_ne_lu c lu hlu j
    | _ => exact hr.elim

end
end Tile.Construction.Return.RetCdFunctional

#print axioms Tile.Construction.Return.RetCdFunctional.ret_pos_nodup
#print axioms Tile.Construction.Return.RetCdFunctional.cd_pos_nodup
#print axioms Tile.Construction.Return.RetCdFunctional.ret_ne_cd
#print axioms Tile.Construction.Return.RetCdFunctional.retCdFunctional
