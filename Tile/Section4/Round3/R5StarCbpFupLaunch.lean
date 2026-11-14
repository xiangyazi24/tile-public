/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFupContact

/-!
# CBP → FUP: whole-U* contact of the `kFUP.1` keyed-route launch tile

The CBP keyed-return supplement (`FamilySelectKeyedRouteStructural`) ends every route in the
head role `head 50`.  For the live key `fup` this tile has two faces: its input `-z`
(`headEdge 49`) and its launch `+z`, spelled `launchSpell side parity .fup`
(`c43-r1-FUP<side>:…kFUP.1…`).  `launchTile side parity` is that tile in the installed CBP
frame; `launchTile_mem` places it in the installed CBP family.

`launch_positive_contact`: a positive bond of `launchTile side parity` with any U\* tile
(`DelayDepositRepairStock.starInventory.stock`) is

* its input face `-z`, or
* a FUP row `k' < 7884` of the same side, `fupTile side k'`, on its assigned input face `-z`
  (`R5StarFupCheck.predOf k' = some (-z)`).

## Proof

The launch label is in the FUP namespace (`launch_eq`: it is the FUP label `4613` or `4578`),
so the partner is a FUP or a CBP tile (`R5StarFNs.fupNs_owner`).  A CBP tile presents a FUP
label only on `+z` (`R5StarCbpFupFace.cbp_hu`), but the partner face is `-z`.  A FUP row of
side `s'` carrying the label on `-z`: the side digit and `labelName_injective` give `s' = side`
and the label `4578`/`4613` (`R5StarFupContact.fupLabel_inj`); the masks of these labels have
the `+z` bit and the checker forbids opposite bits, so `-z` is the row's assigned input.

No `sorry`, `axiom` or `native_decide`; the only new kernel facts are direction checks and the
two faces of the source cell `head 50`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCbpFupLaunch

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.R5StarFupCheck
open Tile.Section4.Round3.R5StarFupContact
open Tile.Section4.Round3.R5StarFNs (HU)
open DelayDepositRepairStock

abbrev zm : Direction 3 := ⟨2, .negative⟩
abbrev zp : Direction 3 := ⟨2, .positive⟩

/-- The source index of the `fup` head-50 cell of parity `parity`. -/
def launchIndex (parity : Bool) : FamilySelectKeyedRouteStructural.Index :=
  ⟨parity, .fup, .head 50⟩

/-- The installed CBP launch tile of the keyed route with key `fup`. -/
def launchTile (side : Fin 4) (parity : Bool) : PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
    (FamilySelectKeyedRouteStructural.sourceTile side (launchIndex parity))

/-- **The launch tile is a tile of the installed CBP family of its side.** -/
theorem launchTile_mem (side : Fin 4) (parity : Bool) :
    launchTile side parity ∈ (r5Inventory.family (Fam.cbp side)).stock := by
  change launchTile side parity ∈ (FamilySelect.physicalFamily side).stock
  rw [FamilySelect.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
  rw [FamilySelect.stringFamily, Family.stock_union]
  exact Finset.mem_union_right _
    (Family.gen_mem_stock (FamilySelectKeyedRouteStructural.stringFamily side)
      (launchIndex parity))

/-- The two faces of the source cell `head 50`. -/
theorem head50_faces : ∀ d : Direction 3,
    FamilySelectKeyedRouteStructural.sourceFaces (.head 50) d =
      if d = zm then some (.headEdge 49) else if d = zp then some .launch else none := by
  decide

/-- The CBP frame turn. -/
abbrev σ (side : Fin 4) : Direction 3 ≃ Direction 3 :=
  FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex side).val)

theorem σ_symm_zm : ∀ side : Fin 4, (σ side).symm zm = zm := by decide

theorem σ_symm_zp : ∀ side : Fin 4, (σ side).symm zp = zp := by decide

theorem σ_symm_eq_zm : ∀ (side : Fin 4) (e : Direction 3), (σ side).symm e = zm → e = zm := by
  decide

theorem σ_symm_eq_zp : ∀ (side : Fin 4) (e : Direction 3), (σ side).symm e = zp → e = zp := by
  decide

theorem launchTile_apply (side : Fin 4) (parity : Bool) (e : Direction 3) :
    launchTile side parity e =
      ((FamilySelectKeyedRouteStructural.sourceFaces (.head 50) ((σ side).symm e)).map
        (FamilySelectKeyedRouteStructural.spell side parity .fup)).map
          (FrozenFrames.label (CBPElbow.cbpFrameIndex side)) := rfl

/-- The input face of the launch tile carries `headEdge 49`. -/
theorem launchTile_zm (side : Fin 4) (parity : Bool) :
    launchTile side parity zm = some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.spell side parity .fup (.headEdge 49))) := by
  rw [launchTile_apply, σ_symm_zm, head50_faces, if_pos rfl]
  rfl

theorem R_zm : ∀ s : Fin 4, R s zm = zm := by decide

/-- The launch face carries the framed `kFUP.1` launch spelling. -/
theorem launchTile_zp (side : Fin 4) (parity : Bool) :
    launchTile side parity zp = some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.launchSpell side parity .fup)) := by
  rw [launchTile_apply, σ_symm_zp, head50_faces, if_neg (show zp ≠ zm by decide), if_pos rfl]
  rfl

/-- The FUP label of the launch: `4613` (even route) or `4578` (odd route). -/
def launchCode (parity : Bool) : Fin 7888 :=
  if parity then ⟨4578, by decide⟩ else ⟨4613, by decide⟩

theorem launchSpell_eq (side : Fin 4) (parity : Bool) :
    FamilySelectKeyedRouteStructural.launchSpell side parity .fup =
      FupString.labelName side (launchCode parity) := by
  cases parity
  · exact (launch_eq side).1
  · exact (launch_eq side).2

theorem launchCode_mask (parity : Bool) : bit (maskOf (launchCode parity).val) 5 = true := by
  cases parity
  · exact mask_4613
  · exact mask_4578

theorem launchCode_not_fan (parity : Bool) :
    ¬ ((launchCode parity).val = 4574 ∨ (launchCode parity).val = 4611) := by
  cases parity <;> decide

attribute [local irreducible] E N starInventory

/-- **Whole-U* contact of the CBP `kFUP.1` launch tile.**  A positive bond of
`launchTile side parity` with a U* tile across `e` is its input face `-z`, or the partner is
the FUP row `fupTile side k'` (`k' < 7884`) whose assigned input face is `-z`. -/
theorem launch_positive_contact (side : Fin 4) (parity : Bool)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (launchTile side parity) tile e) :
    (e = zm ∧ ∃ label : String, launchTile side parity zm = some label ∧
        tile zm.opposite = some label) ∨
      (∃ k', k' < 7884 ∧ predOf k' = some zm ∧ tile = fupTile side k' ∧
        e.opposite = R side zm) := by
  obtain ⟨label, hX, hT⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have hX' := hX
  rw [launchTile_apply, head50_faces] at hX'
  by_cases hzm : (σ side).symm e = zm
  · have he := σ_symm_eq_zm side e hzm
    subst he
    exact Or.inl ⟨rfl, label, hX, hT⟩
  rw [if_neg hzm] at hX'
  by_cases hzp : (σ side).symm e = zp
  swap
  · rw [if_neg hzp] at hX'
    exact absurd hX' (by simp)
  have he := σ_symm_eq_zp side e hzp
  subst he
  rw [launchTile_zp] at hX
  have hL := (Option.some.inj hX).symm
  subst hL
  have hz : zp.opposite = zm := rfl
  rw [hz] at hT
  have hfr := cbpFrame_eq side
  have hHU : HeadIn HU (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.launchSpell side parity .fup)) := by
    rw [launchSpell_eq]
    exact labelName_hu side _ (launchCode_not_fan parity) _
  rcases R5StarFNs.fupNs_owner tile ht _ _ hT hHU with ⟨s', hs'⟩ | ⟨s', hs'⟩
  · obtain ⟨k', hk', rfl⟩ := mem_fup_stock s' tile hs'
    rw [fupTile_apply, R_symm_zm] at hT
    obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hT
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [launchSpell_eq, hfr] at hxl
    obtain ⟨hs, hcc⟩ := fupLabel_inj side s' (launchCode parity) c' hxl
    subst hs
    subst hcc
    refine Or.inr ⟨k', hk', ?_, rfl, ?_⟩
    · obtain ⟨p, hp, hmask⟩ := out_mask R5StarFupCheckRun.fupCheck_true k' hk'
      by_cases hpz : zm = p
      · rw [hp, hpz]
      · exfalso
        have hb := hmask zm (launchCode parity) hc' hpz
        have hpf := pair_free R5StarFupCheckRun.fupCheck_true (launchCode parity).val
          (launchCode parity).isLt 4 (by decide)
        rw [oppIdx_4] at hpf
        exact hpf ⟨hb, launchCode_mask parity⟩
    · exact (R_zm _).symm
  · exfalso
    obtain ⟨hz', -⟩ := R5StarCbpFupFace.cbp_hu s' tile hs' _ _ hT hHU
    exact absurd hz' (by decide)

end Tile.Section4.Round3.R5StarCbpFupLaunch

#print axioms Tile.Section4.Round3.R5StarCbpFupLaunch.launchTile_mem
#print axioms Tile.Section4.Round3.R5StarCbpFupLaunch.launch_positive_contact
