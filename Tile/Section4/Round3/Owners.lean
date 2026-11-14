/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.RetRows
import Tile.Section4.Round3.CensusB
import Tile.Section4.Round3.CensusF
import Tile.Section4.Round3.R5GateFibre3
import Tile.Section4.Round3.R5CodebookPremisesProved
import Tile.Section4.Round3.CD

/-!
# the source analysis (7/7): the ownership facts (table facts 3 and 4)

`R5GateFibre4.RetOwned s (Ret.Xe s)` and `R5GateFibre4.CdOwned s (R5NativeBoardS.nativeCd s)`:
every installed tile carrying a spelled RET face, or a spelled C′/D′ port face, on the matching
opposite face is the spelling of a reference tile.

Every such target label is `(y ++ tag s) ++ "@F2"` with `y` in the RET namespace `c43-r1-ret[`
(`RetLabels.RetNs`) or the climb literal, and the whole installed stock is split by family
(`owner_cases`):

* the eighteen foreign families carry no RET-namespace label (`CensusA/B/F`) and no climb
  label (`R5GateFibre3.*_free`);
* the six-key fork repair tiles carry neither (`seamFork_off`, a 48-face check);
* `.ret 2`/`.retSide _ 2` tiles are `fN 2 s` of repaired rows and their faces parse to the
  side `s` and frame `2` (the native-spelled rows of `.ret` carry the `RET:`/`PRB:` driver and
  are off); the other frames are off by the frame suffix;
* `.race55 2` tiles are framed source roles; the face parses to the role's base label;
* `.bgateSide s 2` carries the gate input `c43-r1-ret[D,gate]#side<s>@F2`.

The consumers then identify the owner: a repaired row with the same stripped label is the same
row (`stripped_injective`), a RACE55 role carrying a RET-side label is `start k`, `ain0` or the
claim (and those are `fS 2 s` of the RET_START, AIN and claim rows, `RetRows`), and the gate
is the gate stand-in of the C′/D′ reference system.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Owners

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.PassDriverReturnGenerated (Label inventoryTileAt startT Entry)
open Tile.Section4.Round3.R5RetNativeJ (retRows rotD fN sideName)
open Tile.Section4.Round3.R5RetResidue (fS)
open Tile.Section4.Round3.RetLabels
open Tile.Section4.Round3.RetRows
open Tile.Section4.Round3.CensusA (RetFree)
open Tile.Section4.U4.Race55Source (BaseLabel Role nativeTile stringFamily)
open Tile.Section4.Round3.QT (rhoPow)

attribute [local irreducible] Inventory.stock

/-! ## 1. Small literal facts -/

/-- Every RET source label begins `c43-r1-R` (the `RET:` driver) or `c43-r1-P` (the one PRB
literal). -/
theorem labelName_head : ∀ k : Label,
    (ReturnRoleData.labelName k).toList.take 8 = ("c43-r1-R" : String).toList ∨
      (ReturnRoleData.labelName k).toList.take 8 = ("c43-r1-P" : String).toList := by
  decide +kernel

/-- No RACE55 base spelling contains `'#'`. -/
theorem baseSpell_no_hash : ∀ b : BaseLabel, '#' ∉ (Race55Source.baseSpell b).toList := by
  decide +kernel

/-- The non-RET RACE55 base labels are off both targets. -/
theorem off_guide : ∀ p : Bool, ¬ RetNs (Race55Source.baseSpell (.guideFork p)) ∧
    Race55Source.baseSpell (.guideFork p) ≠ "c43-r1-win-climb[in]" := by decide +kernel

theorem off_reset : ∀ p : Bool, ¬ RetNs (Race55Source.baseSpell (.resetTerminal p)) ∧
    Race55Source.baseSpell (.resetTerminal p) ≠ "c43-r1-win-climb[in]" := by decide +kernel

theorem off_launch : ∀ p : Bool, ¬ RetNs (Race55Source.baseSpell (.launchNorth p)) ∧
    Race55Source.baseSpell (.launchNorth p) ≠ "c43-r1-win-climb[in]" := by decide +kernel

theorem off_aIn : ∀ (p : Bool) (k : Fin 55),
    ¬ RetNs (Race55Source.baseSpell (Race55Source.aInLabel p k)) ∧
      Race55Source.baseSpell (Race55Source.aInLabel p k) ≠ "c43-r1-win-climb[in]" := by
  decide +kernel

theorem off_aOut : ∀ (p : Bool) (k : Fin 55),
    ¬ RetNs (Race55Source.baseSpell (Race55Source.aOutLabel p k)) ∧
      Race55Source.baseSpell (Race55Source.aOutLabel p k) ≠ "c43-r1-win-climb[in]" := by
  decide +kernel

theorem off_centre : ¬ RetNs (Race55Source.baseSpell .centre) ∧
    Race55Source.baseSpell .centre ≠ "c43-r1-win-climb[in]" := by decide +kernel

/-- No RACE55 base spelling is a C′/D′ port spelling. -/
theorem race55_no_cd : ∀ (b : BaseLabel) (p : CDprimeStructural.Port),
    Race55Source.baseSpell b ≠ "c43-r1-ret[" ++ R5CdInstalledRepair.portBody p ++ "]" := by
  decide +kernel

theorem body_gate : ∀ p : CDprimeStructural.Port,
    "c43-r1-ret[" ++ R5CdInstalledRepair.portBody p ++ "]" = "c43-r1-ret[D,gate]" → p = .dGate := by
  decide +kernel

theorem stripped_gate : stripped (cdCode .dGate) = "c43-r1-ret[D,gate]" := by decide +kernel

theorem realCD_ne_ain0 : ∀ i ∈ realC ++ realD, i.val ≠ 199 := by decide +kernel

/-- The six-key fork repair tiles carry no RET-namespace label and no climb label. -/
theorem seamFork_off : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (P5SeamRepair.seamFork j p d).toList,
      ¬ RetNs l ∧ ∀ s : Fin 4, l ≠ R5GateFibre3.climbLabel s 2 := by
  decide +kernel

/-- A label beginning `c43-r1-R` or `c43-r1-P` is off both targets. -/
theorem head8_off {L : String}
    (h8 : L.toList.take 8 = ("c43-r1-R" : String).toList ∨
      L.toList.take 8 = ("c43-r1-P" : String).toList) :
    ¬ RetNs L ∧ ∀ s : Fin 4, L ≠ R5GateFibre3.climbLabel s 2 := by
  constructor
  · intro hR
    unfold RetNs at hR
    obtain ⟨t, ht⟩ := hR
    have h8' : L.toList.take 8 = ("c43-r1-r" : String).toList := by
      rw [← ht, List.take_append_of_le_length (by decide)]
      decide
    rcases h8 with h8 | h8 <;> rw [h8] at h8' <;> exact absurd h8' (by decide)
  · intro s hL
    have h8' : L.toList.take 8 = ("c43-r1-w" : String).toList := by
      rw [hL, R5GateFibre3.climbLabel_eq, String.toList_append,
        List.take_append_of_le_length (by decide)]
      decide
    rcases h8 with h8 | h8 <;> rw [h8] at h8' <;> exact absurd h8' (by decide)

/-- **The generic tag parse**: a side-tagged, framed label equal to a frame-2 target of side `s`
has the target's body, side and frame. -/
theorem tag_parse_gen {x y : String} (hx : '#' ∉ x.toList) (hy : '#' ∉ y.toList)
    (s' j s : Fin 4)
    (h : x ++ ("#side" ++ toString s'.val) ++ FrozenFrames.suffix j = (y ++ tag s) ++ "@F2") :
    x = y ∧ s' = s ∧ j = 2 := by
  rw [← suffix_two] at h
  have hl := congrArg String.toList h
  have hh : ("#side" : String).toList = '#' :: ("side" : String).toList := by decide
  simp only [String.toList_append, List.append_assoc, hh, List.cons_append, tag] at hl
  obtain ⟨e1, e2⟩ := R5GateFibre2.split_hash hx hy hl
  refine ⟨String.toList_injective e1, ?_⟩
  have e3 := List.append_cancel_left e2
  exact R5GateFibre2.tag_digit s' j s 2
    (String.toList_injective (by simpa [String.toList_append] using e3))

/-- The CBP codebook facts of `R5GateFibre2`, from the proved namespace fact. -/
theorem cbpEven : R5GateFibre2.CbpEvenTemplates := fun i t h =>
  R5CodebookPremisesProved.cbpCodebookNamespaced.1 false i t (by simpa using h)

theorem cbpOdd : R5GateFibre2.CbpOddTemplates := fun i t h =>
  R5CodebookPremisesProved.cbpCodebookNamespaced.1 true i t (by simpa using h)

theorem cbpEvenP : R5GateFibre2.CbpEvenPrivate := fun i x h =>
  R5CodebookPremisesProved.cbpCodebookNamespaced.2 false i x (by simpa using h)

theorem cbpOddP : R5GateFibre2.CbpOddPrivate := fun i x h =>
  R5CodebookPremisesProved.cbpCodebookNamespaced.2 true i x (by simpa using h)

/-! ## 2. The repaired RET rows behind a repaired tile -/

/-- A repaired RET tile is `liftTile repairName` of a repaired walk/C/D row other than the
AIN row. -/
theorem repair_cases (u : PhysicalTile 3 String) (hu : u ∈ ReturnStructural.repair194.stock) :
    ∃ i : Fin 305, i ∈ w11 ++ realC ++ realD ∧ i.val ≠ 199 ∧
      u = GlueLift.liftTile ReturnStructural.repairName (inventoryTileAt i.val) := by
  have hl : ∀ L : List (Fin 305),
      u ∈ (Family.ofList (L.filterMap ReturnStructural.repairTile?)).stock →
        ∃ i ∈ L, u = GlueLift.liftTile ReturnStructural.repairName (inventoryTileAt i.val) := by
    intro L hL
    rw [Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at hL
    obtain ⟨i, hi, hi'⟩ := hL
    rw [R5CdInstalledRepair.repairTile?_some] at hi'
    exact ⟨i, hi, (Option.some.inj hi').symm⟩
  rcases (ReturnStructural.repair_mem_iff u).mp hu with ⟨hw, hne⟩ | hc | hd
  · obtain ⟨i, hi, rfl⟩ := hl _ hw
    refine ⟨i, by simp [hi], ?_, rfl⟩
    intro h199
    apply hne
    unfold ReturnStructural.retAin0?
    rw [R5CdInstalledRepair.repairTile?_some]
    rw [show i.val = ReturnRoleData.ain0.val from h199]
  · obtain ⟨i, hi, rfl⟩ := hl _ hc
    exact ⟨i, by simp [hi], realCD_ne_ain0 i (by simp [hi]), rfl⟩
  · obtain ⟨i, hi, rfl⟩ := hl _ hd
    exact ⟨i, by simp [hi], realCD_ne_ain0 i (by simp [hi]), rfl⟩

theorem fN_zero (t : PassDriverReturnGenerated.PhysicalTile) :
    fN 2 0 t = FrozenFrames.tile 2 (GlueLift.liftTile ReturnStructural.repairName t) := by
  simp [fN, R5RetNativeJ.sideImg]

theorem fN_side {s : Fin 4} (hs : s ≠ 0) (t : PassDriverReturnGenerated.PhysicalTile) :
    fN 2 s t = FrozenFrames.tile 2
      (ReturnSideStructural.sideTile s (GlueLift.liftTile ReturnStructural.repairName t)) := by
  simp [fN, R5RetNativeJ.sideImg, hs]

/-! ## 3. The owner cases -/

/-- **Every installed tile carrying a frame-2 RET-side label is a repaired RET tile of the
same side, a framed RACE55 tile of the same side or the side gate.** -/
theorem owner_cases (x : PhysicalTile 3 String) (hx : x ∈ R5Platform.installedInventory.stock)
    (d : Direction 3) (y : String) (s : Fin 4) (hy : '#' ∉ y.toList)
    (hR : RetNs y ∨ y = "c43-r1-win-climb[in]")
    (h : x d = some ((y ++ tag s) ++ "@F2")) :
    (∃ i : Fin 305, i ∈ w11 ++ realC ++ realD ∧ i.val ≠ 199 ∧
        x = fN 2 s (inventoryTileAt i.val) ∧
        ∃ (e' : Direction 3) (g' : Label), inventoryTileAt i.val e' = some g' ∧ stripped g' = y) ∨
    (∃ (r : Role) (d' : Direction 3) (b : BaseLabel),
        x = FrozenFrames.tile 2 (stringFamily.gen (s, r)) ∧
        Race55Source.Port r d' b ∧ Race55Source.baseSpell b = y) ∨
    (y = "c43-r1-ret[D,gate]" ∧ x = FrozenBgateSideFrames.key s 2) := by
  have hL : RetNs ((y ++ tag s) ++ "@F2") ∨ (y ++ tag s) ++ "@F2" = R5GateFibre3.climbLabel s 2 := by
    rcases hR with hR | rfl
    · exact Or.inl ((hR.append _).append _)
    · right
      fin_cases s <;> decide
  change x ∈ R5Platform.platform.tileSet at hx
  rw [R5Platform.mem_platform_iff] at hx
  rcases hx with ⟨hx, -⟩ | ⟨j, p, hj, rfl⟩
  · obtain ⟨f, i, rfl⟩ := Inventory.mem_stock_iff_gen.mp hx
    have free : ∀ (P : Prop), RetFree f → R5GateFibre3.ClimbFree s 2 f → P := by
      intro P hF hC
      rcases hL with hL | hL
      · exact absurd hL (hF i d _ h)
      · exact absurd hL (hC i d _ h)
    cases f with
    | bgate j => exact free _ (CensusA.bgate_free j) (R5GateFibre3.bgate_free s 2 j)
    | cbp side =>
      exact free _ (CensusB.cbp_free R5CodebookPremisesProved.cbpCodebookNamespaced side)
        (R5GateFibre3.cbp_free cbpEven cbpOdd cbpEvenP cbpOddP s 2 side)
    | cdprime j => exact free _ (CensusA.cdprime_free j) (R5GateFibre3.cdprime_free s 2 j)
    | drp j => exact free _ (CensusB.drp_free j) (R5GateFibre3.drp_free s 2 j)
    | f j => exact free _ (CensusF.f_free j) (R5GateFibre3.f_free s 2 j)
    | fan side => exact free _ (CensusA.fan_free side) (R5GateFibre3.fan_free s 2 side)
    | fup side => exact free _ (CensusA.fup_free side) (R5GateFibre3.fup_free s 2 side)
    | leg j => exact free _ (CensusA.leg_free j) (R5GateFibre3.leg_free s 2 j)
    | originGate j =>
      exact free _ (CensusA.originGate_free j) (R5GateFibre3.originGate_free s 2 j)
    | originProbeRace j =>
      exact free _ (CensusA.originProbeRace_free j)
        (R5GateFibre3.originProbeRace_free s 2 j)
    | originRetCd j =>
      exact free _ (CensusA.originRetCd_free j) (R5GateFibre3.originRetCd_free s 2 j)
    | originSeal j =>
      exact free _ (CensusA.originSeal_free j) (R5GateFibre3.originSeal_free s 2 j)
    | q6d j => exact free _ (CensusA.q6d_free j) (R5GateFibre3.q6d_free s 2 j)
    | q6eStitch j =>
      exact free _ (CensusA.q6eStitch_free j) (R5GateFibre3.q6eStitch_free s 2 j)
    | q6e j =>
      exact free _ (CensusB.q6e_free j)
        (R5GateFibre3.q6e_free R5CodebookPremisesProved.q6eCodebookGate3 s 2 j)
    | seed => exact free _ CensusB.seed_free (R5GateFibre3.seed_free s 2)
    | z10b j => exact free _ (CensusB.z10b_free j) (R5GateFibre3.z10b_free s 2 j)
    | bgateSide s' j' =>
      rcases R5LabelOwnershipR1Gates.installed_side_sound s' j' i d _ h with ⟨-, hl⟩ | ⟨-, hl⟩
      · right; right
        have hG : R5GateFibre.G = "c43-r1-ret[D,gate]" ++ "#side" := by decide
        have hl' : "c43-r1-ret[D,gate]" ++ ("#side" ++ toString s'.val) ++ FrozenFrames.suffix j' =
            (y ++ tag s) ++ "@F2" := by
          rw [hl, R5GateFibre.inputLabel_eq, hG]
          simp only [String.append_assoc]
        obtain ⟨hyg, rfl, rfl⟩ := tag_parse_gen (by decide) hy s' j' s hl'
        refine ⟨hyg.symm, ?_⟩
        have hm : (r5Inventory.family (.bgateSide s' 2)).gen i ∈
            (FrozenBgateSideFrames.family s' 2).stock := Family.gen_mem_stock _ i
        rw [FrozenBgateSideFrames.stock_family] at hm
        exact Finset.mem_singleton.mp hm
      · exfalso
        rcases hL with hL | hL
        · exact CensusA.gates_allows_off _ d _ hl hL
        · exact R5GateFibre3.gates_allows_off _ d _ s 2 hl hL
    | race55 j =>
      right; left
      have hm : (r5Inventory.family (.race55 j)).gen i ∈
          (r5Inventory.family (.race55 j)).stock := Family.gen_mem_stock _ i
      change _ ∈ (if j.val = 0 then stringFamily
        else FrozenFrames.family j stringFamily).stock at hm
      obtain ⟨⟨s', r⟩, hgen⟩ : ∃ i0 : Fin 4 × Role,
          (r5Inventory.family (.race55 j)).gen i =
            (if j.val = 0 then stringFamily.gen i0
              else FrozenFrames.tile j (stringFamily.gen i0)) := by
        by_cases hj : j.val = 0
        · rw [if_pos hj] at hm
          obtain ⟨i0, h0⟩ := Family.mem_stock.mp hm
          exact ⟨i0, by rw [if_pos hj, h0]⟩
        · rw [if_neg hj, FrozenFrames.stock_family] at hm
          obtain ⟨t, ht, h0⟩ := Finset.mem_image.mp hm
          obtain ⟨i0, rfl⟩ := Family.mem_stock.mp ht
          exact ⟨i0, by rw [if_neg hj, h0]⟩
      have hface : ∃ d1 : Direction 3,
          (if j.val = 0 then stringFamily.gen (s', r)
            else FrozenFrames.tile j (stringFamily.gen (s', r))) d =
            (nativeTile r d1).map (fun b => FrozenFrames.label j (Race55Source.spell (s', b))) := by
        split_ifs with hj
        · refine ⟨(Race55Source.rot s').symm d, ?_⟩
          rw [R5FamNativeCentre.stringFamily_face]
          have hj0 : j = 0 := Fin.ext hj
          subst hj0
          simp only [FrozenFrames.label_zero]
        · refine ⟨(Race55Source.rot s').symm ((FrameAction.dirPerm (rhoPow j.val)).symm d), ?_⟩
          rw [FrozenFrames.tile_apply, R5FamNativeCentre.stringFamily_face, Option.map_map]
          rfl
      obtain ⟨d1, hd1⟩ := hface
      rw [hgen, hd1] at h
      obtain ⟨b, hb, hbl⟩ := Option.map_eq_some_iff.mp h
      have hbl' : Race55Source.baseSpell b ++ ("#side" ++ toString s'.val) ++ FrozenFrames.suffix j =
          (y ++ tag s) ++ "@F2" := by
        rw [← hbl]
        unfold FrozenFrames.label Race55Source.spell SourceSpell.side SourceSpell.suffix
        rfl
      obtain ⟨hby, rfl, rfl⟩ := tag_parse_gen (baseSpell_no_hash b) hy s' j s hbl'
      refine ⟨r, d1, b, ?_, (Race55Source.nativeTile_some_iff _ _ _).mp hb, hby⟩
      rw [hgen, if_neg (by decide)]
    | ret j =>
      left
      have hm : (r5Inventory.family (.ret j)).gen i ∈ (ReturnSideStructural.retFamily j).stock :=
        Family.gen_mem_stock _ i
      rw [ReturnSideStructural.retFamily, FrozenFrames.stock_family] at hm
      obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp hm
      rw [← hut] at h ⊢
      rcases (ReturnStructural.base_mem_iff u).mp hu with hn | hrep
      · exfalso
        rw [ReturnStructural.native_string_stock] at hn
        obtain ⟨t0, -, rfl⟩ := Finset.mem_image.mp hn
        rw [FrozenFrames.tile_apply] at h
        obtain ⟨w, hw, hwl⟩ := Option.map_eq_some_iff.mp h
        rw [GlueLift.liftTile_apply] at hw
        obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp hw
        have h8 : (FrozenFrames.label j (ReturnStructural.sourceName k)).toList.take 8 =
            (ReturnRoleData.labelName k).toList.take 8 := by
          show ((ReturnRoleData.labelName k ++ FrozenFrames.suffix j).toList).take 8 = _
          rw [String.toList_append, List.take_append_of_le_length
            (R5SeedRootedNative.labelName_prefix_safe k).2.2.1]
        have hoff := head8_off (L := FrozenFrames.label j (ReturnStructural.sourceName k))
          (by rw [h8]; exact labelName_head k)
        rw [hwl] at hoff
        rcases hL with hL | hL
        · exact hoff.1 hL
        · exact hoff.2 s hL
      · have hu' : u ∈ ReturnStructural.repair194.stock := by
          rw [ReturnStructural.repair_mem_iff]
          rcases hrep with ⟨hw, hw'⟩ | hc | hd
          · exact Or.inl ⟨hw, hw'⟩
          · exact Or.inr (Or.inl hc)
          · exact Or.inr (Or.inr hd)
        obtain ⟨i0, hi0, h199, rfl⟩ := repair_cases u hu'
        rw [FrozenFrames.tile_apply, GlueLift.liftTile_apply, Option.map_map] at h
        obtain ⟨k, hk, hkl⟩ := Option.map_eq_some_iff.mp h
        have hkl' : stripped k ++ ("#side" ++ toString (0 : Fin 4).val) ++ FrozenFrames.suffix j =
            (y ++ tag s) ++ "@F2" := by
          rw [← hkl]
          simp only [Function.comp_apply]
          unfold FrozenFrames.label
          rw [repairName_eq, show ("#side0" : String) = "#side" ++ toString (0 : Fin 4).val from
            by decide]
        obtain ⟨hyk, hs0, rfl⟩ := tag_parse_gen (stripped_no_hash k) hy 0 j s hkl'
        subst hs0
        exact ⟨i0, hi0, h199, (fN_zero _).symm, _, k, hk, hyk⟩
    | retSide s3 j =>
      left
      have hm : (r5Inventory.family (.retSide s3 j)).gen i ∈
          (ReturnSideStructural.sideFamily (ReturnSideStructural.sideOfId s3) j).stock :=
        Family.gen_mem_stock _ i
      obtain ⟨u, hu, hut⟩ := (ReturnSideStructural.sideFamily_mem_iff _ j _).mp hm
      rw [← hut] at h ⊢
      obtain ⟨i0, hi0, h199, rfl⟩ := repair_cases u hu
      have hne : ReturnSideStructural.sideOfId s3 ≠ 0 := by
        intro h0
        have := congrArg Fin.val h0
        simp [ReturnSideStructural.sideOfId] at this
      rw [FrozenFrames.tile_apply] at h
      change ((GlueLift.liftTile ReturnStructural.repairName (inventoryTileAt i0.val)
        ((FrameAction.dirPerm (rhoPow (ReturnSideStructural.sideOfId s3).val)).symm
          ((FrameAction.dirPerm (rhoPow j.val)).symm d))).map
          (ReturnSideStructural.sideLabel (ReturnSideStructural.sideOfId s3))).map
          (FrozenFrames.label j) = some _ at h
      rw [GlueLift.liftTile_apply, Option.map_map, Option.map_map] at h
      obtain ⟨k, hk, hkl⟩ := Option.map_eq_some_iff.mp h
      have hkl' : stripped k ++ ("#side" ++ toString (ReturnSideStructural.sideOfId s3).val) ++
          FrozenFrames.suffix j = (y ++ tag s) ++ "@F2" := by
        rw [← hkl]
        simp only [Function.comp_apply]
        unfold FrozenFrames.label
        have hsn : ReturnSideStructural.sideLabel (ReturnSideStructural.sideOfId s3)
            (ReturnStructural.repairName k) = stripped k ++ tag (ReturnSideStructural.sideOfId s3) := by
          rw [← sideName_repairName]
          simp [sideName, hne]
        rw [hsn]
        rfl
      obtain ⟨hyk, hs0, rfl⟩ := tag_parse_gen (stripped_no_hash k) hy _ j s hkl'
      subst hs0
      exact ⟨i0, hi0, h199, (fN_side hne _).symm, _, k, hk, hyk⟩
  · exfalso
    have hl := seamFork_off j p d ((y ++ tag s) ++ "@F2") (by rw [h]; simp)
    rcases hL with hL | hL
    · exact hl.1 hL
    · exact hl.2 s hL

/-! ## 4. `RetOwned` (table fact 3) -/

/-! ## 5. `CdOwned` (table fact 4) -/

theorem nativeCd_role (s : Fin 4) (r : CDprimeStructural.Role) :
    R5NativeBoardS.nativeCd s (CDprimeStructural.sourceFaces r) =
      R5CdCoherence.spellCD 2 s (CDprimeStructural.sourceFaces r) := by
  rw [CD.nativeCd_eq_repaired s]
  exact R5CdInstalledRepair.fCS'_role CD.start_shape92 s r

theorem cdLabel_eq (s : Fin 4) (p : CDprimeStructural.Port) :
    FrozenFrames.label 2 (R5CdCoherence.portName s p) =
      (("c43-r1-ret[" ++ R5CdInstalledRepair.portBody p ++ "]") ++ tag s) ++ "@F2" := by
  rw [← R5CdInstalledRepair.wireName_cd]
  unfold FrozenFrames.label R5CdInstalledRepair.wireName R5CdInstalledRepair.baseName
    R5CdInstalledRepair.wireBody tag
  rw [suffix_two]
  simp only [String.append_assoc]

/-- **`CdOwned s` for the KONN-patched native C′/D′ map.** -/
theorem cdOwned (s : Fin 4) : R5GateFibre4.CdOwned s (R5NativeBoardS.nativeCd s) := by
  intro r e x hx hface hsome
  rw [nativeCd_role, R5CdCoherence.spellCD_face] at hface hsome
  rw [Option.isSome_map] at hsome
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  rw [hp, Option.map_some, cdLabel_eq] at hface
  have hy : '#' ∉ ("c43-r1-ret[" ++ R5CdInstalledRepair.portBody p ++ "]").toList := by
    rw [← stripped_cdCode p]
    exact stripped_no_hash _
  have hR : RetNs ("c43-r1-ret[" ++ R5CdInstalledRepair.portBody p ++ "]") ∨
      ("c43-r1-ret[" ++ R5CdInstalledRepair.portBody p ++ "]") = "c43-r1-win-climb[in]" := by
    left
    unfold RetNs
    rw [String.toList_append, String.toList_append, List.append_assoc]
    exact List.prefix_append _ _
  rcases owner_cases x hx _ _ s hy hR hface with
    ⟨i0, hi0, h199, rfl, e', g', hg', hyk⟩ | ⟨rr, d', b, rfl, hport, hb⟩ | ⟨hyg, rfl⟩
  · have hgg : g' = cdCode p := stripped_injective (hyk.trans (stripped_cdCode p).symm)
    subst hgg
    simp only [List.mem_append] at hi0
    rcases hi0 with (hw | hc) | hd
    · by_cases h299 : i0.val = 299
      · refine ⟨R5CdNativeJ.konnTile, R5CdNativeJ.tileOf_mem .konn, ?_⟩
        rw [CD.nativeCd_eq_repaired, R5CdInstalledRepair.fCS'_konn]
        unfold R5CdInstalledRepair.konnCarrier
        rw [show R5CdInstalledRepair.row299.val = i0.val from h299.symm]
      · exact absurd hg' (w11_no_cd i0 hw h299 e' p)
    · obtain ⟨r', hr'⟩ := cd_row_role i0 (by simp [hc])
      refine ⟨CDprimeStructural.sourceFaces r', R5CdNativeJ.tileOf_mem (.role r'), ?_⟩
      rw [nativeCd_role, ← R5CdInstalledRepair.fN_role, hr']
    · obtain ⟨r', hr'⟩ := cd_row_role i0 (by simp [hd])
      refine ⟨CDprimeStructural.sourceFaces r', R5CdNativeJ.tileOf_mem (.role r'), ?_⟩
      rw [nativeCd_role, ← R5CdInstalledRepair.fN_role, hr']
  · exact (race55_no_cd b p hb).elim
  · have hp' : p = .dGate := body_gate p hyg
    subst hp'
    refine ⟨R5CdNativeJ.gateTile, R5CdNativeJ.tileOf_mem .gate, ?_⟩
    rw [CD.nativeCd_eq_repaired, R5CdInstalledRepair.fCS'_gate]

end Tile.Section4.Round3.Owners

#print axioms Tile.Section4.Round3.Owners.owner_cases
#print axioms Tile.Section4.Round3.Owners.cdOwned
