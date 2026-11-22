/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Race.Spell
import Tile.Construction.Race.ApexFibre
import Tile.Construction.Family.Owners
import Tile.Construction.Return.RetNativeJ

/-!
# RACE55 RET-side outputs: whole-U* receiver fibres, every frame and side

The four RACE55 outputs spelled in the RET namespace or as the climb
(`docs/r5-orientation-close-plan.md` §3; an earlier draft `race55-orientation-family.md` §5): the
claim's climb `W`, the RET_START edges `S_k`, the A entry `A` and the AIN edge `B_0`.  For each, at
every outer frame `j` and side `s`:

* `climb_star`: the only U* tile carrying `W` on `θ(zp.opposite)` (= `θ(zm)`) is `start 0`;
* `startEdge_star`: the only U* tile carrying `S_k` on `θ((sOut k).opposite)` is `start (k+1)`;
* `aEntry_star`: the only U* tile carrying `A` on `θ((sOut 91).opposite)` (= `θ(xp)`) is `ain0`;
* `ainEdge0_star`: the only U* tile carrying `B_0` on `θ(xm.opposite)` (= `θ(xp)`) is the repaired
  RET row 150 `fN j s (inventoryTileAt 150)` (AIN1), the sole foreign child of RACE55.

## Method

`owner_cases_frame` is `Owners.owner_cases` at an arbitrary outer frame and in U0: a tile
carrying a side-tagged RET-namespace or climb label is a repaired RET row of the same side and
frame, a RACE55 role of the same side and frame, or the side gate.  The eighteen foreign
families are excluded by the frame-free RET-namespace census
(`Tile.Construction.Family.CensusA/B/F`) and the frame-parameterized climb census
(`Tile.Construction.Family.GateFibre3.*_free`).

The RET rows are identified with the RET stock's own kernel-checked certificates:

* the winner-return route check `Tile.Construction.Return.WinnerReturnForced.chk_start` (RET_START,
  AIN0, AIN1, …), through `rawRouteCheck_sound`, gives the receiver fibre of every RET_START row, of
  the start/AIN seam and of AIN0 in the whole RET stock (`LocalStepOK`);
* the receiver index `Tile.Construction.Return.Stock.portIndex` (`portIndex_check`) gives the one
  remaining query, the climb on `zm`: its bucket is the RET_START head row `1`.

A repaired row cannot be a RET_START row (`Tile.Construction.Return.RetRows.repair_not_start`) or
the AIN row `199`, so W, S_k and A have no RET receiver and B_0 has exactly row 150.  No stock,
codebook or table is enumerated; the new kernel evaluations are bucket `1` of the `zm` receiver
index, the single face `xm` of row 150 and the row of `start 0`.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.RetFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)
open Tile.Construction.Return.RetNativeJ (rotD fN sideName)
open Tile.Construction.Return.RetLabels
open Tile.Construction.Return.RetRows
open Tile.Construction.Family.Owners
open Tile.Construction.Family.CensusA (RetFree)
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel
  sOutLabel)
open Tile.Construction.Native.QT (rhoPow)
open Tile.Construction.Race.Labels
open Tile.Construction.Race.Spell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-! ## 1. Frame-general parses -/

theorem tag_parse_frame {x y : String} (hx : '#' ∉ x.toList) (hy : '#' ∉ y.toList)
    (s' j s j0 : Fin 4)
    (h : x ++ ("#side" ++ toString s'.val) ++ Tile.Construction.Frames.Frozen.suffix j =
      (y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0) :
    x = y ∧ s' = s ∧ j = j0 := by
  have hl := congrArg String.toList h
  have hh : ("#side" : String).toList = '#' :: ("side" : String).toList := by decide
  simp only [String.toList_append, List.append_assoc, hh, List.cons_append, tag] at hl
  obtain ⟨e1, e2⟩ := Tile.Construction.Family.GateFibre2.split_hash hx hy hl
  refine ⟨String.toList_injective e1, ?_⟩
  have e3 := List.append_cancel_left e2
  exact Tile.Construction.Family.GateFibre2.tag_digit s' j s j0
    (String.toList_injective (by simpa [String.toList_append] using e3))

/-- A label beginning `c43-r1-R` or `c43-r1-P` is off both targets at every frame. -/
theorem head8_off_frame {L : String}
    (h8 : L.toList.take 8 = ("c43-r1-R" : String).toList ∨
      L.toList.take 8 = ("c43-r1-P" : String).toList) :
    ¬ RetNs L ∧ ∀ s j : Fin 4, L ≠ Tile.Construction.Family.GateFibre3.climbLabel s j := by
  constructor
  · exact (head8_off h8).1
  · intro s j hL
    have h8' : L.toList.take 8 = ("c43-r1-w" : String).toList := by
      rw [hL, Tile.Construction.Family.GateFibre3.climbLabel_eq, String.toList_append,
        List.take_append_of_le_length (by decide)]
      decide
    rcases h8 with h8 | h8 <;> rw [h8] at h8' <;> exact absurd h8' (by decide)

theorem target_eq (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b = (Race55Source.baseSpell b ++ tag s) ++
        Tile.Construction.Frames.Frozen.suffix j := by
  rw [raceLabel_eq]
  simp only [tag, String.append_assoc]

theorem rotD_eq_theta : ∀ (j s : Fin 4) (e : Direction 3), rotD j s e = theta j s e := by
  decide

/-! ## 2. The owner cases at an arbitrary frame (U0) -/

set_option linter.constructorNameAsVariable false in
/-- **Every U0 tile carrying a side-tagged RET-namespace or climb label is a repaired RET row,
a RACE55 role or the side gate, of the label's side and frame.** -/
theorem owner_cases_frame (x : PhysicalTile 3 String) (hx : x ∈ r5Inventory.stock)
    (d : Direction 3) (y : String) (s j0 : Fin 4) (hy : '#' ∉ y.toList)
    (hR : RetNs y ∨ y = "c43-r1-win-climb[in]")
    (h : x d = some ((y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0)) :
    (∃ i : Fin 305, i ∈ w11 ++ realC ++ realD ∧ i.val ≠ 199 ∧
        x = fN j0 s (inventoryTileAt i.val)) ∨
    (∃ r : Role, x = raceTile j0 s r) ∨
    (y = "c43-r1-ret[D,gate]" ∧ x = Tile.Construction.Frames.FrozenBgateSides.key s j0) := by
  have hL : RetNs ((y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0) ∨
      (y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0 =
          Tile.Construction.Family.GateFibre3.climbLabel s j0 := by
    rcases hR with hR | rfl
    · exact Or.inl ((hR.append _).append _)
    · right
      rw [Tile.Construction.Family.GateFibre3.climbLabel_eq]
      have hG : Tile.Construction.Family.GateFibre3.G = "c43-r1-win-climb[in]" ++ "#side" := by
          decide
      rw [hG]
      simp only [tag, String.append_assoc]
  obtain ⟨f, i, rfl⟩ := Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp hx
  have free : ∀ (P : Prop), RetFree f → Tile.Construction.Family.GateFibre3.ClimbFree s j0 f →
      P := by
    intro P hF hC
    rcases hL with hL | hL
    · exact absurd hL (hF i d _ h)
    · exact absurd hL (hC i d _ h)
  cases f with
  | bgate j => exact free _ (Tile.Construction.Family.CensusA.bgate_free j)
                  (Tile.Construction.Family.GateFibre3.bgate_free s j0 j)
  | cbp side =>
    exact free _ (Tile.Construction.Family.CensusB.cbp_free
        Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced side)
      (Tile.Construction.Family.GateFibre3.cbp_free cbpEven cbpOdd cbpEvenP cbpOddP s j0 side)
  | cdprime j => exact free _ (Tile.Construction.Family.CensusA.cdprime_free j)
                  (Tile.Construction.Family.GateFibre3.cdprime_free s j0 j)
  | drp j => exact free _ (Tile.Construction.Family.CensusB.drp_free j)
              (Tile.Construction.Family.GateFibre3.drp_free s j0 j)
  | f j => exact free _ (Tile.Construction.Family.CensusF.f_free j)
              (Tile.Construction.Family.GateFibre3.f_free s j0 j)
  | fan side => exact free _ (Tile.Construction.Family.CensusA.fan_free side)
                  (Tile.Construction.Family.GateFibre3.fan_free s j0 side)
  | fup side => exact free _ (Tile.Construction.Family.CensusA.fup_free side)
                  (Tile.Construction.Family.GateFibre3.fup_free s j0 side)
  | leg j => exact free _ (Tile.Construction.Family.CensusA.leg_free j)
              (Tile.Construction.Family.GateFibre3.leg_free s j0 j)
  | originGate j =>
    exact free _ (Tile.Construction.Family.CensusA.originGate_free j)
        (Tile.Construction.Family.GateFibre3.originGate_free s j0 j)
  | originProbeRace j =>
    exact free _ (Tile.Construction.Family.CensusA.originProbeRace_free j)
      (Tile.Construction.Family.GateFibre3.originProbeRace_free s j0 j)
  | originRetCd j =>
    exact free _ (Tile.Construction.Family.CensusA.originRetCd_free j)
        (Tile.Construction.Family.GateFibre3.originRetCd_free s j0 j)
  | originSeal j =>
    exact free _ (Tile.Construction.Family.CensusA.originSeal_free j)
        (Tile.Construction.Family.GateFibre3.originSeal_free s j0 j)
  | q6d j => exact free _ (Tile.Construction.Family.CensusA.q6d_free j)
              (Tile.Construction.Family.GateFibre3.q6d_free s j0 j)
  | q6eStitch j =>
    exact free _ (Tile.Construction.Family.CensusA.q6eStitch_free j)
        (Tile.Construction.Family.GateFibre3.q6eStitch_free s j0 j)
  | q6e j =>
    exact free _ (Tile.Construction.Family.CensusB.q6e_free j)
      (Tile.Construction.Family.GateFibre3.q6e_free
          Tile.Construction.Family.CodebookPremisesProved.q6eCodebookGate3 s j0 j)
  | seed => exact free _ Tile.Construction.Family.CensusB.seed_free
              (Tile.Construction.Family.GateFibre3.seed_free s j0)
  | z10b j => exact free _ (Tile.Construction.Family.CensusB.z10b_free j)
                  (Tile.Construction.Family.GateFibre3.z10b_free s j0 j)
  | bgateSide s' j' =>
    rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound s' j' i d _ h with
        ⟨-, hl⟩ | ⟨-, hl⟩
    · right; right
      have hG : Tile.Construction.Family.GateFibre.G = "c43-r1-ret[D,gate]" ++ "#side" := by decide
      have hl' : "c43-r1-ret[D,gate]" ++ ("#side" ++ toString s'.val) ++
          Tile.Construction.Frames.Frozen.suffix j' =
          (y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0 := by
        rw [hl, Tile.Construction.Family.GateFibre.inputLabel_eq, hG]
        simp only [String.append_assoc]
      obtain ⟨hyg, rfl, rfl⟩ := tag_parse_frame (by decide) hy s' j' s j0 hl'
      refine ⟨hyg.symm, ?_⟩
      have hm : (r5Inventory.family (.bgateSide s' j')).gen i ∈
          (Tile.Construction.Frames.FrozenBgateSides.family s' j').stock :=
              Tile.Construction.Family.Family.gen_mem_stock _ i
      rw [Tile.Construction.Frames.FrozenBgateSides.stock_family] at hm
      exact Finset.mem_singleton.mp hm
    · exfalso
      rcases hL with hL | hL
      · exact Tile.Construction.Family.CensusA.gates_allows_off _ d _ hl hL
      · exact Tile.Construction.Family.GateFibre3.gates_allows_off _ d _ s j0 hl hL
  | race55 j =>
    right; left
    have hmem : (r5Inventory.family (.race55 j)).gen i ∈
        (Tile.Construction.Frames.Frozen.family j stringFamily).stock := by
      rw [← Tile.Construction.Family.FamNativeCentre.race55_stock_eq]; exact
          Tile.Construction.Family.Family.gen_mem_stock _ i
    obtain ⟨⟨s1, r1⟩, hi0⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
    rw [← hi0] at h ⊢
    change Tile.Construction.Frames.Frozen.tile j (stringFamily.gen (s1, r1)) d = _ at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    obtain ⟨s0, hs0, hlab⟩ := Option.map_eq_some_iff.mp h
    rw [Tile.Construction.Family.FamNativeCentre.stringFamily_face (s1, r1)] at hs0
    obtain ⟨b, -, hspell⟩ := Option.map_eq_some_iff.mp hs0
    have hbl' : Race55Source.baseSpell b ++ ("#side" ++ toString s1.val) ++
        Tile.Construction.Frames.Frozen.suffix j = (y ++ tag s) ++
            Tile.Construction.Frames.Frozen.suffix j0 := by
      rw [← hlab, ← hspell]
      unfold Tile.Construction.Frames.Frozen.label Race55Source.spell
          Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
      rfl
    obtain ⟨-, rfl, rfl⟩ := tag_parse_frame (baseSpell_no_hash b) hy s1 j s j0 hbl'
    exact ⟨r1, rfl⟩
  | ret j =>
    left
    have hm : (r5Inventory.family (.ret j)).gen i ∈ (Tile.Construction.Return.Side.retFamily
        j).stock :=
      Tile.Construction.Family.Family.gen_mem_stock _ i
    rw [Tile.Construction.Return.Side.retFamily, Tile.Construction.Frames.Frozen.stock_family] at hm
    obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp hm
    rw [← hut] at h ⊢
    rcases (Tile.Construction.Return.SourceDecomposition.base_mem_iff u).mp hu with hn | hrep
    · exfalso
      rw [Tile.Construction.Return.SourceDecomposition.native_string_stock] at hn
      obtain ⟨t0, -, rfl⟩ := Finset.mem_image.mp hn
      rw [Tile.Construction.Frames.Frozen.tile_apply] at h
      obtain ⟨w, hw, hwl⟩ := Option.map_eq_some_iff.mp h
      rw [GlueLift.liftTile_apply] at hw
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp hw
      have h8 : (Tile.Construction.Frames.Frozen.label j
          (Tile.Construction.Return.SourceDecomposition.sourceName k)).toList.take 8 =
          (Tile.Construction.Return.RoleData.labelName k).toList.take 8 := by
        show ((Tile.Construction.Return.RoleData.labelName k ++
            Tile.Construction.Frames.Frozen.suffix j).toList).take 8 = _
        rw [String.toList_append, List.take_append_of_le_length
          (Tile.Construction.Seed.RootedNative.labelName_prefix_safe k).2.2.1]
      have hoff := head8_off_frame (L := Tile.Construction.Frames.Frozen.label j
          (Tile.Construction.Return.SourceDecomposition.sourceName k))
        (by rw [h8]; exact labelName_head k)
      rw [hwl] at hoff
      rcases hL with hL | hL
      · exact hoff.1 hL
      · exact hoff.2 s j0 hL
    · have hu' : u ∈ Tile.Construction.Return.SourceDecomposition.repair194.stock := by
        rw [Tile.Construction.Return.SourceDecomposition.repair_mem_iff]
        rcases hrep with ⟨hw, hw'⟩ | hc | hd
        · exact Or.inl ⟨hw, hw'⟩
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hd)
      obtain ⟨i0, hi0, h199, rfl⟩ := repair_cases u hu'
      rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, Option.map_map] at h
      obtain ⟨k, -, hkl⟩ := Option.map_eq_some_iff.mp h
      have hkl' : stripped k ++ ("#side" ++ toString (0 : Fin 4).val) ++
          Tile.Construction.Frames.Frozen.suffix j =
          (y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0 := by
        rw [← hkl]
        simp only [Function.comp_apply]
        unfold Tile.Construction.Frames.Frozen.label
        rw [repairName_eq, show ("#side0" : String) = "#side" ++ toString (0 : Fin 4).val from
          by decide]
      obtain ⟨-, hs0, hj⟩ := tag_parse_frame (stripped_no_hash k) hy 0 j s j0 hkl'
      subst hs0
      subst hj
      refine ⟨i0, hi0, h199, ?_⟩
      simp [fN, Tile.Construction.Return.RetNativeJ.sideImg]
  | retSide s3 j =>
    left
    have hm : (r5Inventory.family (.retSide s3 j)).gen i ∈
        (Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId s3)
            j).stock :=
      Tile.Construction.Family.Family.gen_mem_stock _ i
    obtain ⟨u, hu, hut⟩ := (Tile.Construction.Return.Side.sideFamily_mem_iff _ j _).mp hm
    rw [← hut] at h ⊢
    obtain ⟨i0, hi0, h199, rfl⟩ := repair_cases u hu
    have hne : Tile.Construction.Return.Side.sideOfId s3 ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      simp [Tile.Construction.Return.Side.sideOfId] at this
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    change ((GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt i0.val)
      ((Tile.Construction.Family.FrameAction.dirPerm (rhoPow
          (Tile.Construction.Return.Side.sideOfId s3).val)).symm
        ((Tile.Construction.Family.FrameAction.dirPerm (rhoPow j.val)).symm d))).map
        (Tile.Construction.Return.Side.sideLabel (Tile.Construction.Return.Side.sideOfId s3))).map
        (Tile.Construction.Frames.Frozen.label j) = some _ at h
    rw [GlueLift.liftTile_apply, Option.map_map, Option.map_map] at h
    obtain ⟨k, -, hkl⟩ := Option.map_eq_some_iff.mp h
    have hkl' : stripped k ++ ("#side" ++ toString (Tile.Construction.Return.Side.sideOfId
        s3).val) ++
        Tile.Construction.Frames.Frozen.suffix j = (y ++ tag s) ++
            Tile.Construction.Frames.Frozen.suffix j0 := by
      rw [← hkl]
      simp only [Function.comp_apply]
      unfold Tile.Construction.Frames.Frozen.label
      have hsn : Tile.Construction.Return.Side.sideLabel (Tile.Construction.Return.Side.sideOfId s3)
          (Tile.Construction.Return.SourceDecomposition.repairName k) =
            stripped k ++ tag (Tile.Construction.Return.Side.sideOfId s3) := by
        rw [← sideName_repairName]
        simp [sideName, hne]
      rw [hsn]
      rfl
    obtain ⟨-, hs0, hj⟩ := tag_parse_frame (stripped_no_hash k) hy _ j s j0 hkl'
    subst hs0
    subst hj
    refine ⟨i0, hi0, h199, ?_⟩
    simp [fN, Tile.Construction.Return.RetNativeJ.sideImg, hne]

/-! ## 3. The RET stock's own certificates -/

open Tile.Construction.Return.Generated (tileSet portFiber receivers) in
theorem mem_portFiber (d : Direction 3) (p : GluePort Label)
    (t : Tile.Construction.Return.Generated.PhysicalTile) :
    t ∈ Tile.Construction.Return.Generated.portFiber (d, p) ↔
      t ∈ Tile.Construction.Return.Generated.tileSet ∧ t d = p := by
  have h := Finset.ext_iff.mp (Tile.Construction.Return.Generated.portDirectionEntries_eq d)
      ((d, p), t)
  rw [Tile.Construction.Return.Generated.mem_indexedDirectionEntries,
    Tile.Construction.Return.Generated.mem_expectedDirectionEntries] at h
  exact h

theorem mem_receivers (cur t : Tile.Construction.Return.Generated.PhysicalTile)
    (out : Direction 3) :
    t ∈ Tile.Construction.Return.Generated.receivers cur out ↔
      ∃ l, cur out = some l ∧ t ∈ Tile.Construction.Return.Generated.tileSet ∧ t out.opposite =
          some l := by
  unfold Tile.Construction.Return.Generated.receivers
  rcases h : cur out with _ | l
  · simp
  · rw [mem_portFiber]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨l, rfl, h1, h2⟩
    · rintro ⟨l', hl', h1, h2⟩
      cases hl'
      exact ⟨h1, h2⟩

/-- The one receiver-index lookup: rows with the climb (label `0`) on `zm`. -/
theorem zm_climb_bucket :
    indexBucket (Tile.Construction.Return.Generated.directionRows
        Tile.Construction.Return.Generated.zm) 1 =
      #[1] := by
  decide +kernel

theorem zm_climb_rows (t : Tile.Construction.Return.Generated.PhysicalTile)
    (ht : t ∈ Tile.Construction.Return.Generated.tileSet)
    (hz : t Tile.Construction.Return.Generated.zm = some (0 : Label)) : t = inventoryTileAt 1 := by
  have hm := (mem_portFiber _ _ t).mpr ⟨ht, hz⟩
  change t ∈ ((indexBucket
    (Tile.Construction.Return.Generated.directionRows Tile.Construction.Return.Generated.zm)
        1).toList.map
      inventoryTileAt).toFinset at hm
  rw [zm_climb_bucket] at hm
  simpa using hm

/-- Consecutive moves of a checked route are local steps. -/
theorem routeOK_step {S : System 3 Label} {idx : PortIndex 3 Label} :
    ∀ (l : List (Position 3 × Tile.Construction.Return.Generated.PhysicalTile))
      (occ : Finset (Position 3)) (n : ℕ) (hn : n + 1 < l.length),
      RouteOK S idx occ l →
        ∃ occ' out, LocalStepOK S idx occ' ⟨l[n], out, l[n + 1]⟩
  | [], _, n, hn, _ => absurd hn (by simp)
  | [_], _, n, hn, _ => absurd hn (by simp)
  | a :: b :: rest, occ, 0, _, h => ⟨occ, h.1⟩
  | a :: b :: rest, occ, n + 1, hn, h =>
    routeOK_step (b :: rest) (insert a.1 occ) n (by simpa using hn) h.2

/-- The checked winner-return route, from RET_START to the first A fork exit. -/
abbrev retRoute : List Entry :=
  startT ++ Tile.Construction.Return.Generated.ainFork ++
      [Tile.Construction.Return.WinnerReturnForced.aExit false]

theorem retRoute_ok :
    RouteOK Tile.Construction.Return.RetNativeJ.refRet Tile.Construction.Return.Generated.portIndex
      (([Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.WinnerReturnForced.aReader false].map
        Tile.Construction.Return.Generated.cellPos).toFinset)
      (retRoute.map Tile.Construction.Return.Generated.decodeEntry) :=
  Tile.Construction.Return.Generated.rawRouteCheck_sound _ rfl _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_start false)

/-- A route step: the receivers of the current tile on its exit face are the next tile. -/
theorem retRoute_receivers (n : ℕ) (hn : n + 1 < retRoute.length) :
    ∃ out, Tile.Construction.Return.Generated.receivers
        (Tile.Construction.Return.Generated.decodeEntry (retRoute[n]'(by omega))).2 out =
      {(Tile.Construction.Return.Generated.decodeEntry (retRoute[n + 1]'hn)).2} := by
  obtain ⟨occ, out, hstep⟩ := routeOK_step _ _ n (by simpa using hn) retRoute_ok
  refine ⟨out, ?_⟩
  rw [Tile.Construction.Return.Generated.receivers_eq Tile.Construction.Return.RetNativeJ.refRet
      rfl]
  have h := hstep.2.2.1
  rw [List.getElem_map, List.getElem_map] at h
  exact h

/-! ## 4. The RET_START, seam and AIN0 receivers in the RET stock -/

theorem retRoute_length : retRoute.length = 103 := by
  simp only
      [retRoute, List.length_append, Tile.Construction.Return.WinnerReturnForced.length_startT,
    Tile.Construction.Return.WinnerReturnForced.template_lengths.1, List.length_singleton]

theorem retRoute_start (k : ℕ) (hk : k < 92) :
    retRoute[k]'(by rw [retRoute_length]; omega) =
      startT[k]'(by rw [startT_length]; exact hk) := by
  simp only [retRoute, List.append_assoc]
  rw [List.getElem_append_left]

theorem retRoute_92 : (retRoute[92]'(by rw [retRoute_length]; omega)).row = 199 := by decide

theorem retRoute_93 : (retRoute[93]'(by rw [retRoute_length]; omega)).row = 150 := by decide

theorem decode_row (e : Entry) : (Tile.Construction.Return.Generated.decodeEntry e).2 =
    inventoryTileAt e.row :=
  rfl

theorem code_inj {b b' : BaseLabel} (hb : RetKind b) (hb' : RetKind b') (hout : IsOut b)
    (h : code b' = code b) : b' = b := by
  have hs := congrArg stripped h
  rw [stripped_code hb', stripped_code hb] at hs
  exact baseSpell_inj_out hout hs

theorem isOut_of_retKind {b : BaseLabel} (hb : RetKind b) : IsOut b := by
  rcases hb with rfl | ⟨k, rfl⟩ | rfl | rfl | rfl <;> trivial

/-- The face of a RET_START row. -/
theorem startRow_face (k : Fin 92) (e : Direction 3) :
    inventoryTileAt (startRow k) e = (nativeTile (.start k) e).map code :=
  start_faces k e

/-- A receiver on a face of a coded typed RACE55 row: the face carries a RACE55 port. -/
theorem coded_port {r r' : Role} {row row' : ℕ} {out : Direction 3}
    (hrow : ∀ e, inventoryTileAt row e = (nativeTile r e).map code)
    (hrow' : ∀ e, inventoryTileAt row' e = (nativeTile r' e).map code)
    (hkind : ∀ e b, nativeTile r e = some b → RetKind b)
    (hkind' : ∀ e b, nativeTile r' e = some b → RetKind b)
    (hmem : inventoryTileAt row' ∈ Tile.Construction.Return.Generated.receivers
        (inventoryTileAt row) out) :
    ∃ b, nativeTile r out = some b ∧ nativeTile r' out.opposite = some b := by
  obtain ⟨l, hl, -, hl'⟩ := (mem_receivers _ _ _).mp hmem
  rw [hrow] at hl
  rw [hrow'] at hl'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨b', hb', hbb⟩ := Option.map_eq_some_iff.mp hl'
  have hbk := hkind _ _ hb
  have := code_inj hbk (hkind' _ _ hb') (isOut_of_retKind hbk) hbb
  subst this
  exact ⟨b', hb, hb'⟩

theorem sInLabel_succ_ne (k : ℕ) (hk : k < 91) :
    sInLabel ⟨k + 1, by omega⟩ ≠ sInLabel ⟨k, by omega⟩ ∧
      sOutLabel ⟨k + 1, by omega⟩ ≠ sInLabel ⟨k, by omega⟩ := by
  unfold sInLabel sOutLabel
  constructor <;> split_ifs <;> simp_all [Fin.ext_iff, Fin.val_mk] <;> omega

/-- **The RET_START receiver**: in the RET stock, row `start k` sends its exit face `sOut k`
to row `start (k+1)` and nothing else. -/
theorem start_receivers (k : ℕ) (hk : k < 91) :
    Tile.Construction.Return.Generated.receivers (inventoryTileAt (startRow ⟨k, by omega⟩))
        (sOut ⟨k, by omega⟩) = {inventoryTileAt (startRow ⟨k + 1, by omega⟩)} := by
  obtain ⟨out, hout⟩ := retRoute_receivers k (by rw [retRoute_length]; omega)
  rw [decode_row, decode_row, retRoute_start k (by omega), retRoute_start (k + 1) (by omega),
    ← startRow_eq ⟨k, by omega⟩, ← startRow_eq ⟨k + 1, by omega⟩] at hout
  suffices hd : out = sOut ⟨k, by omega⟩ by rw [← hd]; exact hout
  have hmem : inventoryTileAt (startRow ⟨k + 1, by omega⟩) ∈
      Tile.Construction.Return.Generated.receivers (inventoryTileAt (startRow ⟨k, by omega⟩))
          out := by
    rw [hout]; exact Finset.mem_singleton_self _
  obtain ⟨b, hb, hb'⟩ := coded_port (startRow_face _) (startRow_face _)
    (retKind_start _) (retKind_start _) hmem
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp hb
  cases hp with
  | startOut => rfl
  | startIn =>
    exfalso
    obtain ⟨h1, h2⟩ := sInLabel_succ_ne k hk
    simp only [Race55Source.nativeTile, Race55Source.serial] at hb'
    split_ifs at hb' <;>
      first | exact h1 (Option.some.inj hb') | exact h2 (Option.some.inj hb') | cases hb'

theorem retKind_ain0 (e : Direction 3) (b : BaseLabel) (h : nativeTile .ain0 e = some b) :
    RetKind b := by
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | ainIn => exact Or.inr (Or.inr (Or.inl rfl))
  | ainOut => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- **The AIN seam receiver**: row `start 91` sends `A` on `sOut 91` to the AIN row `199`. -/
theorem seam_receivers :
    Tile.Construction.Return.Generated.receivers (inventoryTileAt (startRow ⟨91, by omega⟩))
        (sOut ⟨91, by omega⟩) = {inventoryTileAt 199} := by
  obtain ⟨out, hout⟩ := retRoute_receivers 91 (by rw [retRoute_length]; omega)
  rw [decode_row, decode_row, retRoute_start 91 (by omega), retRoute_92,
    ← startRow_eq ⟨91, by omega⟩] at hout
  suffices hd : out = sOut ⟨91, by omega⟩ by rw [← hd]; exact hout
  have hmem : inventoryTileAt 199 ∈
      Tile.Construction.Return.Generated.receivers (inventoryTileAt (startRow ⟨91, by omega⟩))
          out := by
    rw [hout]; exact Finset.mem_singleton_self _
  obtain ⟨b, hb, hb'⟩ := coded_port (startRow_face _) ain0_faces
    (retKind_start _) retKind_ain0 hmem
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp hb
  cases hp with
  | startOut => rfl
  | startIn =>
    exfalso
    have hq := (Race55Source.nativeTile_some_iff _ _ _).mp hb'
    generalize hl : sInLabel ⟨91, by omega⟩ = l at hq
    cases hq <;> (unfold sInLabel at hl; split at hl <;> cases hl)

set_option linter.constructorNameAsVariable false in
theorem seam_mem {t : Tile.Construction.Return.Generated.PhysicalTile}
    (h : t ∈ Tile.Construction.Return.Generated.receivers
        (inventoryTileAt (startRow ⟨91, by omega⟩))
      (sOut ⟨91, by omega⟩)) : t = inventoryTileAt 199 := by
  rw [seam_receivers] at h
  exact Finset.mem_singleton.mp h

/-- The repaired RET row `150` does not carry the A entry code on `xm`. -/
theorem row150_xm : inventoryTileAt 150 Race55Source.xm ≠ some (code .aEntry) := by
  decide +kernel

/-- **The AIN0 receiver**: the AIN row `199` sends `B_0` on `xm` to the repaired row `150`. -/
theorem ain0_receivers :
    Tile.Construction.Return.Generated.receivers (inventoryTileAt 199) Race55Source.xm =
      {inventoryTileAt 150} := by
  obtain ⟨out, hout⟩ := retRoute_receivers 92 (by rw [retRoute_length]; omega)
  rw [decode_row, decode_row, retRoute_92, retRoute_93] at hout
  suffices hd : out = Race55Source.xm by rw [← hd]; exact hout
  have hmem : inventoryTileAt 150 ∈
      Tile.Construction.Return.Generated.receivers (inventoryTileAt 199) out := by
    rw [hout]; exact Finset.mem_singleton_self _
  obtain ⟨l, hl, -, hl'⟩ := (mem_receivers _ _ _).mp hmem
  rw [ain0_faces] at hl
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp hb
  cases hp with
  | ainOut => rfl
  | ainIn => exact absurd hl' row150_xm

/-! ## 5. Reading a RET face and a RACE55 face back -/

theorem ret_face (j s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile)
    (e : Direction 3)
    {b : BaseLabel} (hb : RetKind b)
    (h : fN j s t (theta j s e) = some (raceLabel j s b)) : t e = some (code b) := by
  rw [← rotD_eq_theta, Tile.Construction.Return.RetNativeJ.fN_face] at h
  obtain ⟨g, hg, hgl⟩ := Option.map_eq_some_iff.mp h
  rw [sideName_repairName, target_eq] at hgl
  unfold Tile.Construction.Frames.Frozen.label at hgl
  obtain ⟨hs, -, -⟩ := tag_parse_frame (stripped_no_hash g) (baseSpell_no_hash b) s j s j hgl
  rw [← stripped_code hb] at hs
  rw [hg, stripped_injective hs]

theorem race_port (j s : Fin 4) (r : Role) (e : Direction 3) {b : BaseLabel} (hb : IsOut b)
    (h : raceTile j s r (theta j s e) = some (raceLabel j s b)) : Race55Source.Port r e b := by
  rw [raceTile_theta] at h
  obtain ⟨b', hb', hl⟩ := Option.map_eq_some_iff.mp h
  rw [target_eq, target_eq] at hl
  obtain ⟨hs, -, -⟩ := tag_parse_frame (baseSpell_no_hash b') (baseSpell_no_hash b) s j s j hl
  rw [baseSpell_inj_out hb hs] at hb'
  exact (Race55Source.nativeTile_some_iff _ _ _).mp hb'

theorem opposite_ne : ∀ d : Direction 3, d.opposite ≠ d := by decide

theorem startRow_mem (k : Fin 92) : startRow k ∈ startT.map Entry.row :=
  List.mem_map.mpr ⟨_, List.getElem_mem _, (startRow_eq k).symm⟩

theorem row_mem (i : Fin 305) : inventoryTileAt i.val ∈
    Tile.Construction.Return.Generated.tileSet :=
  Tile.Construction.Return.Generated.inventoryTileAt_mem _ i.isLt

theorem startRow_zero : startRow ⟨0, by omega⟩ = 1 := by decide

/-! ## 6. The four RET-facing receiver fibres of RACE55 (U0) -/

attribute [local irreducible] Tile.Construction.Return.Generated.inventoryTileAt startRow

theorem climb_U0 (j s : Fin 4) :
    r5Inventory.fibre (theta j s Race55Source.zp.opposite) (some (raceLabel j s .climb)) ⊆
      {raceTile j s (.start ⟨0, by omega⟩)} := by
  intro t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Finset.mem_singleton]
  have h := ht2
  rw [target_eq] at h
  rcases owner_cases_frame t ht1 _ _ s j (baseSpell_no_hash _) (Or.inr baseSpell_climb) h with
    ⟨i, hi, -, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, -⟩
  · exfalso
    have hc := ret_face j s _ _ (Or.inl rfl) ht2
    have hz : Race55Source.zp.opposite = Tile.Construction.Return.Generated.zm := by decide
    rw [hz] at hc
    have h1 := inventoryTileAt_inj i.isLt (by decide) (zm_climb_rows _ (row_mem i) hc)
    apply repair_not_start i hi
    rw [h1, ← startRow_zero]
    exact startRow_mem _
  · have hp := race_port j s r _ (b := .climb) trivial ht2
    generalize he : Race55Source.zp.opposite = e at hp
    generalize hbl : BaseLabel.climb = b at hp
    cases hp with
    | startIn k =>
      unfold sInLabel at hbl
      split at hbl
      · rename_i h0
        congr 2
        exact Fin.ext h0
      · cases hbl
    | _ =>
      (try unfold Race55Source.aInLabel at hbl) <;> (try unfold Race55Source.aOutLabel at hbl) <;>
        (try unfold sInLabel at hbl) <;> (try unfold sOutLabel at hbl) <;> (try split at hbl) <;> first | (cases hbl; done) | exact absurd he (by decide)
  · exact absurd hg (by rw [baseSpell_climb]; decide)

theorem startEdge_U0 (j s : Fin 4) (k : ℕ) (hk : k < 91) :
    r5Inventory.fibre (theta j s (sOut ⟨k, by omega⟩).opposite)
        (some (raceLabel j s (.startEdge ⟨k, hk⟩))) ⊆
      {raceTile j s (.start ⟨k + 1, by omega⟩)} := by
  intro t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Finset.mem_singleton]
  have h := ht2
  rw [target_eq] at h
  have hR : RetNs (Race55Source.baseSpell (.startEdge ⟨k, hk⟩)) := by
    rw [baseSpell_startEdge]
    exact (show RetNs "c43-r1-ret[('start',)," by decide).append _
  rcases owner_cases_frame t ht1 _ _ s j (baseSpell_no_hash _) (Or.inl hR) h with
    ⟨i, hi, -, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, -⟩
  · exfalso
    have hc := ret_face j s _ _ (Or.inr (Or.inl ⟨_, rfl⟩)) ht2
    have hcur : inventoryTileAt (startRow ⟨k, by omega⟩) (sOut ⟨k, by omega⟩) =
        some (code (.startEdge ⟨k, hk⟩)) := by
      rw [startRow_face, (Race55Source.nativeTile_some_iff _ _ _).mpr (.startOut _)]
      unfold sOutLabel
      rw [dif_neg (by simp only [Fin.val_mk]; omega)]
      rfl
    have hm := (mem_receivers _ _ _).mpr ⟨_, hcur, row_mem i, hc⟩
    rw [start_receivers k hk, Finset.mem_singleton] at hm
    have h1 := inventoryTileAt_inj i.isLt (startRow_lt _) hm
    apply repair_not_start i hi
    rw [h1]
    exact startRow_mem _
  · have hp := race_port j s r _ (b := .startEdge ⟨k, hk⟩) trivial ht2
    generalize he : (sOut ⟨k, by omega⟩).opposite = e at hp
    generalize hbl : BaseLabel.startEdge ⟨k, hk⟩ = b at hp
    cases hp with
    | startIn k' =>
      unfold sInLabel at hbl
      split at hbl
      · cases hbl
      · rename_i h0
        simp only [BaseLabel.startEdge.injEq, Fin.ext_iff, Fin.val_mk] at hbl
        congr 2
        exact Fin.ext (by simp only [Fin.val_mk]; omega)
    | startOut k' =>
      exfalso
      unfold sOutLabel at hbl
      split at hbl
      · cases hbl
      · simp only [BaseLabel.startEdge.injEq, Fin.ext_iff, Fin.val_mk] at hbl
        have hk' : k' = ⟨k, by omega⟩ := Fin.ext hbl.symm
        rw [hk'] at he
        exact opposite_ne _ he
    | _ =>
      (try unfold Race55Source.aInLabel at hbl) <;> (try unfold Race55Source.aOutLabel at hbl) <;>
        (try unfold sInLabel at hbl) <;> (try unfold sOutLabel at hbl) <;> (try split at hbl) <;> first | (cases hbl; done) | exact absurd he (by decide)
  · exfalso
    apply ne_of_take (Q := "c43-r1-ret[D,gate]") (rb := "") (baseSpell_startEdge ⟨k, hk⟩)
      (by rw [String.append_empty]) 12 (by decide) (by decide) (by decide)
    exact hg

theorem aEntry_U0 (j s : Fin 4) :
    r5Inventory.fibre (theta j s (sOut ⟨91, by omega⟩).opposite)
        (some (raceLabel j s .aEntry)) ⊆ {raceTile j s .ain0} := by
  intro t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Finset.mem_singleton]
  have h := ht2
  rw [target_eq] at h
  have hR : RetNs (Race55Source.baseSpell .aEntry) := by rw [baseSpell_aEntry]; decide
  rcases owner_cases_frame t ht1 _ _ s j (baseSpell_no_hash _) (Or.inl hR) h with
    ⟨i, hi, h199, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, -⟩
  · exfalso
    have hc := ret_face j s _ _ (Or.inr (Or.inr (Or.inl rfl))) ht2
    have hcur : inventoryTileAt (startRow ⟨91, by omega⟩) (sOut ⟨91, by omega⟩) =
        some (code .aEntry) := by
      rw [startRow_face, (Race55Source.nativeTile_some_iff _ _ _).mpr (.startOut _)]
      rfl
    have hm := (mem_receivers (inventoryTileAt (startRow ⟨91, by omega⟩)) (inventoryTileAt i.val)
      (sOut ⟨91, by omega⟩)).mpr ⟨code .aEntry, hcur, row_mem i, hc⟩
    exact h199 (inventoryTileAt_inj i.isLt (by decide) (seam_mem hm))
  · have hp := race_port j s r _ (b := .aEntry) trivial ht2
    generalize he : (sOut ⟨91, by omega⟩).opposite = e at hp
    generalize hbl : BaseLabel.aEntry = b at hp
    cases hp with
    | ainIn => rfl
    | startOut k' =>
      exfalso
      unfold sOutLabel at hbl
      split at hbl
      · rename_i h0
        have hk' : k' = ⟨91, by omega⟩ := Fin.ext h0
        rw [hk'] at he
        exact opposite_ne _ he
      · cases hbl
    | _ =>
      (try unfold Race55Source.aInLabel at hbl) <;> (try unfold Race55Source.aOutLabel at hbl) <;>
        (try unfold sInLabel at hbl) <;> (try unfold sOutLabel at hbl) <;> (try split at hbl) <;> first | (cases hbl; done) | exact absurd he (by decide)
  · exact absurd hg (by rw [baseSpell_aEntry]; decide)

/-- **The B_0 receiver fibre**: the repaired RET row `150` of the same side and frame. -/
theorem ainEdge0_U0 (j s : Fin 4) :
    r5Inventory.fibre (theta j s Race55Source.xm.opposite) (some (raceLabel j s .ainEdge0)) ⊆
      {fN j s (inventoryTileAt 150)} := by
  intro t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Finset.mem_singleton]
  have h := ht2
  rw [target_eq] at h
  have hR : RetNs (Race55Source.baseSpell .ainEdge0) := by rw [baseSpell_ainEdge0]; decide
  rcases owner_cases_frame t ht1 _ _ s j (baseSpell_no_hash _) (Or.inl hR) h with
    ⟨i, -, -, rfl⟩ | ⟨r, rfl⟩ | ⟨hg, -⟩
  · have hc := ret_face j s _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ht2
    have hcur : inventoryTileAt 199 Race55Source.xm = some (code .ainEdge0) := by
      rw [ain0_faces, (Race55Source.nativeTile_some_iff _ _ _).mpr .ainOut]
      rfl
    have hm := (mem_receivers (inventoryTileAt 199) (inventoryTileAt i.val)
      Race55Source.xm).mpr ⟨code .ainEdge0, hcur, row_mem i, hc⟩
    rw [ain0_receivers, Finset.mem_singleton] at hm
    rw [hm]
  · exfalso
    have hp := race_port j s r _ (b := .ainEdge0) trivial ht2
    generalize he : Race55Source.xm.opposite = e at hp
    generalize hbl : BaseLabel.ainEdge0 = b at hp
    cases hp with
    | ainOut => exact absurd he (by decide)
    | _ =>
      (try unfold Race55Source.aInLabel at hbl) <;> (try unfold Race55Source.aOutLabel at hbl) <;>
        (try unfold sInLabel at hbl) <;> (try unfold sOutLabel at hbl) <;> (try split at hbl) <;> first | (cases hbl; done) | exact absurd he (by decide)
  · exact absurd hg (by rw [baseSpell_ainEdge0]; decide)

/-! ## 7. The same fibres in U* -/

theorem climb_star (j s : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (theta j s Race55Source.zp.opposite)
        (some (raceLabel j s .climb)) ⊆ {raceTile j s (.start ⟨0, by omega⟩)} :=
  (star_fibre_subset_U0_race _ j s .climb trivial).trans (climb_U0 j s)

theorem startEdge_star (j s : Fin 4) (k : ℕ) (hk : k < 91) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (theta j s (sOut ⟨k, by omega⟩).opposite)
        (some (raceLabel j s (.startEdge ⟨k, hk⟩))) ⊆
      {raceTile j s (.start ⟨k + 1, by omega⟩)} :=
  (star_fibre_subset_U0_race _ j s (.startEdge ⟨k, hk⟩) trivial).trans (startEdge_U0 j s k hk)

theorem aEntry_star (j s : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (theta j s (sOut ⟨91, by omega⟩).opposite)
        (some (raceLabel j s .aEntry)) ⊆ {raceTile j s .ain0} :=
  (star_fibre_subset_U0_race _ j s .aEntry trivial).trans (aEntry_U0 j s)

theorem ainEdge0_star (j s : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (theta j s Race55Source.xm.opposite)
        (some (raceLabel j s .ainEdge0)) ⊆ {fN j s (inventoryTileAt 150)} :=
  (star_fibre_subset_U0_race _ j s .ainEdge0 trivial).trans (ainEdge0_U0 j s)

end Tile.Construction.Race.RetFibre

#print axioms Tile.Construction.Race.RetFibre.owner_cases_frame
#print axioms Tile.Construction.Race.RetFibre.zm_climb_rows
#print axioms Tile.Construction.Race.RetFibre.start_receivers
#print axioms Tile.Construction.Race.RetFibre.seam_receivers
#print axioms Tile.Construction.Race.RetFibre.ain0_receivers
#print axioms Tile.Construction.Race.RetFibre.climb_star
#print axioms Tile.Construction.Race.RetFibre.startEdge_star
#print axioms Tile.Construction.Race.RetFibre.aEntry_star
#print axioms Tile.Construction.Race.RetFibre.ainEdge0_star
