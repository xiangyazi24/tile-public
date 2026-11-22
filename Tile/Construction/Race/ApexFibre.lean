/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Race.Labels
import Tile.Construction.Family.CodebookPremisesProved
import Tile.Construction.Family.TipFibre

/-!
# RACE55 bridge edges and centre port: whole-U* receiver fibres, every frame and side

`Tile.Construction.Race.ApexEdgeFibre.apexEdgeFibre_native` is the bridge-edge receiver census at
outer frame `2`. Its per-family exclusions (`*_edgeFree`) are stated for an arbitrary label with the
edge stem `c43-r1-edge[R5-apex39,`, so only the RACE55 pin depends on the frame.  This file
re-proves the pin at an arbitrary outer frame `j` (`race55_edge_pins_frame`) and assembles

* `apexEdge_U0`: in U0, the only tile carrying `raceLabel j s (apexEdge p k)` on the face
  `(theta j s (aOut k)).opposite` is `raceTile j s (apex p (k+1))`;
* `apexEdge_star`, `centre_star`: the same in the repaired stock U*
  (`Tile.Construction.Race.Labels.star_fibre_subset_U0_race`), and for the centre port
  (`Tile.Construction.Family.FamNativeCentre.tipFibre_native_all`, every frame): the claim of the
  same side and frame.

The Q6E and CBP codebook inputs are the proved `Tile.Construction.Family.CodebookPremisesProved`
facts.  No stock, codebook or table is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.ApexFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile aIn aOut aInLabel aOutLabel
    parityName)
open Tile.Construction.Family.FamNativeCentre
open Tile.Construction.Race.Labels

/-! ## The edge label at an arbitrary frame -/

theorem raceEdge_split (j s : Fin 4) (par : Bool) (k : Fin 54) :
    raceLabel j s (.apexEdge par k) =
      edgeStem ++ (parityName par ++ ("," ++ (toString k.val ++ ("]" ++
        ("#side" ++ (toString s.val ++ Tile.Construction.Frames.Frozen.suffix j)))))) := by
  rw [raceLabel_eq', baseSpell_apexEdge]
  simp only [String.append_assoc]

theorem raceEdge_stem (j s : Fin 4) (par : Bool) (k : Fin 54) :
    ∃ tail, raceLabel j s (.apexEdge par k) = edgeStem ++ tail :=
  ⟨_, raceEdge_split j s par k⟩

/-- **Pinning parity, index, side and frame** from a spelled bridge edge, any frame. -/
theorem apexEdge_pin_frame {s i1 j j' : Fin 4} {par p' : Bool} {k k' : Fin 54}
    (heq : Race55Source.baseSpell (.apexEdge p' k') ++ "#side" ++ toString i1.val ++
      Tile.Construction.Frames.Frozen.suffix j' = raceLabel j s (.apexEdge par k)) :
    p' = par ∧ k' = k ∧ i1 = s ∧ j' = j := by
  rw [raceEdge_split, baseSpell_apexEdge] at heq
  simp only [String.append_assoc] at heq
  rw [String.append_right_inj] at heq
  have hp : p' = par := by
    cases p' <;> cases par
    · rfl
    · exfalso
      have := congrArg (fun x : String => x.toList.head?) heq
      simp [parityName] at this
    · exfalso
      have := congrArg (fun x : String => x.toList.head?) heq
      simp [parityName] at this
    · rfl
  subst hp
  rw [String.append_right_inj, String.append_right_inj] at heq
  have heq' : ("" : String) ++ (toString k'.val ++ ("]" ++ ("#side" ++
      (toString i1.val ++ Tile.Construction.Frames.Frozen.suffix j')))) =
      "" ++ (toString k.val ++ ("]" ++ ("#side" ++ (toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j)))) := by
    simpa only [String.empty_append] using heq
  obtain ⟨hk', hrest⟩ := Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string heq'
  rw [String.append_right_inj] at hrest
  obtain ⟨his, hj⟩ := sideFrame_eq_of_append i1 s j' j hrest
  exact ⟨rfl, Fin.ext hk', his, hj⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The RACE55 pin, any outer frame**: a RACE55 face carrying the bridge-edge label of
`apex k` (side `s`, frame `j`) on the face meeting its output is `apex (k+1)` of the same side
and frame. -/
theorem race55_edge_pins_frame {j s j' : Fin 4} {par : Bool} {k : ℕ} (hk : k + 1 < 55) {i}
    (h : (r5Inventory.family (.race55 j')).gen i (theta j s (aOut ⟨k, by omega⟩)).opposite =
      some (raceLabel j s (.apexEdge par ⟨k, by omega⟩))) :
    (r5Inventory.family (.race55 j')).gen i = raceTile j s (.apex par ⟨k + 1, hk⟩) := by
  have hmem : (r5Inventory.family (.race55 j')).gen i ∈
      (Tile.Construction.Frames.Frozen.family j' Race55Source.stringFamily).stock := by
    rw [← race55_stock_eq]; exact Tile.Construction.Family.Family.gen_mem_stock _ i
  obtain ⟨i0, hi0⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
  rw [← hi0] at h ⊢
  change Tile.Construction.Frames.Frozen.tile j' (Race55Source.stringFamily.gen i0) _ = _ at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s0, hs0, hlab⟩ := Option.map_eq_some_iff.mp h
  rw [stringFamily_face i0] at hs0
  obtain ⟨bLabel, hb, hspell⟩ := Option.map_eq_some_iff.mp hs0
  have heq : Race55Source.baseSpell bLabel ++ "#side" ++ toString i0.1.val ++
      Tile.Construction.Frames.Frozen.suffix j' = raceLabel j s (.apexEdge par ⟨k, by omega⟩) := by
    rw [← race55_label_eq j' (i0.1, bLabel), hspell, hlab]
  obtain ⟨p', k', rfl⟩ := race55_bLabel_edge (raceEdge_stem j s par ⟨k, by omega⟩) heq
  obtain ⟨hp, hkk, his, hjf⟩ := apexEdge_pin_frame heq
  subst hp
  subst hkk
  have hlocal : (Race55Source.rot i0.1).symm ((Race55Source.rot j').symm
      (theta j s (aOut ⟨k, by omega⟩)).opposite) = (aOut ⟨k, by omega⟩).opposite := by
    rw [his, hjf, ← theta_opposite]
    unfold theta
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hlocal] at hb
  have hr := port_pin hk hb
  have hi0eq : i0 = (s, .apex _ ⟨k + 1, hk⟩) := Prod.ext his hr
  show Tile.Construction.Frames.Frozen.tile j' (Race55Source.stringFamily.gen i0) = _
  rw [hi0eq, hjf]
  rfl

theorem edge_face_ne_up : ∀ (j s : Fin 4) (k : Fin 55),
    (theta j s (aOut k)).opposite ≠ Tile.Construction.Seed.Closure.up := by
  intro j s k
  unfold aOut
  split_ifs <;> revert j s <;> decide

/-! ## Assembly in U0 -/

set_option linter.constructorNameAsVariable false in
/-- **The bridge-edge receiver fibre in U0, every frame, side, parity and edge.** -/
theorem apexEdge_U0 (j s : Fin 4) (par : Bool) (k : ℕ) (hk : k + 1 < 55) :
    r5Inventory.fibre (theta j s (aOut ⟨k, by omega⟩)).opposite
        (some (raceLabel j s (.apexEdge par ⟨k, by omega⟩))) ⊆
      {raceTile j s (.apex par ⟨k + 1, hk⟩)} := by
  intro t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Tile.Construction.Family.Inventory.mem_stock_iff_gen] at ht1
  obtain ⟨f, i, hi⟩ := ht1
  rw [← hi] at ht2
  rw [Finset.mem_singleton, ← hi]
  have hL := raceEdge_stem j s par ⟨k, by omega⟩
  have hd := edge_face_ne_up j s ⟨k, by omega⟩
  have hq6e := Tile.Construction.Family.CodebookPremisesProved.q6eCodebookEdgeFree
  have hcb := Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
  cases f with
  | bgate j0 => exact absurd ht2 (bgate_edgeFree (hL := hL) j0)
  | bgateSide side outer => exact absurd ht2 (bgateSide_edgeFree (hL := hL) side outer)
  | cbp side => exact absurd ht2 (cbp_edgeFree (hL := hL) hcb side)
  | cdprime j0 => exact absurd ht2 (cdprime_edgeFree (hL := hL) j0)
  | drp j0 => exact absurd ht2 (drp_edgeFree (hL := hL) j0 hd)
  | f j0 => exact absurd ht2 (fEdgeFree_proof j0 i _ _ hL)
  | fan side => exact absurd ht2 (fan_edgeFree (hL := hL) side)
  | fup side => exact absurd ht2 (fup_edgeFree (hL := hL) side)
  | leg j0 => exact absurd ht2 (leg_edgeFree (hL := hL) j0)
  | originGate j0 => exact absurd ht2 (originGate_edgeFree (hL := hL) j0)
  | originProbeRace j0 => exact absurd ht2 (originProbeRace_edgeFree (hL := hL) j0)
  | originRetCd j0 => exact absurd ht2 (originRetCd_edgeFree (hL := hL) j0)
  | originSeal j0 => exact absurd ht2 (originSeal_edgeFree (hL := hL) j0)
  | q6d j0 => exact absurd ht2 (q6d_edgeFree (hL := hL) j0)
  | q6eStitch j0 => exact absurd ht2 (q6eStitch_edgeFree (hL := hL) j0)
  | q6e j0 => exact absurd ht2 (q6e_edgeFree (hL := hL) hq6e j0)
  | race55 j0 => exact race55_edge_pins_frame hk ht2
  | ret j0 => exact absurd ht2 (ret_edgeFree (hL := hL) j0)
  | retSide side j0 => exact absurd ht2 (retSide_edgeFree (hL := hL) side j0)
  | seed => exact absurd ht2 (seed_edgeFree (hL := hL) hd)
  | z10b j0 => exact absurd ht2 (z10bEdgeFree_proof j0 i _ _ hL)

/-! ## The repaired stock U* -/

/-- **The bridge-edge receiver fibre in U*.** -/
theorem apexEdge_star (j s : Fin 4) (par : Bool) (k : ℕ) (hk : k + 1 < 55) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (theta j s (aOut ⟨k, by omega⟩)).opposite
        (some (raceLabel j s (.apexEdge par ⟨k, by omega⟩))) ⊆
      {raceTile j s (.apex par ⟨k + 1, hk⟩)} :=
  (star_fibre_subset_U0_race _ j s (.apexEdge par ⟨k, by omega⟩) trivial).trans
    (apexEdge_U0 j s par k hk)

theorem claim_eq_raceTile (j s : Fin 4) : claim j s = raceTile j s .claim := rfl

theorem centreLabel_eq_raceLabel (j s : Fin 4) : centreLabel j s = raceLabel j s .centre := rfl

theorem tipDir_eq (j s : Fin 4) : tipDir j s = theta j s Race55Source.ym := rfl

/-- **The centre-port receiver fibre in U***: the claim of the same side and frame. -/
theorem centre_star (j s : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (theta j s Race55Source.ym)
        (some (raceLabel j s .centre)) ⊆ {raceTile j s .claim} := by
  have h := tipFibre_native_all j s
  rw [tipDir_eq, centreLabel_eq_raceLabel, claim_eq_raceTile] at h
  exact (star_fibre_subset_U0_race _ j s .centre trivial).trans h

end Tile.Construction.Race.ApexFibre

#print axioms Tile.Construction.Race.ApexFibre.race55_edge_pins_frame
#print axioms Tile.Construction.Race.ApexFibre.apexEdge_U0
#print axioms Tile.Construction.Race.ApexFibre.apexEdge_star
#print axioms Tile.Construction.Race.ApexFibre.centre_star
