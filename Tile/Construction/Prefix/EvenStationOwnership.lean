/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenFFree
import Tile.Construction.Prefix.EvenStitchRoles
import Tile.Construction.Prefix.WorkingResetContact
import Tile.Construction.FrameZero.ProbeTailOwnFibre
import Tile.Construction.Probe.TailOwnPlatform
import Tile.Construction.Prefix.EvenSourceLabels
import Tile.Construction.Passes.Delay.DepositPrefixForeign

/-!
# Ownership of the even Q6E station labels in U5 and U*

For a closed label `ℓ` in the even station namespace (`EvenNs ℓ`: every even station face label
except the launch port `lo e head n`, `Tile.Construction.Prefix.EvenStationHeads.station_label`),
every installed U5 tile presenting the framed label `label turn ℓ` on the framed face `turnJ turn
d0` is

* the frame-`turn` image of an even station tile presenting `ℓ` on `d0` (`Q6E`, same frame), or
* for the final-fork reset port `doneE` only: the frame-`turn` image of a Q6ESTITCH tile or of a
  retained even seal tile presenting `ℓ` on `d0`, or
* the even ordinary HEAD of frame `turn`, on its output face, with `ℓ` the LN0 label.

(`u5_owned`.)  The other seventeen schemas, Z10B and F carry no `EvenNs` label at all
(`Tile.Construction.Prefix.EvenStationForeign.foreign_free`, `z10b_free`,
`Tile.Construction.Prefix.Q6EvenFExclusion.f_free`); Q6D presents one only on the even HEAD output
(`q6d_cases`); Q6ESTITCH presents only `doneE` (`stitch_rest_free`); in a Q6E frame the frame is
identified by `Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame` (instantiated with the
class `True`), the PROBE components are separated (`HP5`), and the even seal presents only `doneE`
(`seal_done`).  The P5 seam repair fixes every tile all of whose labels are closed
(`not_delete6_of_closed`).

`star_owned` lifts this to U* for `ℓ` a face label of an even station tile: a new deposit tile
never carries such a framed label (`Tile.Construction.Prefix.WorkingResetContact.N_no_head` with
`Tile.Construction.Passes.Delay.DepositPrefixForeign.even_station_head`).

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore (HeadIn Sep not_headIn_of_sep Inv InstInv)
open Tile.Construction.Family.OwnedFrame (turnJ tile_face)
open Tile.Construction.Prefix.EvenStationHeads
open Tile.Construction.Prefix.EvenStationForeign
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-! ## 1. Label facts -/

/-- A literal separated from the station heads. -/
theorem away_lit {m : String} (h : Sep m heads) : Away m :=
  fun _ => not_headIn_of_sep h

/-- The station namespace splits into the stitch-free part and the final reset port. -/
theorem evenNs_cases {ℓ : String} (h : EvenNs ℓ) :
    HeadIn (ln0E :: restE) ℓ ∨ HeadIn [doneE] ℓ := by
  obtain ⟨a, ha, hp⟩ := h
  have ha' : a ∈ ln0E :: doneE :: restE := ha
  rcases List.mem_cons.mp ha' with rfl | ha''
  · exact Or.inl ⟨_, List.mem_cons.mpr (Or.inl rfl), hp⟩
  rcases List.mem_cons.mp ha'' with rfl | ha'''
  · exact Or.inr ⟨_, List.mem_cons.mpr (Or.inl rfl), hp⟩
  · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inr ha'''), hp⟩

/-! The seal literals, as character lists, against the generated station heads
(`Tile.Construction.Prefix.EvenStationHeads.headsChars`). -/

theorem sealEdge_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,".toList := by decide +kernel

theorem sealForkIn_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]".toList := by decide +kernel

theorem sealContinue_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]".toList := by decide +kernel

theorem sealStop_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]".toList := by decide +kernel

theorem returnExit_charSep :
    CharSepIn headsChars Tile.Construction.Prefix.Stitch.returnExit.toList := by decide +kernel

/-- **The retained even seal presents a station-namespace label only at its original reset
port**, which is `doneE`. -/
theorem seal_done (p : Tile.Construction.Prefix.SealLN.Port)
    (h : EvenNs (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) :
    HeadIn [doneE] (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i)) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact ((((away_lit (sep_heads sealEdge_charSep)).append _).append _).append _).append _
    exact (ha.not h).elim
  | forkIn =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .forkIn) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads sealForkIn_charSep)
    exact (ha.not h).elim
  | continuePort =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .continuePort) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads sealContinue_charSep)
    exact (ha.not h).elim
  | stopPort =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .stopPort) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads sealStop_charSep)
    exact (ha.not h).elim
  | originalReset =>
    exact ⟨doneE, List.mem_cons.mpr (Or.inl rfl), List.prefix_refl _⟩
  | directReturn =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .directReturn) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads returnExit_charSep)
    exact (ha.not h).elim
  | launch => exact ((probe_away _).not h).elim

theorem seal_done_label (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (d : Direction 3)
        (ℓ : String)
    (h : y d = some ℓ) (hns : EvenNs ℓ) : HeadIn [doneE] ℓ := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_done p hns

theorem outputLabel_closed :
    Tile.Construction.Prefix.EvenSourceLabels.Closed
        (Tile.Construction.Orientation.Heads.outputLabel false) := rfl

/-! ## 2. The P5 seam repair fixes closed tiles -/

/-- **A framed tile all of whose labels are closed is not an old fork**: the old fork presents
the side-zero label (last character `0`) on its output face. -/
theorem not_delete6_of_closed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Tile.Construction.Prefix.EvenSourceLabels.Closed m) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Frames.Frozen.tile j y) := by
  intro hd
  obtain ⟨j', p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.oldFork_output j' p
  rw [← he, Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  exact Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed_zero (hy _ _ hm)
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.lastChar_sideZero p) hml

theorem seam_fixed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Tile.Construction.Prefix.EvenSourceLabels.Closed m) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j y) = Tile.Construction.Frames.Frozen.tile j y :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (not_delete6_of_closed j y hy)

theorem stitch_classShaped :
    Tile.Construction.FrameZero.ProbeTailOwnFibre.ClassShaped Tile.Construction.Prefix.Stitch.family
        (fun _ => True) :=
  fun y hy d m hm _ => Tile.Construction.Family.ProbeTailOwnStrings.unframed_of_closed_or_side
    (Or.inl (by exact Tile.Construction.Prefix.EvenStitchRoles.stitch_closed y hy d m hm))

/-! ## 3. U5 ownership -/

/-- **Installed owners of a framed even-station label.** -/
theorem u5_owned (turn : Fin 4) (ℓ : String) (hcl :
    Tile.Construction.Prefix.EvenSourceLabels.Closed ℓ)
    (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn d0) = some (Tile.Construction.Frames.Frozen.label turn ℓ)) :
    (∃ y ∈ Tile.Construction.Prefix.EvenStation.family.fibre d0 (some ℓ), x =
        Tile.Construction.Frames.Frozen.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Tile.Construction.Prefix.Stitch.family.fibre d0 (some ℓ), x =
          Tile.Construction.Frames.Frozen.tile turn y) ∨
       (∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d0 (some ℓ),
          x = Tile.Construction.Frames.Frozen.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = Tile.Construction.Orientation.Heads.output turn ∧
      ℓ = Tile.Construction.Orientation.Heads.outputLabel false) := by
  have hns' : EvenNs (Tile.Construction.Frames.Frozen.label turn ℓ) := hns.append _
  obtain ⟨fam, hfam⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hx
  change x ∈ (InstInv.family fam).stock at hfam
  by_cases hr : Residual fam
  swap
  · exact (foreign_free fam hr x hfam _ _ hf hns').elim
  cases fam with
  | z10b j => exact (z10b_free j x hfam _ _ hf hns').elim
  | f j => exact (Tile.Construction.Prefix.Q6EvenFExclusion.f_free j x hfam _ _ hf hns').elim
  | q6d j =>
    obtain ⟨rfl, hd, hl⟩ := q6d_cases j x hfam _ _ hf hns'
    obtain ⟨rfl, rfl⟩ := Tile.Construction.Family.ProbeTailOwnStrings.label_eq_of_closed hcl
        outputLabel_closed hl
    exact Or.inr (Or.inr ⟨rfl, hd, rfl⟩)
  | q6eStitch j' =>
    rcases evenNs_cases hns with hrest | hdone
    · exact (stitch_rest_free j' x hfam _ _ hf (hrest.append _)).elim
    · have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame
        Tile.Construction.Prefix.Stitch.family
        (Inv.family (.q6eStitch j')) j' (Tile.Construction.Prefix.EvenPlatform.q6eStitch_stock j')
        (fun _ => True) (fun _ _ _ => True.intro) stitch_classShaped (fun _ => True.intro)
        turn ℓ hcl True.intro d0
      have hmem : x ∈ Tile.Construction.FrameZero.ProbeTailOwnFibre.Recv
          (Inv.family (.q6eStitch j'))
          (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn d0)
              (Tile.Construction.Frames.Frozen.label turn ℓ) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hf⟩
      rw [h] at hmem
      split_ifs at hmem with hj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hys, -⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
        refine Or.inr (Or.inl ⟨hdone, Or.inl ⟨y, hy, ?_⟩⟩)
        exact seam_fixed turn y (fun d m hm => by
          exact Tile.Construction.Prefix.EvenStitchRoles.stitch_closed y hys d m hm)
      · exact absurd hmem (Finset.notMem_empty _)
  | q6e j' =>
    have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame
        Tile.Construction.Prefix.Lo3PrefixEven.sourceBase
      (Inv.family (.q6e j')) j' (Tile.Construction.Probe.TailOwnPlatform.q6e_stock j')
      (fun _ => True) (fun _ _ _ => True.intro)
      (Tile.Construction.FrameZero.ProbeTailOwnFibre.classShaped_q6e (fun _ => True))
          (fun _ => True.intro)
      turn ℓ hcl True.intro d0
    have hmem : x ∈ Tile.Construction.FrameZero.ProbeTailOwnFibre.Recv (Inv.family (.q6e j'))
        (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn d0)
            (Tile.Construction.Frames.Frozen.label turn ℓ) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hf⟩
    rw [h] at hmem
    split_ifs at hmem with hj
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hys, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock y).mp hys with
          hs | hs | hs | hs
      · refine Or.inl ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hs, hyd⟩, ?_⟩
        exact seam_fixed turn y
            (fun d m hm => (Tile.Construction.Prefix.EvenSourceLabels.station_shaped y hs d m hm).2)
      · refine Or.inr (Or.inl ⟨seal_done_label y hs d0 ℓ hyd hns,
          Or.inr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hs, hyd⟩, ?_⟩⟩)
        exact seam_fixed turn y
            (fun d m hm => (Tile.Construction.Prefix.EvenSourceLabels.seal_shaped y hs d m hm).2)
      · exact ((away_of_headIn hp5_sep
          (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn y hs d0 ℓ hyd)).not
              hns).elim
      · exact ((away_of_headIn hp5_sep
          (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn y hs d0 ℓ hyd)).not hns).elim
    · exact absurd hmem (Finset.notMem_empty _)
  | _ => exact (show False from hr).elim

/-! ## 4. U* ownership -/

/-- A framed even station tile is installed (the seam repair fixes it). -/
theorem station_mem_U5 (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) :
    Tile.Construction.Frames.Frozen.tile turn t ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.q6e turn, ?_⟩
  show Tile.Construction.Frames.Frozen.tile turn t ∈
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.installed (Inv.family (.q6e turn))).stock
  refine (Tile.Construction.FrameZero.ProbeTailOwnFibre.mem_installed_iff _ _).mpr
      ⟨Tile.Construction.Frames.Frozen.tile turn t, ?_, ?_⟩
  · rw [Tile.Construction.Probe.TailOwnPlatform.q6e_stock]
    exact Finset.mem_image_of_mem _ ((Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock
        t).mpr (Or.inl ht))
  · exact seam_fixed turn t (fun d m hm => (Tile.Construction.Prefix.EvenSourceLabels.station_shaped
                                              t ht d m hm).2)

/-- **U* owners of a framed even-station face label.**  For `ℓ` a face label of an even station
tile in the station namespace, every U* tile presenting `label turn ℓ` on `turnJ turn d0` is one of
the U5 owners of `u5_owned`; no new deposit tile presents it. -/
theorem star_owned (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (hte : t e = some ℓ) (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d0) = some (Tile.Construction.Frames.Frozen.label turn ℓ)) :
    (∃ y ∈ Tile.Construction.Prefix.EvenStation.family.fibre d0 (some ℓ), x =
        Tile.Construction.Frames.Frozen.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Tile.Construction.Prefix.Stitch.family.fibre d0 (some ℓ), x =
          Tile.Construction.Frames.Frozen.tile turn y) ∨
       (∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d0 (some ℓ),
          x = Tile.Construction.Frames.Frozen.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = Tile.Construction.Orientation.Heads.output turn ∧
      ℓ = Tile.Construction.Orientation.Heads.outputLabel false) := by
  have hcl := (Tile.Construction.Prefix.EvenSourceLabels.station_shaped t ht e ℓ hte).2
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · exact u5_owned turn ℓ hcl hns d0 x hold hf
  · exfalso
    have hH : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head ℓ := by
      obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.even_station_head i e ℓ hte
    have hyl : Tile.Construction.Frames.Frozen.tile turn t (turnJ turn e) =
        some (Tile.Construction.Frames.Frozen.label turn ℓ) := by
      rw [tile_face, hte]
      rfl
    exact Tile.Construction.Prefix.WorkingResetContact.N_no_head hH turn _
        (station_mem_U5 turn t ht)
      (turnJ turn e) hyl x hnew _ hf

end Tile.Construction.Prefix.EvenStationOwnership

#print axioms Tile.Construction.Prefix.EvenStationOwnership.seal_done
#print axioms Tile.Construction.Prefix.EvenStationOwnership.not_delete6_of_closed
#print axioms Tile.Construction.Prefix.EvenStationOwnership.u5_owned
#print axioms Tile.Construction.Prefix.EvenStationOwnership.station_mem_U5
#print axioms Tile.Construction.Prefix.EvenStationOwnership.star_owned
