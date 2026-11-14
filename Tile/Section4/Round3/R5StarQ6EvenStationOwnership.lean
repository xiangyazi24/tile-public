/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenFFree
import Tile.Section4.Round3.R5StarQ6EStitchRoles
import Tile.Section4.Round3.R5StarQ6WorkingResetContact
import Tile.Section4.Round3.P5TOwnFibre
import Tile.Section4.Round3.P5TOwnPlatform
import Tile.Section4.U4.Q6ESourceLabels
import Tile.Section4.U4.DelayDepositQ6Foreign

/-!
# Ownership of the even Q6E station labels in U5 and U*

For a closed label `ℓ` in the even station namespace (`EvenNs ℓ`: every even station face label
except the launch port `lo e head n`, `R5StarQ6EvenStationHeads.station_label`), every installed
U5 tile presenting the framed label `label turn ℓ` on the framed face `turnJ turn d0` is

* the frame-`turn` image of an even station tile presenting `ℓ` on `d0` (`Q6E`, same frame), or
* for the final-fork reset port `doneE` only: the frame-`turn` image of a Q6ESTITCH tile or of a
  retained even seal tile presenting `ℓ` on `d0`, or
* the even ordinary HEAD of frame `turn`, on its output face, with `ℓ` the LN0 label.

(`u5_owned`.)  The other seventeen schemas, Z10B and F carry no `EvenNs` label at all
(`R5StarQ6EvenStationForeign.foreign_free`, `z10b_free`, `R5StarQ6EvenFExclusion.f_free`); Q6D
presents one only on the even HEAD output (`q6d_cases`); Q6ESTITCH presents only `doneE`
(`stitch_rest_free`); in a Q6E frame the frame is identified by `P5TOwnFibre.recv_frame`
(instantiated with the class `True`), the PROBE components are separated (`HP5`), and the even
seal presents only `doneE` (`seal_done`).  The P5 seam repair fixes every tile all of whose labels
are closed (`not_delete6_of_closed`).

`star_owned` lifts this to U* for `ℓ` a face label of an even station tile: a new deposit tile
never carries such a framed label (`R5StarQ6WorkingResetContact.N_no_head` with
`DelayDepositQ6Foreign.even_station_head`).

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenStationOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore (HeadIn Sep not_headIn_of_sep Inv InstInv)
open Tile.Section4.Round3.OwnedFrame (turnJ tile_face)
open Tile.Section4.Round3.R5StarQ6EvenStationHeads
open Tile.Section4.Round3.R5StarQ6EvenStationForeign
open Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Section4.U4.Inventory.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N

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

/-- **The retained even seal presents a station-namespace label only at its original reset
port**, which is `doneE`. -/
theorem seal_done (p : Q6StructuralSealLN.Port)
    (h : EvenNs (R5Q6Lo3Q6EStructural.sealSpell p)) :
    HeadIn [doneE] (R5Q6Lo3Q6EStructural.sealSpell p) := by
  cases p with
  | edge ph i =>
    have ha : Away (R5Q6Lo3Q6EStructural.sealSpell (.edge ph i)) := by
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell]
      exact ((((away_lit (by decide)).append _).append _).append _).append _
    exact (ha.not h).elim
  | forkIn =>
    have ha : Away (R5Q6Lo3Q6EStructural.sealSpell .forkIn) := by
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell]
      exact away_lit (by decide)
    exact (ha.not h).elim
  | continuePort =>
    have ha : Away (R5Q6Lo3Q6EStructural.sealSpell .continuePort) := by
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell]
      exact away_lit (by decide)
    exact (ha.not h).elim
  | stopPort =>
    have ha : Away (R5Q6Lo3Q6EStructural.sealSpell .stopPort) := by
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell]
      exact away_lit (by decide)
    exact (ha.not h).elim
  | originalReset =>
    exact ⟨doneE, List.mem_cons.mpr (Or.inl rfl), List.prefix_refl _⟩
  | directReturn =>
    have ha : Away (R5Q6Lo3Q6EStructural.sealSpell .directReturn) := by
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell, Q6StructuralStitch.returnExit]
      exact away_lit (by decide)
    exact (ha.not h).elim
  | launch => exact ((probe_away _).not h).elim

theorem seal_done_label (y : PhysicalTile 3 String)
    (hy : y ∈ R5Q6Lo3Q6EStructural.sealFamily.stock) (d : Direction 3) (ℓ : String)
    (h : y d = some ℓ) (hns : EvenNs ℓ) : HeadIn [doneE] ℓ := by
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp hy
  change (R5Q6Lo3Q6EStructural.sealTypedFaces r d).map R5Q6Lo3Q6EStructural.sealSpell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_done p hns

theorem outputLabel_closed :
    Q6ESourceLabels.Closed (R5StarOrientationHeads.outputLabel false) := rfl

/-! ## 2. The P5 seam repair fixes closed tiles -/

/-- **A framed tile all of whose labels are closed is not an old fork**: the old fork presents
the side-zero label (last character `0`) on its output face. -/
theorem not_delete6_of_closed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Q6ESourceLabels.Closed m) :
    ¬ P5ForkReplacementDesign.Delete6 (FrozenFrames.tile j y) := by
  intro hd
  obtain ⟨j', p, _, he⟩ := (P5SeamRepair.delete6_iff _).mp hd
  have h := P5TOwnFibre.oldFork_output j' p
  rw [← he, FrozenFrames.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  exact P5TOwnStrings.label_ne_of_closed_zero (hy _ _ hm)
    (P5TOwnFibre.lastChar_sideZero p) hml

theorem seam_fixed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Q6ESourceLabels.Closed m) :
    P5SeamRepair.seamRepairAll (FrozenFrames.tile j y) = FrozenFrames.tile j y :=
  P5SeamRepair.seamRepairAll_of_not_delete6 _ (not_delete6_of_closed j y hy)

theorem stitch_classShaped :
    P5TOwnFibre.ClassShaped Q6StructuralStitch.family (fun _ => True) :=
  fun y hy d m hm _ => P5TOwnStrings.unframed_of_closed_or_side
    (Or.inl (by exact R5StarQ6EStitchRoles.stitch_closed y hy d m hm))

/-! ## 3. U5 ownership -/

/-- **Installed owners of a framed even-station label.** -/
theorem u5_owned (turn : Fin 4) (ℓ : String) (hcl : Q6ESourceLabels.Closed ℓ)
    (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ P5SeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn d0) = some (FrozenFrames.label turn ℓ)) :
    (∃ y ∈ Q6StructuralEvenStation.family.fibre d0 (some ℓ), x = FrozenFrames.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Q6StructuralStitch.family.fibre d0 (some ℓ), x = FrozenFrames.tile turn y) ∨
       (∃ y ∈ R5Q6Lo3Q6EStructural.sealFamily.fibre d0 (some ℓ),
          x = FrozenFrames.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = R5StarOrientationHeads.output turn ∧
      ℓ = R5StarOrientationHeads.outputLabel false) := by
  have hns' : EvenNs (FrozenFrames.label turn ℓ) := hns.append _
  obtain ⟨fam, hfam⟩ := Inventory.mem_stock.mp hx
  change x ∈ (InstInv.family fam).stock at hfam
  by_cases hr : Residual fam
  swap
  · exact (foreign_free fam hr x hfam _ _ hf hns').elim
  cases fam with
  | z10b j => exact (z10b_free j x hfam _ _ hf hns').elim
  | f j => exact (R5StarQ6EvenFExclusion.f_free j x hfam _ _ hf hns').elim
  | q6d j =>
    obtain ⟨rfl, hd, hl⟩ := q6d_cases j x hfam _ _ hf hns'
    obtain ⟨rfl, rfl⟩ := P5TOwnStrings.label_eq_of_closed hcl outputLabel_closed hl
    exact Or.inr (Or.inr ⟨rfl, hd, rfl⟩)
  | q6eStitch j' =>
    rcases evenNs_cases hns with hrest | hdone
    · exact (stitch_rest_free j' x hfam _ _ hf (hrest.append _)).elim
    · have h := P5TOwnFibre.recv_frame Q6StructuralStitch.family
        (Inv.family (.q6eStitch j')) j' (R5StarQ6EvenPlatform.q6eStitch_stock j')
        (fun _ => True) (fun _ _ _ => True.intro) stitch_classShaped (fun _ => True.intro)
        turn ℓ hcl True.intro d0
      have hmem : x ∈ P5TOwnFibre.Recv (Inv.family (.q6eStitch j'))
          (P5TOwnFibre.turn turn d0) (FrozenFrames.label turn ℓ) :=
        Family.mem_fibre.mpr ⟨hfam, hf⟩
      rw [h] at hmem
      split_ifs at hmem with hj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hys, -⟩ := Family.mem_fibre.mp hy
        refine Or.inr (Or.inl ⟨hdone, Or.inl ⟨y, hy, ?_⟩⟩)
        exact seam_fixed turn y (fun d m hm => by
          exact R5StarQ6EStitchRoles.stitch_closed y hys d m hm)
      · exact absurd hmem (Finset.notMem_empty _)
  | q6e j' =>
    have h := P5TOwnFibre.recv_frame R5Q6Lo3Q6EStructural.sourceBase
      (Inv.family (.q6e j')) j' (P5TOwnPlatform.q6e_stock j')
      (fun _ => True) (fun _ _ _ => True.intro)
      (P5TOwnFibre.classShaped_q6e (fun _ => True)) (fun _ => True.intro)
      turn ℓ hcl True.intro d0
    have hmem : x ∈ P5TOwnFibre.Recv (Inv.family (.q6e j'))
        (P5TOwnFibre.turn turn d0) (FrozenFrames.label turn ℓ) :=
      Family.mem_fibre.mpr ⟨hfam, hf⟩
    rw [h] at hmem
    split_ifs at hmem with hj
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hys, hyd⟩ := Family.mem_fibre.mp hy
      rcases (Q6eTypedFamily.mem_base_stock y).mp hys with hs | hs | hs | hs
      · refine Or.inl ⟨y, Family.mem_fibre.mpr ⟨hs, hyd⟩, ?_⟩
        exact seam_fixed turn y (fun d m hm => (Q6ESourceLabels.station_shaped y hs d m hm).2)
      · refine Or.inr (Or.inl ⟨seal_done_label y hs d0 ℓ hyd hns,
          Or.inr ⟨y, Family.mem_fibre.mpr ⟨hs, hyd⟩, ?_⟩⟩)
        exact seam_fixed turn y (fun d m hm => (Q6ESourceLabels.seal_shaped y hs d m hm).2)
      · exact ((away_of_headIn hp5_sep
          (P5TOwnClass.station_headIn y hs d0 ℓ hyd)).not hns).elim
      · exact ((away_of_headIn hp5_sep
          (P5TOwnClass.reset_headIn y hs d0 ℓ hyd)).not hns).elim
    · exact absurd hmem (Finset.notMem_empty _)
  | _ => exact (show False from hr).elim

/-! ## 4. U* ownership -/

/-- A framed even station tile is installed (the seam repair fixes it). -/
theorem station_mem_U5 (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) :
    FrozenFrames.tile turn t ∈ P5SeamRepair.r5InventorySeam.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.q6e turn, ?_⟩
  show FrozenFrames.tile turn t ∈
    (P5TOwnFibre.installed (Inv.family (.q6e turn))).stock
  refine (P5TOwnFibre.mem_installed_iff _ _).mpr ⟨FrozenFrames.tile turn t, ?_, ?_⟩
  · rw [P5TOwnPlatform.q6e_stock]
    exact Finset.mem_image_of_mem _ ((Q6eTypedFamily.mem_base_stock t).mpr (Or.inl ht))
  · exact seam_fixed turn t (fun d m hm => (Q6ESourceLabels.station_shaped t ht d m hm).2)

/-- **U* owners of a framed even-station face label.**  For `ℓ` a face label of an even station
tile in the station namespace, every U* tile presenting `label turn ℓ` on `turnJ turn d0` is one of
the U5 owners of `u5_owned`; no new deposit tile presents it. -/
theorem star_owned (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (hte : t e = some ℓ) (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d0) = some (FrozenFrames.label turn ℓ)) :
    (∃ y ∈ Q6StructuralEvenStation.family.fibre d0 (some ℓ), x = FrozenFrames.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Q6StructuralStitch.family.fibre d0 (some ℓ), x = FrozenFrames.tile turn y) ∨
       (∃ y ∈ R5Q6Lo3Q6EStructural.sealFamily.fibre d0 (some ℓ),
          x = FrozenFrames.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = R5StarOrientationHeads.output turn ∧
      ℓ = R5StarOrientationHeads.outputLabel false) := by
  have hcl := (Q6ESourceLabels.station_shaped t ht e ℓ hte).2
  rcases (DelayDepositRepairStock.mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · exact u5_owned turn ℓ hcl hns d0 x hold hf
  · exfalso
    have hH : DelayDepositQ6Foreign.Head ℓ := by
      obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
      exact DelayDepositQ6Foreign.even_station_head i e ℓ hte
    have hyl : FrozenFrames.tile turn t (turnJ turn e) = some (FrozenFrames.label turn ℓ) := by
      rw [tile_face, hte]
      rfl
    exact R5StarQ6WorkingResetContact.N_no_head hH turn _ (station_mem_U5 turn t ht)
      (turnJ turn e) hyl x hnew _ hf

end Tile.Section4.Round3.R5StarQ6EvenStationOwnership

#print axioms Tile.Section4.Round3.R5StarQ6EvenStationOwnership.seal_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationOwnership.not_delete6_of_closed
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationOwnership.u5_owned
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationOwnership.station_mem_U5
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationOwnership.star_owned
