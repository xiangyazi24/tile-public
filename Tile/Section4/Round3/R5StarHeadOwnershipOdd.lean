/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationHeads
import Tile.Section4.Round3.OwnedFamAssembly
import Tile.Section4.Round3.OwnedFamF
import Tile.Section4.Round3.OwnedG2Special
import Tile.Section4.Round3.OwnedBaseAtClosed
import Tile.Section4.Round3.Q6eTypedOwned

/-!
# Odd HEAD output ownership in the entire P5-repaired stock

The namespace domain here is the actual odd HEAD
source tile. The only unexempt face is its actual xp output. No G2 route
membership or route-nonexemption assumption, and no R5CodeData parameter,
is used. This module proves whole-U5 ownership in the same-frame Z10B base;
the next module supplies that base's exact opposite-face receiver.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadOwnershipOdd

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralReader Q6StructuralSpelling
open R5StarOutgoingSource.PaperStatic R5StarOrientationHeads
open OwnedCore OwnedFrame OwnedZ10B
open OwnedFamHeads OwnedG2Split OwnedG2Present
open OwnedG2Special

attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam

def headLabel : String := outputLabel true

def Dom (u : PhysicalTile 3 String) : Prop := u = base true

/-- A bookkeeping face filter; the consumer below explicitly chooses xp. -/
def Exempt (_u : PhysicalTile 3 String) (e : Direction 3) : Prop := e ≠ xp

theorem head_rest : HeadIn (ln0H :: Hrest) headLabel :=
  cons_of_ln0 ln0_headIn

theorem head_odd : HeadIn oddHeads headLabel :=
  headIn_odd_of_rest (headIn_mono head_rest
    (fun _ hp => List.mem_cons_of_mem _ hp))

theorem head_no_at : '@' ∉ headLabel.toList :=
  OwnedSpellInjNoAt.oddNoAt (.north (.ln true .head 0))

theorem output_eq (turn : Fin 4) :
    FrozenFrames.tile turn (base true) (turnJ turn xp) =
      some (FrozenFrames.label turn headLabel) := by
  rw [tile_face, base_output] <;> rfl

theorem presents_of_head (turn : Fin 4) (Ns : String → Prop)
    (hNs : Ns (FrozenFrames.label turn headLabel)) :
    Presents Ns (FrozenFrames.tile turn) (turnJ turn) Dom Exempt := by
  intro u hu e he l hl
  change u = base true at hu
  subst u
  have heq : e = xp := by
    by_contra h
    exact he h
  subst e
  rw [output_eq] at hl
  have hlabel := Option.some.inj hl
  exact hlabel ▸ hNs

theorem presents_odd (turn : Fin 4) :
    Presents (HeadIn oddHeads) (FrozenFrames.tile turn) (turnJ turn) Dom Exempt :=
  presents_of_head turn _ (head_odd.append _)

theorem presents_rest (turn : Fin 4) :
    Presents (HeadIn (ln0H :: Hrest))
      (FrozenFrames.tile turn) (turnJ turn) Dom Exempt :=
  presents_of_head turn _ (head_rest.append _)

theorem presents_coarse (turn : Fin 4) :
    Presents (HeadIn HOdd) (FrozenFrames.tile turn) (turnJ turn) Dom Exempt :=
  presents_of_head turn _ (headIn_HOdd_of_oddHeads (head_odd.append _))

theorem owned_of_rest_free (turn : Fin 4) (k : Inv.Fam)
    (h : Free (HeadIn (ln0H :: Hrest)) (Inv.family k)) :
    FamOwned OwnedG2.Sz (FrozenFrames.tile turn) (turnJ turn) Dom Exempt k :=
  famOwned_of_free (presents_rest turn)
    (free_installed_of_old (HeadIn (ln0H :: Hrest)) k h
      (fun j p _ => not_headIn_of_stemIn seam_sep_rest (seam_grammar (j + 2) p)))

/-- The two Q6D keys cannot receive the HEAD output on its opposite face.
The odd LN key faces xp, while a receiver is being queried at xm. -/
theorem owned_q6d (turn j : Fin 4) :
    FamOwned OwnedG2.Sz (FrozenFrames.tile turn) (turnJ turn)
      Dom Exempt (.q6d j) := by
  intro u hu e he x hx hxe _hs
  change u = base true at hu
  subst u
  have heq : e = xp := by
    by_contra h
    exact he h
  subst e
  rw [output_eq] at hxe
  exfalso
  have hrest : HeadIn (ln0H :: Hrest) (FrozenFrames.label turn headLabel) :=
    head_rest.append _
  have hodd : HeadIn oddHeads (FrozenFrames.label turn headLabel) := head_odd.append _
  rcases R5ExemptWorld.mem_installed_family_cases hx with ⟨hx', _⟩ | ⟨j', p, _, rfl, _⟩
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx'
    obtain ⟨s0, ⟨p, hp⟩, hl⟩ :=
      R5LabelOwnershipR1Q6D.q6d_installed_sound j i _ _ hxe
    rcases hp with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · cases p
      · have hbad : HeadIn [lnE] (FrozenFrames.label turn headLabel) := by
          rw [hl]
          exact lnE_headIn.append _
        exact not_both lnE_sep hbad hrest
      · have hj : turn = j := frame_eq_of_same hl
        subst j
        have hop : (turnJ turn xp).opposite = turnJ turn xm :=
          (turnJ_opp turn xp).symm
        rw [hop, Equiv.symm_apply_apply] at hd
        have hne : (xm : Direction 3) ≠ xp := by
          intro h
          cases h
        exact hne hd
    · cases p
      · have hbad : HeadIn [loE] (FrozenFrames.label turn headLabel) := by
          rw [hl]
          exact (loE_headIn 3).append _
        exact not_both loE_sep hbad hrest
      · have hbad : HeadIn [loH] (FrozenFrames.label turn headLabel) := by
          rw [hl]
          exact (lo_headIn 3).append _
        exact not_both loH_sep hbad hrest
  · exact seamFork_off_odd j' p _ _
      (by rw [hxe]; exact Option.mem_toList.mpr rfl) hodd

/-- The actual Z10B owner, with cross-frame aliases eliminated using the
proved weak no-at-sign theorem on the complete source base. -/
theorem owned_z10b (turn j : Fin 4) :
    FamOwned OwnedG2.Sz (FrozenFrames.tile turn) (turnJ turn)
      Dom Exempt (.z10b j) := by
  intro u hu e he x hx hxe _hs
  change u = base true at hu
  subst u
  have heq : e = xp := by
    by_contra h
    exact he h
  subst e
  rw [output_eq] at hxe
  have hin : HeadIn oddHeads (FrozenFrames.label turn headLabel) := head_odd.append _
  rcases R5ExemptWorld.mem_installed_family_cases hx with ⟨hx', _⟩ | ⟨j', p, _, rfl, _⟩
  · obtain ⟨y, hy, rfl⟩ := (z10b_stock j x).mp hx'
    by_cases hj : j = turn
    · subst j
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · exfalso
      rw [FrozenFrames.tile_apply] at hxe
      obtain ⟨ly, hly, hlab⟩ := Option.map_eq_some_iff.mp hxe
      by_cases h0 : turn = 0
      · rw [h0, FrozenFrames.label_zero] at hlab
        have hj0 : j ≠ 0 := fun h => hj (h.trans h0.symm)
        exact head_no_at (hlab ▸ at_mem_suffix j hj0 ly)
      · by_cases hj0 : j = 0
        · rw [hj0, FrozenFrames.label_zero] at hlab
          have hiny : HeadIn oddHeads ly := by rw [hlab]; exact hin
          exact OwnedBaseAtClosed.baseOddNoAt_closed y hy _ ly hly hiny
            (hlab ▸ at_mem_suffix turn h0 headLabel)
        · exact hj (frame_eq_of_label hj0 h0 hlab)
  · exfalso
    exact seamFork_off_odd j' p _ _
      (by rw [hxe]; exact Option.mem_toList.mpr rfl) hin

/-- Genuine whole-U5 ownership. Every one of the 21 installed family
constructors is covered by proved grammar or its explicit owner argument. -/
theorem head_owned (turn : Fin 4) :
    R5ExemptWorld.OwnedX OwnedG2.Sz (FrozenFrames.tile turn)
      (turnJ turn) Dom Exempt :=
  OwnedFamAssembly.owned_odd_of_parts _ _ _ _ _ (presents_coarse turn)
    (fun j => owned_of_rest_free turn (.drp j) (drp_free j))
    (fun j => owned_of_rest_free turn (.f j) (OwnedFamF.f_free j))
    (owned_q6d turn)
    (fun j => Q6eTypedOwned.famOwned_q6e (presents_odd turn) j
      (Q6eTypedOwned.repoint_holds j))
    (owned_z10b turn)

/-- Every actual P5-repaired receiver of an odd HEAD output has a source
in the same-frame complete Z10B base, with its xm face preserved. -/
theorem receiver_source (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ P5SeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn xp).opposite = some (FrozenFrames.label turn headLabel)) :
    ∃ y ∈ Z10BStructural.base.stock,
      x = FrozenFrames.tile turn y ∧ y xm = some headLabel := by
  have howned := head_owned turn (base true) rfl xp
    (fun h => h rfl) x hx (hf.trans (output_eq turn).symm)
    (by rw [output_eq]; rfl)
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp howned
  refine ⟨y, hy, he.symm, ?_⟩
  rw [← he, tile_face_opp] at hf
  obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp hf
  have hl' : l = headLabel := FrozenFrames.label_injective turn hlabel
  have hopposite : (xp : Direction 3).opposite = xm := rfl
  simpa only [hl', hopposite] using hl

end Tile.Section4.Round3.R5StarHeadOwnershipOdd
