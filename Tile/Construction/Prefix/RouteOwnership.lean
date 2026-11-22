/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamAssembly
import Tile.Construction.Family.OwnedFamF
import Tile.Construction.Family.OwnedSpecial
import Tile.Construction.Family.OwnedBaseAtClosed
import Tile.Construction.Prefix.PrefixeTypedOwned
import Tile.Construction.Family.OwnedSource

/-!
# Code-independent frozen-frame ownership of an actual Q6 station route

The domain and exemption are the actual `srcRoute` and `srcOcc`; the frame is
an arbitrary `turn : Fin 4`. No target-code witness or target seed is needed.

`route_owned` assembles the checked lower-level family laws.
`install_of_odd_face` installs any source-stock tile with an odd-namespace face;
`receiver_install` specializes it to every source-stock receiver of a nonblank
domain face, including when that face is exempt from ownership.

Inherited checked finite certificates are reused, not regenerated: the literal
head covers and namespace separations used by `Tile.Construction.Family.OwnedPresent`,
`Tile.Construction.Family.OwnedSpecial`, and `Tile.Construction.Family.OwnedFamAssembly`; the
frame-suffix facts in
`Tile.Construction.Family.OwnedFrame`/`Tile.Construction.Family.OwnedFrameZero`;
`Tile.Construction.Family.OwnedFrameZero.seamFork_off_odd`; and
`Tile.Construction.Family.OwnedSource.fork_faces`. Structural label-spelling and base-stock no-at
proofs are reused through `Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt` and
`Tile.Construction.Family.OwnedBaseAtClosed.baseOddNoAt_closed`.

This file adds no spelling proof, generated inventory, finite-index split,
resource override, or build claim.
-/
set_option autoImplicit false

namespace Tile.Construction.Prefix.RouteOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp)
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrame
open Tile.Construction.Family.OwnedFrameZero
open Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedSplit
open Tile.Construction.Family.OwnedPresent Tile.Construction.Family.OwnedSpecial
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Prefix.Spelling (labelSpell)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- A framed source face presents precisely the framed native label. -/
theorem route_face {turn : Fin 4} {u : PhysicalTile 3 String} {e : Direction 3}
    {l' : String} (h : Tile.Construction.Frames.Frozen.tile turn u (turnJ turn e) = some l') :
    ∃ l, u e = some l ∧ l' = Tile.Construction.Frames.Frozen.label turn l := by
  rw [tile_face] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨l, hl, rfl⟩

/-- Every domain label has the fine odd namespace, regardless of exemption. -/
theorem route_presents_odd (turn : Fin 4) (t : State × Bool × List Bool) (final : Bool)
    (X : PhysicalTile 3 String → Direction 3 → Prop) :
    Presents (HeadIn oddHeads) (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn)
      (DomRoute (srcRoute t final)) X := by
  intro u hu e _he l' hl'
  obtain ⟨l, hl, rfl⟩ := route_face hl'
  exact ((domRoute_label hu hl).2 oddPresents).append _

/-- The coarse namespace needed by the generic family assembly. -/
theorem route_presents_coarse (turn : Fin 4) (t : State × Bool × List Bool)
    (final : Bool) :
    Presents (HeadIn HOdd) (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn)
      (DomRoute (srcRoute t final)) (XRoute (srcOcc t final) (srcRoute t final)) :=
  fun u hu e he l hl => headIn_HOdd_of_oddHeads
    (route_presents_odd turn t final _ u hu e he l hl)

/-- The actual route exemption removes the launch label from presented faces. -/
theorem route_presents_noLo (turn : Fin 4) (t : State × Bool × List Bool)
    (final : Bool) :
    Presents (HeadIn (ln0H :: Hrest)) (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn)
      (DomRoute (srcRoute t final)) (XRoute (srcOcc t final) (srcRoute t final)) := by
  intro u hu e he l' hl'
  obtain ⟨l, hl, rfl⟩ := route_face hl'
  rcases g2_label_cases' hu he hl with h | ⟨_he, rfl⟩
  · exact (cons_of_rest h).append _
  · exact (cons_of_ln0 ln0_headIn).append _

/-- Any old family free of the non-launch namespace remains harmless after repair. -/
theorem route_owned_of_free (turn : Fin 4) (t : State × Bool × List Bool) (final : Bool)
    (k : Inv.Fam) (h : Free (HeadIn (ln0H :: Hrest)) (Inv.family k)) :
    FamOwned Sz (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn)
      (DomRoute (srcRoute t final)) (XRoute (srcOcc t final) (srcRoute t final)) k :=
  famOwned_of_free (route_presents_noLo turn t final)
    (free_installed_of_old (HeadIn (ln0H :: Hrest)) k h
      (fun j p _ => not_headIn_of_stemIn seam_sep_rest (seam_grammar (j + 2) p)))

/-- The landing-key family cannot receive a non-exempt route face. Its odd
HEAD edge-zero key has the wrong receiving direction in the same frame. -/
theorem route_owned_q6d (turn : Fin 4) (t : State × Bool × List Bool)
    (final : Bool) (j : Fin 4) :
    FamOwned Sz (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn)
      (DomRoute (srcRoute t final)) (XRoute (srcOcc t final) (srcRoute t final))
      (.q6d j) := by
  intro u hu e he x hx hxe hs
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hs
  rw [hl'] at hxe
  exfalso
  obtain ⟨l, hl, hfr⟩ := route_face hl'
  have hodd : HeadIn oddHeads l' :=
    route_presents_odd turn t final _ u hu e he l' hl'
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
      ⟨hx', _hkeep⟩ | ⟨j'', p, _hj, rfl, _hold⟩
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx'
    obtain ⟨s0, ⟨p, hp⟩, hlab⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i _ _ hxe
    have hcases : HeadIn Hrest l ∨
        (e = xp ∧ l = labelSpell (.north (.ln true .head 0))) :=
      g2_label_cases' hu he hl
    have hns : HeadIn (ln0H :: Hrest) l' := by
      rw [hfr]
      rcases hcases with h | ⟨_he, rfl⟩
      · exact (cons_of_rest h).append _
      · exact (cons_of_ln0 ln0_headIn).append _
    rcases hp with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · cases p
      · have h1 : HeadIn [lnE] l' := by
          rw [hlab]
          exact lnE_headIn.append _
        exact not_both lnE_sep h1 hns
      · rcases hcases with h | ⟨rfl, rfl⟩
        · rw [hfr] at hlab
          have h1 : HeadIn [ln0H] (Tile.Construction.Frames.Frozen.label turn l) := by
            rw [hlab]
            exact ln0_headIn.append _
          exact not_both ln0H_sep h1
            (headIn_mono (h.append _) (fun _ hp => List.mem_cons_of_mem _ hp))
        · rw [hfr] at hlab
          have hj : turn = j := frame_eq_of_same hlab
          subst j
          have hturn : (turnJ turn xp).opposite = turnJ turn xm :=
            (turnJ_opp turn xp).symm
          rw [hturn] at hd
          have hd' : xm = xp := by
            have hdir := hd
            rw [Equiv.symm_apply_apply] at hdir
            exact hdir
          cases hd'
    · cases p
      · have h1 : HeadIn [loE] l' := by
          rw [hlab]
          exact (loE_headIn 3).append _
        exact not_both loE_sep h1 hns
      · have h1 : HeadIn [loH] l' := by
          rw [hlab]
          exact (lo_headIn 3).append _
        exact not_both loH_sep h1 hns
  · exact seamFork_off_odd j'' p _ l'
      (by rw [hxe]; exact Option.mem_toList.mpr rfl) hodd

/-- Z10B receivers are native source tiles in the same frame. The weak no-at
fact rules out aliases with an unframed base label. -/
theorem route_owned_z10b (turn : Fin 4) (t : State × Bool × List Bool)
    (final : Bool) (j : Fin 4) :
    FamOwned Sz (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn)
      (DomRoute (srcRoute t final)) (XRoute (srcOcc t final) (srcRoute t final))
      (.z10b j) := by
  intro u hu e _he x hx hxe hs
  rw [tile_face] at hxe hs
  obtain ⟨l, hl, _hlabel⟩ :=
    Option.map_eq_some_iff.mp (Option.isSome_iff_exists.mp hs).choose_spec
  rw [hl, Option.map_some] at hxe
  obtain ⟨hnoat', hhead⟩ := domRoute_label hu hl
  have hnoat := hnoat' Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt
  have hin : HeadIn oddHeads (Tile.Construction.Frames.Frozen.label turn l) :=
    (hhead oddPresents).append _
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
      ⟨hx', _hkeep⟩ | ⟨j', p, _hj, rfl, _hold⟩
  · obtain ⟨y, hy, rfl⟩ := (z10b_stock j x).mp hx'
    by_cases hj : j = turn
    · subst j
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · exfalso
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hxe
      obtain ⟨ly, hly, hlab⟩ := Option.map_eq_some_iff.mp hxe
      by_cases h0 : turn = 0
      · rw [h0, Tile.Construction.Frames.Frozen.label_zero] at hlab
        have hj0 : j ≠ 0 := fun h => hj (h.trans h0.symm)
        exact hnoat (hlab ▸ at_mem_suffix j hj0 ly)
      · by_cases hj0 : j = 0
        · rw [hj0, Tile.Construction.Frames.Frozen.label_zero] at hlab
          have hiny : HeadIn oddHeads ly := by rw [hlab]; exact hin
          exact Tile.Construction.Family.OwnedBaseAtClosed.baseOddNoAt_closed y hy _ ly hly hiny
            (hlab ▸ at_mem_suffix turn h0 l)
        · exact hj (frame_eq_of_label hj0 h0 hlab)
  · exfalso
    exact seamFork_off_odd j' p _ _
      (by rw [hxe]; exact Option.mem_toList.mpr rfl) hin

/-- Whole-platform ownership for the actual route domain and route exemption,
with an arbitrary frozen frame and no target-code data. -/
theorem route_owned (turn : Fin 4) (t : Tile.Construction.Prefix.State.State × Bool × List Bool)
    (final : Bool) :
    Tile.Construction.Family.ExemptWorld.OwnedX Tile.Construction.Family.Owned.Sz
        (Tile.Construction.Frames.Frozen.tile turn)
      (Tile.Construction.Family.OwnedFrame.turnJ turn)
      (Tile.Construction.Family.Owned.DomRoute (Tile.Construction.Family.OwnedAssembly.srcRoute t
          final))
      (Tile.Construction.Family.Owned.XRoute (Tile.Construction.Family.OwnedAssembly.srcOcc t final)
        (Tile.Construction.Family.OwnedAssembly.srcRoute t final)) :=
  Tile.Construction.Family.OwnedFamAssembly.owned_odd_of_parts _ _ _ _ _
    (route_presents_coarse turn t final)
    (fun j => route_owned_of_free turn t final (.drp j) (drp_free j))
    (fun j => route_owned_of_free turn t final (.f j) (Tile.Construction.Family.OwnedFamF.f_free j))
    (route_owned_q6d turn t final)
    (fun j => Tile.Construction.Prefix.PrefixeTypedOwned.famOwned_q6e
        (route_presents_odd turn t final _) j
      (Tile.Construction.Prefix.PrefixeTypedOwned.repoint_holds j))
    (route_owned_z10b turn t final)

/-- Any native source-stock tile with an odd-namespace face survives P5 repair
after framing. This installation fact is independent of a route or exemption. -/
theorem install_of_odd_face (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ Sz.tileSet) (d : Direction 3) (l : String)
    (hxl : x d = some l) (hhead : HeadIn oddHeads l) :
    Tile.Construction.Frames.Frozen.tile turn x ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  change Tile.Construction.Frames.Frozen.tile turn x ∈
      Tile.Construction.Platform.TileNumbering.platform.tileSet
  apply Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock
  · exact Tile.Construction.Family.Inventory.mem_stock.mpr
      ⟨.z10b turn, (z10b_stock turn _).mpr ⟨x, hx, rfl⟩⟩
  · intro hdel
    obtain ⟨j, p, _hj, heq⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    have h1 : Tile.Construction.Frames.Frozen.tile turn x (turnJ turn d) =
        some (Tile.Construction.Frames.Frozen.label turn l) := by
      rw [tile_face, hxl]
      rfl
    rw [heq, Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork,
        Tile.Construction.Frames.Frozen.tile_apply] at h1
    obtain ⟨lf, hlf, hlab⟩ := Option.map_eq_some_iff.mp h1
    have hf := Tile.Construction.Family.OwnedSource.fork_faces p _ lf
      (by rw [hlf]; exact Option.mem_toList.mpr rfl)
    by_cases hj : j = turn
    · subst j
      exact hf.1 (Tile.Construction.Frames.Frozen.label_injective _ hlab ▸ hhead)
    · have hxat := Tile.Construction.Family.OwnedBaseAtClosed.baseOddNoAt_closed x hx _ l hxl hhead
      by_cases h0 : turn = 0
      · rw [h0, Tile.Construction.Frames.Frozen.label_zero] at hlab
        have hj0 : j ≠ 0 := fun h => hj (h.trans h0.symm)
        exact hxat (hlab ▸ at_mem_suffix j hj0 lf)
      · by_cases hj0 : j = 0
        · rw [hj0, Tile.Construction.Frames.Frozen.label_zero] at hlab
          exact hf.2 (hlab ▸ at_mem_suffix turn h0 l)
        · exact hj (frame_eq_of_label hj0 h0 hlab)

end Tile.Construction.Prefix.RouteOwnership

#check Tile.Construction.Prefix.RouteOwnership.route_owned
#check Tile.Construction.Prefix.RouteOwnership.install_of_odd_face
#print axioms Tile.Construction.Prefix.RouteOwnership.route_owned
#print axioms Tile.Construction.Prefix.RouteOwnership.install_of_odd_face
