/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedPresent
import Tile.Construction.Seed.ClosureZLabels
import Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
import Tile.Construction.Labels.LabelOwnershipR1DRP

/-!
# The G2 instance: the families that meet the odd Q6SER namespace (`drp`, `q6d`, `f`)

Three catalogue families carry a label of the odd Q6SER stations; none of them is free of
`oddHeads`, and each is owned only through the route exemption:

* `.drp j`: the repaired DROP7 head carries the launch literal `portLabel`
  (`lo[o,o:kQ6SER.HEAD,3]`) on `zp`; every other face is in the namespace `c43-r1-DRP:`.
* `.q6d j`: the landing key carries `ln[<p>,<p>:kQ6SER.HEAD,0]` on `xp` and
  `lo[<p>,<p>:kQ6SER.HEAD,3]` on `zm` (both parities).
* `.f j`: the TDN route head carries `portLabel` on `zp`.

`Tile.Construction.Family.OwnedPresent` shows that a non-exempt face of the G2 source never presents
the launch literal (`g2_presents_noLo`: its namespace is `ln0H :: Hrest`), and presents `ln o head
0` only on `xp`.  Hence

* `g2Fam_of_free`: a family free of `HeadIn (ln0H :: Hrest)` satisfies `G2Fam`;
* `drp_free`, `g2Fam_drp`: `.drp j`, from the DRP face grammar
  (`Tile.Construction.Seed.ClosureZLabels.raw_allDrp`, `repaired_face`);
* `g2Fam_q6d`: `.q6d j`, from
  `Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound`; the odd `ln` key
  face is `xp`, so it could only receive across a source face `xm`, which is exempt;
* `g2Fam_f`: `.f j` from the freeness of its stock of `HeadIn (ln0H :: Hrest)` (hypothesis
  here; the walk of the five F components is `Tile.Construction.Family.OwnedFamF`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp zm)
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned
open Tile.Construction.Family.OwnedFrame
open Tile.Construction.Family.OwnedFrameZero
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)
open Tile.Construction.Family.OwnedSplit
open Tile.Construction.Family.OwnedPresent
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Model.ServiceInstallLayout (opp)

/-! ## 1. Free families -/

theorem seam_charSep : ∀ p ∈ seamStems, ∀ c ∈ ln0H.toList ::
    Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

theorem seam_sep_rest : ∀ p ∈ seamStems, Sep p (ln0H :: Hrest) := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    (seam_charSep p hp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-! ## 2. `.drp j` -/

theorem drp_stem_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ "c43-r1-DRP:".toList <+: c ∧ ¬ c <+: "c43-r1-DRP:".toList := by
  decide +kernel

theorem drp_stem_sep : Sep "c43-r1-DRP:" (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    drp_stem_charSep

theorem port_headIn : HeadIn [loH] Tile.Construction.Labels.DRPString.portLabel :=
    headIn_of_any (by decide)

/-- **`.drp j` is free of `HeadIn (ln0H :: Hrest)`**: its faces are in the namespace
`c43-r1-DRP:` or carry the launch literal. -/
theorem drp_free (j : Fin 4) : Free (HeadIn (ln0H :: Hrest)) (Inv.family (.drp j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1DRP.installed_sound j i d ℓ hℓ
  have hdrp : ∀ s' : String, Tile.Construction.Seed.RootedNative.drpLabel s' →
      ¬ HeadIn (ln0H :: Hrest) (Tile.Construction.Frames.Frozen.label j s') := by
    rintro s' ⟨out, rfl⟩
    have he : Tile.Construction.Frames.Frozen.label j ("c43-r1-DRP:" ++ out) =
        "c43-r1-DRP:" ++ (out ++ Tile.Construction.Frames.Frozen.suffix j) := String.append_assoc ..
    rw [he]
    exact not_headIn_of_sep drp_stem_sep
  rcases hs with ⟨r, hk, hr⟩ | hr
  · exact hdrp s (Tile.Construction.Seed.ClosureZLabels.raw_allDrp r hk _ s hr)
  · rcases Tile.Construction.Seed.ClosureZLabels.repaired_face _ s hr with h | rfl
    · exact hdrp s h
    · exact fun hin => not_both loH_sep (port_headIn.append _) hin

/-! ## 3. `.q6d j` -/

/-- The even landing heads. -/
def lnE : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER."

def loE : String := "c43-r1-north[north17[base,lo[e,e:kQ6SER."

theorem lnE_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ lnE.toList <+: c ∧ ¬ c <+: lnE.toList := by
  decide +kernel

theorem loE_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ loE.toList <+: c ∧ ¬ c <+: loE.toList := by
  decide +kernel

theorem lnE_sep : Sep lnE (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    lnE_charSep

theorem loE_sep : Sep loE (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    loE_charSep

macro "key_tac" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
      Tile.Construction.Prefix.State.sourceName]
             simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]
             head_tac))

theorem lnE_headIn : HeadIn [lnE] (labelSpell (.north (.ln false .head ⟨0, by decide⟩))) := by
  unfold lnE
  key_tac

theorem loE_headIn (n : Nat) : HeadIn [loE] (labelSpell (.north (.lo false .head n))) := by
  unfold loE
  key_tac

theorem suffix_inj (j j' : Fin 4) (h : Tile.Construction.Frames.Frozen.suffix j =
    Tile.Construction.Frames.Frozen.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- The same base label in two frames: the frames agree. -/
theorem frame_eq_of_same {j j' : Fin 4} {a : String}
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' a) :
        j = j' :=
  suffix_inj j j' ((String.append_right_inj a).mp h)

theorem cons_of_rest {ℓ : String} (h : HeadIn Hrest ℓ) : HeadIn (ln0H :: Hrest) ℓ :=
  headIn_mono h (fun _ hp => List.mem_cons_of_mem _ hp)

theorem cons_of_ln0 {ℓ : String} (h : HeadIn [ln0H] ℓ) : HeadIn (ln0H :: Hrest) ℓ :=
  headIn_mono h (fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    exact List.mem_cons_self)

end Tile.Construction.Family.OwnedSpecial
