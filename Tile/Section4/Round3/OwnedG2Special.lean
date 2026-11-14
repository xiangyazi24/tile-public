/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedG2Present
import Tile.Section4.Round3.R5SeedClosureZLabels
import Tile.Section4.U4.R5LabelOwnershipR1Q6D
import Tile.Section4.U4.R5LabelOwnershipR1DRP

/-!
# The G2 instance: the families that meet the odd Q6SER namespace (`drp`, `q6d`, `f`)

Three catalogue families carry a label of the odd Q6SER stations; none of them is free of
`oddHeads`, and each is owned only through the route exemption:

* `.drp j`: the repaired DROP7 head carries the launch literal `portLabel`
  (`lo[o,o:kQ6SER.HEAD,3]`) on `zp`; every other face is in the namespace `c43-r1-DRP:`.
* `.q6d j`: the landing key carries `ln[<p>,<p>:kQ6SER.HEAD,0]` on `xp` and
  `lo[<p>,<p>:kQ6SER.HEAD,3]` on `zm` (both parities).
* `.f j`: the TDN route head carries `portLabel` on `zp`.

`OwnedG2Present` shows that a non-exempt face of the G2 source never presents the launch
literal (`g2_presents_noLo`: its namespace is `ln0H :: Hrest`), and presents `ln o head 0` only
on `xp`.  Hence

* `g2Fam_of_free`: a family free of `HeadIn (ln0H :: Hrest)` satisfies `G2Fam`;
* `drp_free`, `g2Fam_drp`: `.drp j`, from the DRP face grammar
  (`R5SeedClosureZLabels.raw_allDrp`, `repaired_face`);
* `g2Fam_q6d`: `.q6d j`, from `R5LabelOwnershipR1Q6D.q6d_installed_sound`; the odd `ln` key
  face is `xp`, so it could only receive across a source face `xm`, which is exempt;
* `g2Fam_f`: `.f j` from the freeness of its stock of `HeadIn (ln0H :: Hrest)` (hypothesis
  here; the walk of the five F components is `OwnedFamF`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedG2Special

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock
  Tile.Section4.U4.P5SeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp zm)
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedAssembly
open Tile.Section4.Round3.OwnedG2
open Tile.Section4.Round3.OwnedFrame
open Tile.Section4.Round3.OwnedZ10B
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamOddHeads (headIn_of_any)
open Tile.Section4.Round3.OwnedG2Split
open Tile.Section4.Round3.OwnedG2Present
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.Q6StructuralSpelling
open Tile.Section4.Round3.R5ServiceInstallLayout (opp)

/-! ## 1. Free families -/

theorem seam_sep_rest : ∀ p ∈ seamStems, Sep p (ln0H :: Hrest) := by decide

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- **A family whose v7g stock is free of `HeadIn (ln0H :: Hrest)` satisfies the G2 family
law** (the launch literal `loH` is allowed on its faces). -/
theorem g2Fam_of_free {k : Inv.Fam} (h : Free (HeadIn (ln0H :: Hrest)) (Inv.family k)) :
    G2Fam D k := fun b s t final =>
  famOwned_of_free (g2_presents_noLo D b s t final)
    (free_installed_of_old (HeadIn (ln0H :: Hrest)) k h
      (fun j p _ => not_headIn_of_stemIn seam_sep_rest (seam_grammar (j + 2) p)))

/-- **`.f j`**, from the freeness of its stock. -/
theorem g2Fam_f (hf : ∀ j, Free (HeadIn (ln0H :: Hrest)) (Inv.family (.f j))) (j : Fin 4) :
    G2Fam D (.f j) :=
  g2Fam_of_free D (hf j)

/-! ## 2. `.drp j` -/

theorem drp_stem_sep : Sep "c43-r1-DRP:" (ln0H :: Hrest) := by decide

theorem port_headIn : HeadIn [loH] DRPString.portLabel := headIn_of_any (by decide)

/-- **`.drp j` is free of `HeadIn (ln0H :: Hrest)`**: its faces are in the namespace
`c43-r1-DRP:` or carry the launch literal. -/
theorem drp_free (j : Fin 4) : Free (HeadIn (ln0H :: Hrest)) (Inv.family (.drp j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx
  obtain ⟨s, hs, rfl⟩ := R5LabelOwnershipR1DRP.installed_sound j i d ℓ hℓ
  have hdrp : ∀ s' : String, R5SeedRootedNative.drpLabel s' →
      ¬ HeadIn (ln0H :: Hrest) (FrozenFrames.label j s') := by
    rintro s' ⟨out, rfl⟩
    have he : FrozenFrames.label j ("c43-r1-DRP:" ++ out) =
        "c43-r1-DRP:" ++ (out ++ FrozenFrames.suffix j) := String.append_assoc ..
    rw [he]
    exact not_headIn_of_sep drp_stem_sep
  rcases hs with ⟨r, hk, hr⟩ | hr
  · exact hdrp s (R5SeedClosureZLabels.raw_allDrp r hk _ s hr)
  · rcases R5SeedClosureZLabels.repaired_face _ s hr with h | rfl
    · exact hdrp s h
    · exact fun hin => not_both loH_sep (port_headIn.append _) hin

theorem g2Fam_drp (j : Fin 4) : G2Fam D (.drp j) := g2Fam_of_free D (drp_free j)

/-! ## 3. `.q6d j` -/

/-- The even landing heads. -/
def lnE : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER."

def loE : String := "c43-r1-north[north17[base,lo[e,e:kQ6SER."

theorem lnE_sep : Sep lnE (ln0H :: Hrest) := by decide

theorem loE_sep : Sep loE (ln0H :: Hrest) := by decide

macro "key_tac" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
      Tile.Section4.Round3.Q6StructuralState.sourceName]
             simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]
             head_tac))

theorem lnE_headIn : HeadIn [lnE] (labelSpell (.north (.ln false .head ⟨0, by decide⟩))) := by
  unfold lnE
  key_tac

theorem loE_headIn (n : Nat) : HeadIn [loE] (labelSpell (.north (.lo false .head n))) := by
  unfold loE
  key_tac

theorem suffix_inj (j j' : Fin 4) (h : FrozenFrames.suffix j = FrozenFrames.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- The same base label in two frames: the frames agree. -/
theorem frame_eq_of_same {j j' : Fin 4} {a : String}
    (h : FrozenFrames.label j a = FrozenFrames.label j' a) : j = j' :=
  suffix_inj j j' ((String.append_right_inj a).mp h)

theorem cons_of_rest {ℓ : String} (h : HeadIn Hrest ℓ) : HeadIn (ln0H :: Hrest) ℓ :=
  headIn_mono h (fun _ hp => List.mem_cons_of_mem _ hp)

theorem cons_of_ln0 {ℓ : String} (h : HeadIn [ln0H] ℓ) : HeadIn (ln0H :: Hrest) ℓ :=
  headIn_mono h (fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    exact List.mem_cons_self)

/-- **`.q6d j`**: the landing key receives nothing from a non-exempt face of the G2 source. -/
theorem g2Fam_q6d (j : Fin 4) : G2Fam D (.q6d j) := by
  intro b s t final u hu e he x hx hxe hs
  obtain ⟨ℓ', hℓ'⟩ := Option.isSome_iff_exists.mp hs
  rw [hℓ'] at hxe
  exfalso
  obtain ⟨ℓ, hℓ, hfr⟩ := g2_face D hℓ'
  have hodd : HeadIn oddHeads ℓ' := g2_presents_odd D b s t final _ u hu e he ℓ' hℓ'
  rcases R5ExemptWorld.mem_installed_family_cases hx with ⟨hx', -⟩ | ⟨j'', p, -, rfl, -⟩
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx'
    obtain ⟨s0, ⟨p, hp⟩, hl⟩ := R5LabelOwnershipR1Q6D.q6d_installed_sound j i _ _ hxe
    have hcases : HeadIn Hrest ℓ ∨ (e = xp ∧ ℓ = labelSpell (.north (.ln true .head 0))) :=
      g2_label_cases' hu he hℓ
    have hns : HeadIn (ln0H :: Hrest) ℓ' := by
      rw [hfr]
      rcases hcases with h | ⟨-, rfl⟩
      · exact (cons_of_rest h).append _
      · exact (cons_of_ln0 ln0_headIn).append _
    rcases hp with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · cases p
      · have h1 : HeadIn [lnE] ℓ' := by rw [hl]; exact lnE_headIn.append _
        exact not_both lnE_sep h1 hns
      · rcases hcases with h | ⟨rfl, rfl⟩
        · rw [hfr] at hl
          have h1 : HeadIn [ln0H] (FrozenFrames.label (opp s) ℓ) := by
            rw [hl]; exact ln0_headIn.append _
          exact not_both ln0H_sep h1
            (headIn_mono (h.append _) (fun _ hp => List.mem_cons_of_mem _ hp))
        · rw [hfr] at hl
          have hj : opp s = j := frame_eq_of_same hl
          subst hj
          have hσ : (σW D b s xp).opposite = turnJ (opp s) xm := (turnJ_opp (opp s) xp).symm
          rw [hσ] at hd
          have hd' : xm = xp := by
            have := hd
            rw [Equiv.symm_apply_apply] at this
            exact this
          exact absurd hd' (by decide)
    · cases p
      · have h1 : HeadIn [loE] ℓ' := by rw [hl]; exact (loE_headIn 3).append _
        exact not_both loE_sep h1 hns
      · have h1 : HeadIn [loH] ℓ' := by rw [hl]; exact (lo_headIn 3).append _
        exact not_both loH_sep h1 hns
  · exact seamFork_off_odd j'' p _ ℓ' (by rw [hxe]; exact Option.mem_toList.mpr rfl) hodd

end Tile.Section4.Round3.OwnedG2Special

#print axioms Tile.Section4.Round3.OwnedG2Special.g2Fam_of_free
#print axioms Tile.Section4.Round3.OwnedG2Special.g2Fam_drp
#print axioms Tile.Section4.Round3.OwnedG2Special.g2Fam_q6d
