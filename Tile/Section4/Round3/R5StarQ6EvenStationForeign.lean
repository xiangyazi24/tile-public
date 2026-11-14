/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenStationHeads
import Tile.Section4.Round3.R5StarQ6EvenPlatform
import Tile.Section4.Round3.R5StarOrientationHeads
import Tile.Section4.Round3.P5TOwnClass
import Tile.Section4.Round3.OwnedG2Present

/-!
# The installed families that carry no even-station label

`R5StarQ6EvenStationHeads.EvenNs` is the head namespace of the even Q6SER station labels
(launch port excluded).  This module shows, family by family of the installed (P5 seam-repaired)
catalogue, which tiles can present such a label in any frame:

* `foreign_free`: the seventeen schemas with a stem grammar (all but F, Q6D, Q6E, Q6ESTITCH,
  Z10B) present none, by their literal stems (`*_grammar`) and one literal comparison per stem;
* `z10b_free`: no installed Z10B tile presents one: the seed and DROP blocks spell every label
  after a literal of `SDe` (the walk of `R5StarChainPlatform` with its coarse north stem refined
  to the odd launch `…lo[o,`), the odd station spells under `OwnedZ10B.oddHeads`
  (`OwnedG2Present.oddPresents`), the odd working reset, return and seal under the core
  stems `coreE`, the two PROBE components under `P5TOwnClass.HP5`;
* `q6d_cases`: the only Q6D tile presenting one is the even ordinary HEAD of the same frame, on
  its output face, with the LN0 label;
* `stitch_rest_free`: Q6ESTITCH presents no label under `ln0E :: restE` (its only station-head
  label is the final fork's reset start `doneE`).

`Away m` (no extension of `m` is in the namespace) packages a separating stem.
No `sorry`, `axiom` or `native_decide`; every decision compares fixed literal lists.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenStationForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamGroupA
open Tile.Section4.Round3.OwnedFamGroupB
open Tile.Section4.Round3.OwnedFamRet
open Tile.Section4.Round3.OwnedFamCbp
open Tile.Section4.Round3.P5TOwnForeign (drpStems drp_grammar)
open Tile.Section4.Round3.R5StarQ6EvenStationHeads
open Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Section4.U4.Inventory.stock

/-! ## 1. Separated labels -/

/-- No right extension of `m` lies in the even station namespace. -/
def Away (m : String) : Prop := ∀ x, ¬ EvenNs (m ++ x)

theorem Away.append {m : String} (h : Away m) (y : String) : Away (m ++ y) := by
  intro x hx
  exact h (y ++ x) (by rwa [← String.append_assoc])

theorem Away.not {m : String} (h : Away m) : ¬ EvenNs m := by
  intro hm
  exact h "" (by rwa [String.append_empty])

theorem Away.label {m : String} (h : Away m) (j : Fin 4) : ¬ EvenNs (FrozenFrames.label j m) :=
  h _

theorem away_of_stemIn {P : List String} (hsep : ∀ p ∈ P, Sep p heads) {m : String}
    (h : StemIn P m) : Away m :=
  fun x => not_headIn_of_stemIn hsep (h.append x)

theorem away_of_headIn {A : List String} (hsep : ∀ a ∈ A, Sep a heads) {m : String}
    (h : HeadIn A m) : Away m := by
  obtain ⟨a, ha, hpre⟩ := h
  exact away_of_stemIn hsep (stemIn_of_prefix ha hpre)

/-! ## 2. Literal separations -/

private theorem gateStems_sep : ∀ p ∈ gateStems, Sep p heads := by decide
private theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p heads := by decide
private theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p heads := by decide
private theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p heads := by decide
private theorem fanStems_sep : ∀ p ∈ fanStems, Sep p heads := by decide
private theorem fupStems_sep : ∀ p ∈ fupStems, Sep p heads := by decide
private theorem legStems_sep : ∀ p ∈ legStems, Sep p heads := by decide
private theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p heads := by decide
private theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p heads := by decide
private theorem originSealStems_sep : ∀ p ∈ originSealStems, Sep p heads := by decide
private theorem retStems_sep : ∀ p ∈ retStems, Sep p heads := by decide
private theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p heads := by decide
private theorem seedStems_sep : ∀ p ∈ seedStems, Sep p heads := by decide
private theorem drpStems_sep : ∀ p ∈ drpStems, Sep p heads := by decide
private theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p heads := by decide

/-- The seam stems separate from the station heads. -/
theorem seamStems_sep : ∀ p ∈ seamStems, Sep p heads := by decide

/-- The odd station heads separate from the even station heads. -/
theorem oddHeads_sep : ∀ p ∈ OwnedZ10B.oddHeads, Sep p heads := by decide +kernel

/-- The PROBE heads separate from the even station heads. -/
theorem hp5_sep : ∀ p ∈ P5TOwnClass.HP5, Sep p heads := by decide +kernel

/-- The stitch stems separate from every station head but the final reset start. -/
theorem stitch_rest_sep : ∀ p ∈ stitchStems, Sep p (ln0E :: restE) := by decide

theorem seam_rest_sep : ∀ p ∈ seamStems, Sep p (ln0E :: restE) := by decide

/-! ## 3. The seventeen grammar schemas -/

/-- The schemas not settled by a stem grammar. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ | .q6eStitch _ | .q6d _ => True
  | _ => False

theorem installed_free {P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p heads) :
    Free EvenNs (InstInv.family k) :=
  free_installed_of_grammar hG hsep seamStems_sep

/-- **The other seventeen installed schemas carry no even-station label.** -/
theorem foreign_free (k : Inv.Fam) (hk : ¬ Residual k) :
    Free EvenNs (InstInv.family k) := by
  cases k with
  | bgate j => exact installed_free (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact installed_free (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact installed_free (cbp_grammar s) cbpStems_sep
  | cdprime j => exact installed_free (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact installed_free (drp_grammar j) drpStems_sep
  | f j => exact (hk trivial).elim
  | fan s => exact installed_free (fan_grammar s) fanStems_sep
  | fup s => exact installed_free (fup_grammar s) fupStems_sep
  | leg j => exact installed_free (leg_grammar j) legStems_sep
  | originGate j => exact installed_free (originGate_grammar j) originGateStems_sep
  | originProbeRace j => exact installed_free (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact installed_free (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact installed_free (originSeal_grammar j) originSealStems_sep
  | q6d j => exact (hk trivial).elim
  | q6eStitch j => exact (hk trivial).elim
  | q6e j => exact (hk trivial).elim
  | race55 j => exact installed_free (race55_grammar j) race55Stems_sep
  | ret j => exact installed_free (ret_grammar j) retStems_sep
  | retSide s j => exact installed_free (retSide_grammar s j) strippedStems_sep
  | seed => exact installed_free seed_grammar seedStems_sep
  | z10b j => exact (hk trivial).elim

/-- **Q6ESTITCH carries no label under the station heads other than `doneE`.** -/
theorem stitch_rest_free (j : Fin 4) :
    Free (HeadIn (ln0E :: restE)) (InstInv.family (.q6eStitch j)) :=
  free_installed_of_grammar (q6eStitch_grammar j) stitch_rest_sep seam_rest_sep

/-! ## 4. Z10B: seed and DROP -/

/-- The literal stems of the seed and DROP blocks (`R5StarChainPlatform.SD` with the north stem
refined to the odd launch). -/
def SDe : List String :=
  ["c43-word-", "DRP7_Q6SER_PRIVATE:", "c43-r1-DRP7:", "DRP7:", "c43-r1-B0:",
   "c43-r1-north[north17[base,lo[o,"]

theorem SDe_sep : ∀ p ∈ SDe, Sep p heads := by decide

/-- Fold the literal prefix of an unfolded spelling, peel trailing appends, find the stem. -/
macro "sde_tac" : tactic =>
  `(tactic| ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             repeat (first
               | (sd_is_append; apply StemIn.append)
               | (sd_closed_goal; exact Tile.Section4.Round3.OwnedBaseAtWalk.stemIn_of_any (by decide)))
             done))

theorem leg_stem (l : LegStructuralSource.Label) : StemIn SDe (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> dsimp only [LegStructuralSource.spell] <;> sde_tac

theorem root_stem : StemIn SDe Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  sde_tac

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Z10BStructuralSeed.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      StemIn SDe l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_stem m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Section4.Round3.Q6StructuralDropSource

theorem prefix_stem (g : String) : StemIn SDe (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · sde_tac
  · sde_tac

theorem bridge_stem (g : String) (k : Nat) : StemIn SDe (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  sde_tac

theorem oldLaunch_stem : StemIn SDe (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  sde_tac

theorem portLabel_stem : StemIn SDe DRPString.portLabel := by
  dsimp only [DRPString.portLabel]
  sde_tac

theorem private_prefix_stem (g : String) : StemIn SDe ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  sde_tac

theorem old_stem : ∀ τ ∈ Z10BStructuralDrop.oldFamily.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Z10BStructuralDrop.privateFamily.stock, ∀ (e : Direction 3)
    (l : String), τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Z10BStructuralDrop.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  rw [Z10BStructuralDrop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

/-! ## 5. Z10B: the six core components -/

/-- Stems of the odd working reset, odd return and odd seal. -/
def coreE : List String :=
  ["c43-r1-Q6SER-working-reset[", "c43-r1-reset-start[o,", "c43-r1-Q6SER-direct-return[",
   "c43-r1-Q6SER-periodic-return[", "c43-r1-Q6SEAL-odd["]

theorem coreE_sep : ∀ p ∈ coreE, Sep p heads := by decide

/-- Fold the literal prefix, peel trailing appends, find the core stem. -/
macro "core_tac" : tactic =>
  `(tactic| ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             repeat (first
               | (sd_is_append; apply StemIn.append)
               | (sd_closed_goal; exact Tile.Section4.Round3.OwnedBaseAtWalk.stemIn_of_any (by decide)))
             done))

theorem wr_stem (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3) (l : String)
    (h : Q6StructuralWorkingReset.faces r e = some l) : StemIn coreE l := by
  rcases R5StarQ6PeriodicReturnContact.wr_label_cases r e l h with ⟨m, rfl⟩ | rfl | rfl
  · dsimp only [Q6StructuralWorkingReset.namespaceReset]
    core_tac
  · dsimp only [Q6StructuralWorkingReset.resetEntry]
    core_tac
  · dsimp only [Q6StructuralWorkingReset.returnEntry]
    core_tac

theorem return_stem (p : Q6StructuralReturn.Port) : StemIn coreE (Q6StructuralReturn.spell p) := by
  cases p <;> dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;> core_tac

theorem probe_away (l : Q6StructuralProbeReader.Label) :
    Away (Q6StructuralProbeReader.labelSpell l) :=
  away_of_headIn hp5_sep (P5TOwnClass.probe_headIn l)

theorem seal_away (p : Q6StructuralSealLN.Port) : Away (Q6StructuralSealLN.spell p) := by
  cases p with
  | launch => exact probe_away _
  | _ =>
    apply away_of_stemIn coreE_sep
    dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]
    core_tac

/-- **Every face label of the Z10B core is separated.** -/
theorem core_away (y : PhysicalTile 3 String) (hy : y ∈ Z10BStructuralCore.coreFamily.stock)
    (d : Direction 3) (m : String) (h : y d = some m) : Away m := by
  rw [Z10BStructuralCore.coreFamily] at hy
  simp only [Family.stock_union, Finset.mem_union] at hy
  rcases hy with hy | hy | hy | hy | hy | hy
  · obtain ⟨s, b, q, a, ha, rfl⟩ := (Q6StructuralOddFamily.mem_stringFamily_stock_iff y).mp hy
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact away_of_headIn oddHeads_sep (OwnedG2Present.oddPresents s b q a ha d l hl)
  · obtain ⟨r, rfl, _⟩ := (Q6StructuralWorkingReset.mem_fibre_iff d m y).mp
      (Family.mem_fibre.mpr ⟨hy, h⟩)
    exact away_of_stemIn coreE_sep (wr_stem r d m h)
  · change y ∈ Q6StructuralReturn.recipe.family.stock at hy
    rw [Q6StructuralIndex.Recipe.family_stock] at hy
    obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_stock_iff y).mp hy
    change (Q6StructuralReturn.typedFaces r d).map Q6StructuralReturn.spell = some m at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact away_of_stemIn coreE_sep (return_stem p)
  · obtain ⟨r, rfl⟩ := (Q6StructuralSealLN.mem_stock_iff y).mp hy
    change (Q6StructuralSealLN.typedFaces r d).map Q6StructuralSealLN.spell = some m at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_away p
  · exact away_of_headIn hp5_sep (P5TOwnClass.station_headIn y hy d m h)
  · exact away_of_headIn hp5_sep (P5TOwnClass.reset_headIn y hy d m h)

/-- **Every face label of the Z10B source base is separated.** -/
theorem base_away (y : PhysicalTile 3 String) (hy : y ∈ Z10BStructural.base.stock)
    (d : Direction 3) (m : String) (h : y d = some m) : Away m := by
  rcases (Z10BStructural.mem_base_stock y).mp hy with hy' | hy' | hy'
  · exact away_of_stemIn SDe_sep (seed_stem y hy' d m h)
  · exact away_of_stemIn SDe_sep (drop_stem y hy' d m h)
  · exact core_away y hy' d m h

/-- **No installed Z10B tile presents an even-station label**, in any frame. -/
theorem z10b_free (j : Fin 4) : Free EvenNs (InstInv.family (.z10b j)) := by
  apply free_installed_of_old EvenNs (.z10b j)
  · intro x hx d ℓ hℓ
    rw [P5TOwnPlatform.z10b_stock] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [FrozenFrames.tile_apply] at hℓ
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hℓ
    exact (base_away y hy _ m hm).label j
  · intro j' p _
    exact not_headIn_of_stemIn seamStems_sep (seam_grammar (j' + 2) p)

/-! ## 6. Q6D -/

theorem odd_input_away : Away (R5StarOrientationHeads.inputLabel true) :=
  away_of_stemIn (P := [R5StarOrientationHeads.inputLabel true]) (by decide)
    (StemIn.lit (List.mem_singleton_self _))

theorem odd_output_away : Away (R5StarOrientationHeads.outputLabel true) :=
  away_of_stemIn (P := [R5StarOrientationHeads.outputLabel true]) (by decide)
    (StemIn.lit (List.mem_singleton_self _))

/-- **The only installed Q6D tile presenting an even-station label is the even ordinary HEAD of
the same frame, on its output face, with the framed LN0 label.** -/
theorem q6d_cases (j : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ (P5SeamRepair.r5InventorySeam.family (.q6d j)).stock) (d : Direction 3)
    (ℓ : String) (hd : x d = some ℓ) (hns : EvenNs ℓ) :
    x = ordinaryHead false j ∧ d = R5StarOrientationHeads.output j ∧
      ℓ = FrozenFrames.label j (R5StarOrientationHeads.outputLabel false) := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx
  obtain ⟨p, hp⟩ := R5StarOrientationHeads.seam_generator_coverage j i
  rw [hp] at hd ⊢
  have hn : ordinaryHead p j d ≠ none := by
    rw [hd]
    exact Option.some_ne_none _
  rcases R5StarOrientationHeads.support p j d hn with rfl | rfl
  · rw [R5StarOrientationHeads.input_face] at hd
    have hl := (Option.some.inj hd).symm
    subst hl
    exfalso
    cases p with
    | false => exact lo_not_evenNs 3 _ hns
    | true => exact odd_input_away.label j hns
  · rw [R5StarOrientationHeads.output_face] at hd
    have hl := (Option.some.inj hd).symm
    subst hl
    cases p with
    | false => exact ⟨rfl, rfl, rfl⟩
    | true => exact (odd_output_away.label j hns).elim

end Tile.Section4.Round3.R5StarQ6EvenStationForeign

#print axioms Tile.Section4.Round3.R5StarQ6EvenStationForeign.foreign_free
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationForeign.stitch_rest_free
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationForeign.z10b_free
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationForeign.q6d_cases
