/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenStationHeads
import Tile.Construction.Prefix.EvenPlatform
import Tile.Construction.Orientation.Heads
import Tile.Construction.FrameZero.ProbeTailOwnClass
import Tile.Construction.FrameZero.ProbeTailOwnBase
import Tile.Construction.Family.OwnedPresent

/-!
# The installed families that carry no even-station label

`Tile.Construction.Prefix.EvenStationHeads.EvenNs` is the head namespace of the even Q6SER station
labels (launch port excluded).  This module shows, family by family of the installed (P5
seam-repaired) catalogue, which tiles can present such a label in any frame:

* `foreign_free`: the seventeen schemas with a stem grammar (all but F, Q6D, Q6E, Q6ESTITCH,
  Z10B) present none, by their literal stems (`*_grammar`) and one literal comparison per stem;
* `z10b_free`: no installed Z10B tile presents one: the seed and DROP blocks spell every label
  after a literal of `SDe` (the walk of `Tile.Construction.Chain.Platform` with its coarse north
  stem refined to the odd launch `…lo[o,`), the odd station spells under
  `Tile.Construction.Family.OwnedFrameZero.oddHeads`
  (`Tile.Construction.Family.OwnedPresent.oddPresents`), the odd working reset, return and seal
  under the core stems `coreE`, the two PROBE components under
  `Tile.Construction.FrameZero.ProbeTailOwnClass.HP5`;
* `q6d_cases`: the only Q6D tile presenting one is the even ordinary HEAD of the same frame, on
  its output face, with the LN0 label;
* `stitch_rest_free`: Q6ESTITCH presents no label under `ln0E :: restE` (its only station-head
  label is the final fork's reset start `doneE`).

`Away m` (no extension of `m` is in the namespace) packages a separating stem.
No `sorry`, `axiom` or `native_decide`; every decision compares fixed literal stems with the
station heads generated from the even spelling grammar
(`Tile.Construction.Prefix.EvenStationHeads.headsChars`), except `oddHeads_sep` and `hp5_sep`, which
range over the literal lists `Tile.Construction.Family.OwnedFrameZero.oddHeads` and
`Tile.Construction.FrameZero.ProbeTailOwnClass.HP5`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA
open Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet
open Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems drp_grammar)
open Tile.Construction.Prefix.EvenStationHeads
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-! ## 1. Separated labels -/

/-- No right extension of `m` lies in the even station namespace. -/
def Away (m : String) : Prop := ∀ x, ¬ EvenNs (m ++ x)

theorem Away.append {m : String} (h : Away m) (y : String) : Away (m ++ y) := by
  intro x hx
  exact h (y ++ x) (by rwa [← String.append_assoc])

theorem Away.not {m : String} (h : Away m) : ¬ EvenNs m := by
  intro hm
  exact h "" (by rwa [String.append_empty])

theorem Away.label {m : String} (h : Away m) (j : Fin 4) : ¬ EvenNs
    (Tile.Construction.Frames.Frozen.label j m) :=
  h _

theorem away_of_stemIn {P : List String} (hsep : ∀ p ∈ P, Sep p heads) {m : String}
    (h : StemIn P m) : Away m :=
  fun x => not_headIn_of_stemIn hsep (h.append x)

theorem away_of_headIn {A : List String} (hsep : ∀ a ∈ A, Sep a heads) {m : String}
    (h : HeadIn A m) : Away m := by
  obtain ⟨a, ha, hpre⟩ := h
  exact away_of_stemIn hsep (stemIn_of_prefix ha hpre)

/-! ## 2. Literal separations -/

/-- Each stem list against the generated heads
(`Tile.Construction.Prefix.EvenStationHeads.headsChars`). -/
private theorem gateStems_charSep : ∀ p ∈ gateStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem gateSideStems_charSep : ∀ p ∈ gateSideStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem cbpStems_charSep : ∀ p ∈ cbpStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem cdprimeStems_charSep : ∀ p ∈ cdprimeStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem fanStems_charSep : ∀ p ∈ fanStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem fupStems_charSep : ∀ p ∈ fupStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem legStems_charSep : ∀ p ∈ legStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem originGateStems_charSep : ∀ p ∈ originGateStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem originTagStems_charSep : ∀ p ∈ originTagStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem originSealStems_charSep : ∀ p ∈ originSealStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem retStems_charSep : ∀ p ∈ retStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem strippedStems_charSep : ∀ p ∈ strippedStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem seedStems_charSep : ∀ p ∈ seedStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem drpStems_charSep : ∀ p ∈ drpStems, CharSepIn headsChars p.toList := by
  decide +kernel
private theorem race55Stems_charSep : ∀ p ∈ race55Stems, CharSepIn headsChars p.toList := by
  decide +kernel

private theorem gateStems_sep : ∀ p ∈ gateStems, Sep p heads := sep_heads_all gateStems_charSep
private theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p heads :=
  sep_heads_all gateSideStems_charSep
private theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p heads := sep_heads_all cbpStems_charSep
private theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p heads :=
  sep_heads_all cdprimeStems_charSep
private theorem fanStems_sep : ∀ p ∈ fanStems, Sep p heads := sep_heads_all fanStems_charSep
private theorem fupStems_sep : ∀ p ∈ fupStems, Sep p heads := sep_heads_all fupStems_charSep
private theorem legStems_sep : ∀ p ∈ legStems, Sep p heads := sep_heads_all legStems_charSep
private theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p heads :=
  sep_heads_all originGateStems_charSep
private theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p heads :=
  sep_heads_all originTagStems_charSep
private theorem originSealStems_sep : ∀ p ∈ originSealStems, Sep p heads :=
  sep_heads_all originSealStems_charSep
private theorem retStems_sep : ∀ p ∈ retStems, Sep p heads := sep_heads_all retStems_charSep
private theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p heads :=
  sep_heads_all strippedStems_charSep
private theorem seedStems_sep : ∀ p ∈ seedStems, Sep p heads := sep_heads_all seedStems_charSep
private theorem drpStems_sep : ∀ p ∈ drpStems, Sep p heads := sep_heads_all drpStems_charSep
private theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p heads :=
  sep_heads_all race55Stems_charSep

private theorem seamStems_charSep : ∀ p ∈ seamStems, CharSepIn headsChars p.toList := by
  decide +kernel

/-- The seam stems separate from the station heads. -/
theorem seamStems_sep : ∀ p ∈ seamStems, Sep p heads := sep_heads_all seamStems_charSep

/-- The odd station heads, by their grammar
(`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`), against the even station heads. -/
private theorem oddHeadsL_charSep :
    ∀ c ∈ Tile.Construction.Prefix.NorthStationHeads.oddHeadsL, CharSepIn headsChars c := by
  decide +kernel

/-- The odd station heads separate from the even station heads. -/
theorem oddHeads_sep : ∀ p ∈ Tile.Construction.Family.OwnedFrameZero.oddHeads, Sep p heads :=
    fun _ hp =>
  sep_heads (oddHeadsL_charSep _ (Tile.Construction.Prefix.NorthStationHeads.mem_of_map
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList hp))

/-- The PROBE heads by their grammar and the reset heads
(`Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c`), against the even station heads. -/
private theorem hp5c_charSep : ∀ c ∈ Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c,
    CharSepIn headsChars c := by
  decide +kernel

/-- The PROBE heads separate from the even station heads. -/
theorem hp5_sep : ∀ p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HP5, Sep p heads :=
    fun _ hp =>
  sep_heads (hp5c_charSep _ (Tile.Construction.FrameZero.ProbeTailOwnBase.mem_HP5c hp))

private theorem stitch_rest_charSep : ∀ p ∈ stitchStems, CharSepIn (ln0C :: restC) p.toList := by
  decide +kernel

private theorem seam_rest_charSep : ∀ p ∈ seamStems, CharSepIn (ln0C :: restC) p.toList := by
  decide +kernel

/-- The stitch stems separate from every station head but the final reset start. -/
theorem stitch_rest_sep : ∀ p ∈ stitchStems, Sep p (ln0E :: restE) :=
  sep_rest_all stitch_rest_charSep

theorem seam_rest_sep : ∀ p ∈ seamStems, Sep p (ln0E :: restE) := sep_rest_all seam_rest_charSep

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

/-- The literal stems of the seed and DROP blocks (`Tile.Construction.Chain.Platform.SD` with the
north stem refined to the odd launch). -/
def SDe : List String :=
  ["c43-word-", "DRP7_Q6SER_PRIVATE:", "c43-r1-DRP7:", "DRP7:", "c43-r1-B0:",
   "c43-r1-north[north17[base,lo[o,"]

private theorem SDe_charSep : ∀ p ∈ SDe, CharSepIn headsChars p.toList := by decide +kernel

theorem SDe_sep : ∀ p ∈ SDe, Sep p heads := sep_heads_all SDe_charSep

/-- Fold the literal prefix of an unfolded spelling, peel trailing appends, find the stem. -/
macro "sde_tac" : tactic =>
  `(tactic| ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             repeat (first
               | (sd_is_append; apply StemIn.append)
               | (sd_closed_goal
                  exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide)))
             done))

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn SDe (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> sde_tac

theorem root_stem : StemIn SDe Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  sde_tac

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn SDe l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn SDe (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · sde_tac
  · sde_tac

theorem bridge_stem (g : String) (k : Nat) : StemIn SDe (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  sde_tac

theorem oldLaunch_stem : StemIn SDe (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  sde_tac

theorem portLabel_stem : StemIn SDe Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  sde_tac

theorem private_prefix_stem (g : String) : StemIn SDe ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  sde_tac

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

/-! ## 5. Z10B: the six core components -/

/-- Stems of the odd working reset, odd return and odd seal. -/
def coreE : List String :=
  ["c43-r1-Q6SER-working-reset[", "c43-r1-reset-start[o,", "c43-r1-Q6SER-direct-return[",
   "c43-r1-Q6SER-periodic-return[", "c43-r1-Q6SEAL-odd["]

private theorem coreE_charSep : ∀ p ∈ coreE, CharSepIn headsChars p.toList := by decide +kernel

theorem coreE_sep : ∀ p ∈ coreE, Sep p heads := sep_heads_all coreE_charSep

/-- Fold the literal prefix, peel trailing appends, find the core stem. -/
macro "core_tac" : tactic =>
  `(tactic| ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             repeat (first
               | (sd_is_append; apply StemIn.append)
               | (sd_closed_goal
                  exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide)))
             done))

theorem wr_stem (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : StemIn coreE l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l h with
      ⟨m, rfl⟩ | rfl | rfl
  · dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
    core_tac
  · dsimp only [Tile.Construction.Prefix.WorkingReset.resetEntry]
    core_tac
  · dsimp only [Tile.Construction.Prefix.WorkingReset.returnEntry]
    core_tac

theorem return_stem (p : Tile.Construction.Prefix.Return.Port) :
    StemIn coreE (Tile.Construction.Prefix.Return.spell p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> core_tac

theorem probe_away (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Away (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  away_of_headIn hp5_sep (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)

theorem seal_away (p : Tile.Construction.Prefix.SealLN.Port) :
    Away (Tile.Construction.Prefix.SealLN.spell p) := by
  cases p with
  | launch => exact probe_away _
  | _ =>
    apply away_of_stemIn coreE_sep
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    core_tac

/-- **Every face label of the Z10B core is separated.** -/
theorem core_away (y : PhysicalTile 3 String) (hy : y ∈
    Tile.Construction.FrameZero.Core.coreFamily.stock)
    (d : Direction 3) (m : String) (h : y d = some m) : Away m := by
  rw [Tile.Construction.FrameZero.Core.coreFamily] at hy
  simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hy
  rcases hy with hy | hy | hy | hy | hy | hy
  · obtain ⟨s, b, q, a, ha, rfl⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff
      y).mp hy
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact away_of_headIn oddHeads_sep (Tile.Construction.Family.OwnedPresent.oddPresents s b q a ha
        d l hl)
  · obtain ⟨r, rfl, _⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff d m y).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, h⟩)
    exact away_of_stemIn coreE_sep (wr_stem r d m h)
  · change y ∈ Tile.Construction.Prefix.Return.recipe.family.stock at hy
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at hy
    obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff y).mp hy
    change (Tile.Construction.Prefix.Return.typedFaces r d).map
        Tile.Construction.Prefix.Return.spell = some m at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact away_of_stemIn coreE_sep (return_stem p)
  · obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff y).mp hy
    change (Tile.Construction.Prefix.SealLN.typedFaces r d).map
        Tile.Construction.Prefix.SealLN.spell = some m at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_away p
  · exact away_of_headIn hp5_sep (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn y hy
      d m h)
  · exact away_of_headIn hp5_sep (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn y hy d
      m h)

/-- **Every face label of the Z10B source base is separated.** -/
theorem base_away (y : PhysicalTile 3 String) (hy : y ∈
    Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (d : Direction 3) (m : String) (h : y d = some m) : Away m := by
  rcases (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mp hy with hy' | hy' | hy'
  · exact away_of_stemIn SDe_sep (seed_stem y hy' d m h)
  · exact away_of_stemIn SDe_sep (drop_stem y hy' d m h)
  · exact core_away y hy' d m h

/-- **No installed Z10B tile presents an even-station label**, in any frame. -/
theorem z10b_free (j : Fin 4) : Free EvenNs (InstInv.family (.z10b j)) := by
  apply free_installed_of_old EvenNs (.z10b j)
  · intro x hx d ℓ hℓ
    rw [Tile.Construction.Probe.TailOwnPlatform.z10b_stock] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [Tile.Construction.Frames.Frozen.tile_apply] at hℓ
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hℓ
    exact (base_away y hy _ m hm).label j
  · intro j' p _
    exact not_headIn_of_stemIn seamStems_sep (seam_grammar (j' + 2) p)

/-! ## 6. Q6D -/

private theorem odd_input_charSep :
    ∀ p ∈ [Tile.Construction.Orientation.Heads.inputLabel true], CharSepIn headsChars p.toList := by
  decide +kernel

private theorem odd_output_charSep :
    ∀ p ∈ [Tile.Construction.Orientation.Heads.outputLabel true],
        CharSepIn headsChars p.toList := by
  decide +kernel

theorem odd_input_away : Away (Tile.Construction.Orientation.Heads.inputLabel true) :=
  away_of_stemIn (sep_heads_all odd_input_charSep) (StemIn.lit (List.mem_singleton_self _))

theorem odd_output_away : Away (Tile.Construction.Orientation.Heads.outputLabel true) :=
  away_of_stemIn (sep_heads_all odd_output_charSep) (StemIn.lit (List.mem_singleton_self _))

/-- **The only installed Q6D tile presenting an even-station label is the even ordinary HEAD of
the same frame, on its output face, with the framed LN0 label.** -/
theorem q6d_cases (j : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d j)).stock)
        (d : Direction 3)
    (ℓ : String) (hd : x d = some ℓ) (hns : EvenNs ℓ) :
    x = ordinaryHead false j ∧ d = Tile.Construction.Orientation.Heads.output j ∧
      ℓ = Tile.Construction.Frames.Frozen.label j (Tile.Construction.Orientation.Heads.outputLabel
          false) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  obtain ⟨p, hp⟩ := Tile.Construction.Orientation.Heads.seam_generator_coverage j i
  rw [hp] at hd ⊢
  have hn : ordinaryHead p j d ≠ none := by
    rw [hd]
    exact Option.some_ne_none _
  rcases Tile.Construction.Orientation.Heads.support p j d hn with rfl | rfl
  · rw [Tile.Construction.Orientation.Heads.input_face] at hd
    have hl := (Option.some.inj hd).symm
    subst hl
    exfalso
    cases p with
    | false => exact lo_not_evenNs 3 _ hns
    | true => exact odd_input_away.label j hns
  · rw [Tile.Construction.Orientation.Heads.output_face] at hd
    have hl := (Option.some.inj hd).symm
    subst hl
    cases p with
    | false => exact ⟨rfl, rfl, rfl⟩
    | true => exact (odd_output_away.label j hns).elim

end Tile.Construction.Prefix.EvenStationForeign

#print axioms Tile.Construction.Prefix.EvenStationForeign.foreign_free
#print axioms Tile.Construction.Prefix.EvenStationForeign.stitch_rest_free
#print axioms Tile.Construction.Prefix.EvenStationForeign.z10b_free
#print axioms Tile.Construction.Prefix.EvenStationForeign.q6d_cases
