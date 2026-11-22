/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.ClosureZLabels
public import Tile.Construction.Seed.ForeignLabelCensusFrameZero
public import Tile.Construction.Prefix.EvenSourceLabels
import all Init.Data.Repr

@[expose] public section


/-!
# Presenters by family alphabet (board input 3, per-slot `ParentSafe`)

`R5PresenterClassify.ParentSafe F (presenter S seedClosure)` for a slot family `F` follows
from `NoPresenter` (no advertised tile is a presenter) or from `OverEntry` (every advertised
presenter sits over the entry need).  Both only need to know *which tiles of the alphabet
can be presenters at all*.  This file answers that question at the level of the installed
inventory families (`Tile.Construction.Labels.Inventory.r5Inventory.family f`, built by
`Tile.Construction.Labels.PartialCatalog`), independently of the open slot data `fam`, using the
`+z` grammar `ZLabel` of `seedClosure` (`Tile.Construction.Seed.ClosureZLabels`).

## The one argument

Every `ZLabel` begins with one of four literals (`zStems`): `SEED:`, `c43-r1-DRP:`,
`tdnLaunch`, `portLabel` (`ZLabel_pre`).  A label that begins with a literal stem
prefix-incomparable with all four (`ZSep`, checked by `decide` on two short literals) is not
a `ZLabel` (`ZStem.not_ZLabel`), and a tile none of whose `−z` labels is a `ZLabel` is not a
presenter (`not_presenter_of_noZFace`).

## Results

* (a) SELECT, `.cbp side`: `cbp_noZFace` — no face carries a `ZLabel`, conditional on the
  same generated-codebook fact `CBPCodebookNamespaced` as the census field `cbp_foreign`
  (the station spellings are read from the four generated SELECT codebooks; everything
  after the lookup is structural).  Corollary `cbp_not_presenter`.
* (b) dispatch/aux, `.fup side`, `.fan side`: `fup_noZFace`, `fan_noZFace`, unconditional;
  `fup_not_presenter`, `fan_not_presenter`.
* (d) intake landing, `.q6d j`: `q6d_ZLabel`: the only `ZLabel` on any face of a Q6D tile is
  the framed Q6SER port `label j portLabel` (on the odd HEAD LU's `−z` face); hence
  `q6d_presenter_zDown`: a Q6D presenter has `−z = label j portLabel`.
* (c) OUT/TDN, `.f j` (Part (c) below): `f_ZDown`, `f_presenter_zDown`: every presenter has
  `−z` a framed `tdnLaunch` (the TDN₁₂ first-LU receivers).  Face-sensitive: the pass-12
  route head carries `q6serLaunch` (= `portLabel` for odd) on `+z` only; `NP.f_zDown_stem`
  separates every `−z` label from `portLabel`.
* (d) Q6SER intake, Part (d) below: `.z10b j` (`z10b_ZLabel`, `z10b_presenter_zDown`):
  every `ZLabel` on any face is a framed `portLabel`; `.q6eStitch j`: `q6eStitch_noZFace`;
  `.q6e j`: `q6e_noZFace`, conditional on the codebook fact `Q6ECodebookZStem`.

No `sorry`, `axiom` or `native_decide`; no `decide` over a stock or a generated table.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Labels.Inventory (r5Inventory)
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Seed.RootedNative
  (seedClosure seedLabel drpLabel XLabel replace_keep replace_hit NoStartIn)
open Tile.Construction.Seed.ClosureZLabels
  (ZLabel)

/-! ## 1. Separating stems for `ZLabel` -/

/-- The four literal heads of `ZLabel`. -/
def zStems : List String :=
  ["SEED:", "c43-r1-DRP:", Tile.Construction.Family.SeedFrozenRoots.tdnLaunch,
      Tile.Construction.Labels.DRPString.portLabel]

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- **Every `ZLabel` begins with one of the four literals of `zStems`.** -/
theorem ZLabel_pre (ℓ : String) (h : ZLabel ℓ) : ∃ q ∈ zStems, q.toList <+: ℓ.toList := by
  rcases h with (hs | ⟨out, rfl⟩) | ⟨j, rfl | rfl⟩
  · refine ⟨"SEED:", by simp [zStems], ?_⟩
    unfold seedLabel at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact ⟨"c43-r1-DRP:", by simp [zStems], prefix_append_str _ _⟩
  · exact ⟨_, by simp [zStems], prefix_append_str _ _⟩
  · exact ⟨_, by simp [zStems], prefix_append_str _ _⟩

/-- A literal stem **separates from `ZLabel`**: it is prefix-incomparable with each of the
four literals of `zStems`. -/
def ZSep (p : String) : Prop :=
  ∀ q ∈ zStems, ¬ q.toList <+: p.toList ∧ ¬ p.toList <+: q.toList

instance (p : String) : Decidable (ZSep p) := by unfold ZSep; infer_instance

theorem not_ZLabel_of_zsep {p rest : String} (hp : ZSep p) : ¬ ZLabel (p ++ rest) := by
  intro h
  obtain ⟨q, hq, hpre⟩ := ZLabel_pre _ h
  have h2 : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hpre h2 with h' | h'
  · exact (hp q hq).1 h'
  · exact (hp q hq).2 h'

/-- `ℓ` begins with a `ZSep` literal stem. -/
def ZStem (ℓ : String) : Prop := ∃ p rest, ZSep p ∧ ℓ = p ++ rest

theorem ZStem.lit {ℓ : String} (h : ZSep ℓ) : ZStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem ZStem.append {ℓ : String} (h : ZStem ℓ) (x : String) : ZStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem ZStem.not_ZLabel {ℓ : String} (h : ZStem ℓ) : ¬ ZLabel ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_ZLabel_of_zsep hp

/-- Peel a left-associated spelling down to a head literal that separates. -/
macro "zstem_tac" : tactic =>
  `(tactic| repeat (first | exact ZStem.lit (by decide) | apply ZStem.append))

/-! ## 2. Family-level predicates and the presenter corollaries -/

/-- No face of any generator of `F` carries a `ZLabel`. -/
def NoZFace (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => ¬ ZLabel ℓ)

/-- A frame suffix keeps a stem. -/
theorem ZStem.label {s : String} (h : ZStem s) (j : Fin 4) :
    ZStem (Tile.Construction.Frames.Frozen.label j s) :=
  h.append _

/-! ## 3. (b) Dispatch: FUP and FAN -/

set_option backward.isDefEq.respectTransparency false in
/-- **`.fup`**: every face is `c43-r1-F…` (`fup_labelName_prefix`), and `c43-r1-F` separates. -/
theorem fup_noZFace (side : Fin 4) : NoZFace (r5Inventory.family (.fup side)) := by
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn (fun _ ℓ => ¬ ZLabel ℓ)
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  rw [hl']
  exact not_ZLabel_of_zsep (by decide)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

/-- Every side-renamed FAN label begins with `c43-r1-F` or `c43-r1-B`. -/
theorem fan_labelName_zstem (side : Fin 4) (g : Label) :
    ZStem (Tile.Construction.Passes.Fan.String.labelName side g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases Tile.Construction.Seed.RootedNative.fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
      rw [hr, ← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
        "c43-r1-F" ++ ("AN" ++ toString side.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-F" ("AN" ++ toString side.val ++ t1) "BF0"
      ("BF" ++ toString side.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      rw [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩

/-- **`.fan`**: no face carries a `ZLabel`. -/
theorem fan_noZFace (side : Fin 4) : NoZFace (r5Inventory.family (.fan side)) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some s at hs
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hs
  subst hl hg
  exact ((fan_labelName_zstem side g).label _).not_ZLabel

end Fan

/-! ## 4. (a) SELECT: CBP -/

section CBP

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft
  cbp_native_class)

theorem lit_two_replace_z (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : ZSep L) :
    ZStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem cbp_sideSpell_zstem (d : Fin 4) (x : String) (hx : CBPNative x) :
    ZStem (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    exact lit_two_replace_z _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem cbp_invalid_zstem (d : Fin 4) (n : Nat) :
    ZStem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

theorem cbp_spell_zstem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    ZStem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_zstem d l.2.1
  | some x => exact cbp_sideSpell_zstem d x (cbp_native_class hcb l.1 l.2 x h)

/-- Keyed-return branch: `c43-r1-BFk:`/`c43-r1-FUPk:` stems, and the `bterm` launch
`…lo[q,q:kLFT1.H,3]]]`, separated from `tdnLaunch`/`portLabel` inside the key. -/
theorem cbp_route_zstem (d : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    ZStem (Tile.Construction.Family.SelectKeyedRoute.spell d parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case bterm =>
      cases parity <;>
        exact ZStem.lit (by
          simp only [Tile.Construction.Family.SelectKeyedRoute.parityName]; decide)
    all_goals
      simp only [Tile.Construction.Seed.RootedNative.str_toString, ← String.append_assoc]
      zstem_tac
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Seed.RootedNative.str_toString]
    zstem_tac

/-- **`.cbp` (SELECT)**: no face carries a `ZLabel`, given the codebook certificate. -/
theorem cbp_noZFace (hcb : CBPCodebookNamespaced) (side : Fin 4) :
    NoZFace (r5Inventory.family (.cbp side)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e l h
  subst hl
  apply ZStem.not_ZLabel
  apply ZStem.label
  rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · exact cbp_spell_zstem hcb side g
  · exact cbp_route_zstem side parity key p

end CBP

/-! ## 5. (d) The Q6SER landing pair: Q6D -/

end Tile.Construction.Family.AlphabetPresenter

/-! # Part (c): the OUT/TDN alphabet `.f j` -/

/-!
# Presenters by family alphabet (c): the OUT/TDN family `.f j`

The installed F frame family `r5Inventory.family (.f j)` (`Tile.Construction.Family.F0.family j`)
carries two `ZLabel` heads in its alphabet: the framed TDN.12/e launch
`label k tdnLaunch` (a TDN pass-11 `lo[e,e:kTDN.12,3]` port) and, on the `+z` launch face
of the TDN.12 route head, the framed Q6SER port `label k portLabel` (pass twelve launches
`q6serLaunch (!p)`, which is `portLabel` for the odd parity).  The second one is face-wide
present, so the statement must track directions.

## The one argument

`NP.Stem ℓ`: `ℓ` begins with a literal prefix-incomparable with `portLabel`.  Such a label is
never a framed `portLabel` (`Stem.not_port`).  We walk the five structural components
(TRV, DELAY, LFT, TDM, TDN) exactly as the foreign census
`Tile.Construction.Seed.ForeignLabelCensusHard` does, but with the separation now taken against
`portLabel` (the north17 `lo` ports therefore need their parity and key literal, which separates
inside the key: `kTRV`, `kLFT`, `kTDM`, `kTDN.` against `kQ6SER`).  Every face of TRV, DELAY, LFT,
TDM is `Stem`; every face of the TDN component other than `+z` is `Stem` (the only exception is the
route head's final `+z` launch `nextLaunch j p`).  Frames turn about the `z` axis, so the installed
`−z` face reads the source `−z` face, for both the base frame and the odd-frame TDN.12/e runtime
image.

Then `f_ZDown`: every `ZLabel` on a `−z` face of `.f j` is a framed `tdnLaunch` — seed/DRP
labels are excluded by the census field `f_foreign`, framed `portLabel` by the walk.
Corollary `f_presenter_zDown`.

No `sorry`, `axiom` or `native_decide`; no `decide` over a stock or a generated table.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

/-! ## Stems separated from the Q6SER port -/

/-- A literal stem `p` separates from the Q6SER port: `p` and `portLabel` are
prefix-incomparable. -/
def Sep (p : String) : Prop :=
  ¬ p.toList <+: Tile.Construction.Labels.DRPString.portLabel.toList ∧ ¬ Tile.Construction.Labels.DRPString.portLabel.toList <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a literal stem separated from `portLabel`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A separated label is never a framed Q6SER port.** -/
theorem Stem.not_port {ℓ : String} (h : Stem ℓ) (k : Fin 4) :
    ℓ ≠ Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro he
  have hp : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  have hq : Tile.Construction.Labels.DRPString.portLabel.toList <+: (p ++ rest).toList := by
    rw [he]; exact prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem str_toString (s : String) : toString s = s := rfl



/-- Peel a left-associated spelling down to a head literal that separates. -/
macro "np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by decide) | apply Stem.append))

/-! ## The north17 `lo` ports of TRV, DELAY and TDM

A north17 port `…base,lo[<parity>,<parity>:k<state>…` agrees with `portLabel` up to the
state name when the parity is odd; the state name then separates at its first letter
(`TRV`, `DLY.`, `TDM.` against `Q6SER`). -/

section Lo

/-- Every TRAVEL source state name begins with `TRV`. -/
theorem trv_ssn (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV" ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  generalize Tile.Construction.Travel.TrvControl.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    rw [← String.append_assoc, show ("TRV" ++ ".q" : String) = "TRV.q" by decide]
  | header m =>
    cases m
    all_goals first | exact ⟨".HD", by decide⟩ | exact ⟨".HT", by decide⟩
  | final k =>
    refine ⟨".END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, ?_⟩
    show "TRV.END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k = _
    rw [← String.append_assoc, show ("TRV" ++ ".END." : String) = "TRV.END." by decide]

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s n)) := by
  obtain ⟨r, hr⟩ := trv_ssn s
  cases p <;>
    (dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
        Tile.Construction.Travel.TrvSpelling.sourceStateName]; try
        simp only [hr, ← String.append_assoc]) <;> np_stem_tac

/-- Every DELAY state name begins with `DLY.`. -/
theorem dly_ssn (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    rw [← String.append_assoc, show ("DLY." ++ "I" : String) = "DLY.I" by decide]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen = _
    simp only [String.append_assoc]
    rw [show ("DLY.O" : String) = "DLY." ++ "O" by decide, String.append_assoc]

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨r, hr⟩ := dly_ssn s
  cases p <;>
    (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
        Tile.Construction.Passes.Delay.Control.sourceStateName]; try
        simp only [hr, ← String.append_assoc]) <;> np_stem_tac

theorem tdm_lo_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (k : Nat) :
        Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := by
  unfold Tile.Construction.Passes.Tdm.North.lo Tile.Construction.Passes.Tdm.North.localLab
      Tile.Construction.Passes.Tdm.North.baseLab
    Tile.Construction.Passes.Tdm.North.rawLab Tile.Construction.Passes.Tdm.Core.modeSpell
  apply Stem.append
  cases p <;>
    simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      Tile.Construction.Passes.Tdm.North.stateName,
          Tile.Construction.Passes.Tdm.Core.passName, ← String.append_assoc] <;>
    np_stem_tac

end Lo

/-! ### Component `TRV` (separating stems on every face) -/
/-!
# Separating stems of the TRAVEL (TRV) and DELAY component labels

Every face label of the frame-zero TRAVEL family `trvFamily` and every
(tagged) face label of the DELAY family `delayFamily` begins with a
separating literal stem (`Stem`): here a literal prefix-incomparable with
`portLabel` (this file's `Sep`; the census proof structure is copied, the
north17 `lo` ports additionally split on parity and state name).

The proof is a structural walk over the source generators.  Every TRV
label is one of
* a north17 station port `northPortSpell g` (head `c43-r1-north[north17[`),
* a guide port `guidePortSpell` (heads `c43-r1-guide-in[`, `c43-r1-edge[`,
  `c43-r1-guide-fork[`),
* a reset start (`c43-r1-reset-start[`),
* a keyed route label `routeLabel k family fields` with a literal family
  (`c43-r1-edge`, `c43-r1-reset-…`),
* a receiver launch `nextLaunch p k` (a TRV, DELAY, TDM or TDN north17 `lo`
  port, all with head `c43-r1-north[north17[base,`).
Every DELAY label constructor is spelled with one of the analogous heads,
the unused excursion fallback `UNUSED-EXCURSION-LABEL`, or the gate base
`c43-r1-north[north17[base,lo[e,e:kTRV.H`.
-/

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-! ## TRAVEL label spellings -/

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g
  case lo p s n => exact trv_lo_stem p s n
  all_goals ((dsimp only [northPortSpell, northBase]; try simp only
                                                              [← String.append_assoc]); np_stem_tac)

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac

theorem trv_resetStartSpell_stem (p : Parity) (s : Tile.Construction.Travel.TrvControl.State) :
    Stem (resetStartSpell p s) := by
  (dsimp only [resetStartSpell]; try simp only [← String.append_assoc]); np_stem_tac

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only [← String.append_assoc]); np_stem_tac

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : Sep ("c43-r1-" ++ family)) :
    Stem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (tailEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool) :
    Stem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    Stem (lowerEdge p k b i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (westEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (headEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (nextLaunch p k) := by
  cases k <;> (dsimp only [nextLaunch, trvLaunch, delayLaunch, tdmLaunch]; try simp only []) <;>
  first
    | with_reducible exact trv_lo_stem _ _ _
    | with_reducible exact dly_lo_stem _ _ _ _
    | with_reducible exact tdm_lo_stem _ _ _ _
    | (cases p <;> (dsimp only [tdnLaunch]; try simp only [← String.append_assoc]) <;> np_stem_tac)

end TRV

/-! ## TRAVEL station tiles -/

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl
open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore
  Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide
      Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

/-! ## TRAVEL keyed return routes -/

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : Stem a) (hb : Stem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : Stem a) (hb : Stem b) (hc : Stem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.**  Every face label generated by the
frame-zero TRAVEL family (stations and the eleven keyed return routes)
begins with a separating literal stem.  Proof: a station or route index
names a placed tile of `stationPiece` / `routePiece`, and every placed tile
of those lists has only stemmed labels (`trv_stationPiece_stem`,
`trv_routePiece_stem`). -/
theorem trv_stem :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have ht : Tile.Construction.Travel.TrvFamily.trvFamily.gen i ∈
      Tile.Construction.Travel.TrvFamily.trvFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Construction.Travel.TrvFamily.trvFamily.gen i = t at ht h
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff
      t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

/-! ## DELAY labels -/

section DLY

open Tile.Construction.Passes.Delay.Core

/-- Every DELAY label is spelled (after frame tagging) with a separating
literal head: north17 station ports, guide ports, reset starts, west-chain
and route ports, the unused excursion fallback, and the TRV gate base. -/
theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port
    case lo p s n =>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell]; try simp only [])
      exact dly_lo_stem _ _ _ _
    all_goals
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
          Tile.Construction.Passes.Delay.NorthSpelling.northBase]; try
          simp only [← String.append_assoc])
      np_stem_tac
  | guide μ p next port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]; try
          simp only [← String.append_assoc]) <;> np_stem_tac
  | excursion μ p k port =>
    (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]; try simp only [])
    exact Stem.lit (by decide)
  | resetStart μ p token =>
    (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]; try
        simp only [← String.append_assoc])
    np_stem_tac
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell]; try
          simp only [← String.append_assoc]) <;> np_stem_tac
  | route μ p k port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]; try
          simp only [← String.append_assoc]) <;> np_stem_tac
  | gate μ p =>
    cases p <;> (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
                    Tile.Construction.Family.F0DelayTagged.gateBase,
                    Tile.Construction.Passes.Delay.WestSpelling.paritySpell]; try
                    simp only [← String.append_assoc]) <;>
    np_stem_tac

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a


end FLCTrv


/-! ### Component `LFT` (separating stems on every face) -/
/-!
# Separating stems of every LFT face label

Every face label of the R5 LFT String family (`lftFamily`: the sheared LIFT_1
station and keyed-route families, and the LFT.2/3 copy passes) begins with a
separating literal stem (`Stem`).

Proof architecture.
* `Good p` strengthens `Sep p` by asking that neither LFT1 renaming pattern
  (`LFT1.END.LFT1D`, `LFT1D`) can start inside `p`; `LStem` is the matching
  stem predicate.  Every LIFT_1 source label (north17 ports, guide ports,
  reset start, keyed route labels, receiver launch, shear bridge labels) is an
  `LStem`, by its literal head.
* `TileIn P t` says every present face of `t` satisfies `P`; `AllIn P xs`
  lifts it to placed-tile lists.  The source constructors (`tile2`,
  `serialTile`, `setFace`, the station edits, the shear) preserve `AllIn P`
  whenever their new labels satisfy `P`.
* The copy spelling `copySpell` (two `String.replace`s, then a mode suffix)
  sends an `LStem` label to a `Stem` label: `replace_keep` keeps the good
  literal stem.
-/


namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear

/-! ## Rename-stable stems -/

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- The odd-parity `lo` head, which agrees with `portLabel` up to the state name. -/
def lftOddHead : String := "c43-r1-north[north17[base,lo[o,o:k"

/-- `ℓ` begins with a rename-stable separating literal stem, or it is an odd `lo` port of
the final state `LFT1.END.LFT1D` (the one state name the pass renaming rewrites in place;
its separating letter `L` is where the renaming pattern starts). -/
def LStem (ℓ : String) : Prop :=
  (∃ p rest, LftGood p ∧ ℓ = p ++ rest) ∨
    ∃ rest, ℓ = lftOddHead ++ ("LFT1.END." ++ ("LFT1D" ++ rest))

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨rest, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr ⟨rest ++ x, by simp only [String.append_assoc]⟩

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨rest, rfl⟩
  · exact ⟨p, rest, hp.1, rfl⟩
  · exact ⟨lftOddHead ++ "LFT1.END.", "LFT1D" ++ rest, by decide,
      by simp only [String.append_assoc]⟩

macro "np_lstem_tac" : tactic =>
  `(tactic| repeat (first | exact LStem.lit (by decide) | apply LStem.append))

/-- **Copy spelling keeps the stem.** The two LFT1 renamings cannot touch a
good stem, and the mode suffix only appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  rcases h with h | ⟨rest, rfl⟩
  swap
  · have hk1 : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
        NoStartIn (lftOddHead ++ Tile.Construction.Passes.Lift.CopyFamily.passName j) "LFT1D" := by
            decide
    have hk2 : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
        Sep (lftOddHead ++ Tile.Construction.Passes.Lift.CopyFamily.passName j) := by decide
    unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
        Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
    have e : ("LFT1.END." ++ ("LFT1D" ++ rest) : String) = "LFT1.END.LFT1D" ++ rest := by
      rw [← String.append_assoc,
        show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" by decide]
    rw [e]
    obtain ⟨t1, ht1⟩ := replace_hit lftOddHead rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) (by decide)
    rw [ht1, ← String.append_assoc]
    obtain ⟨t2, ht2⟩ :=
        replace_keep (lftOddHead ++ Tile.Construction.Passes.Lift.CopyFamily.passName j) t1 "LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) (hk1 j)
    rw [ht2]
    exact (((Stem.lit (hk2 j)).append _).append _).append _
  obtain ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ := h
  obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
  obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
      (by decide) h2
  refine ⟨p, t2 ++ "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu, hs, ?_⟩
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
    Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell, ht1, ht2, String.append_assoc]

/-! ## LIFT_1 source labels -/

/-- A LIFT_1 `lo` port: separated at the parity (even), at the state name (odd), or the
odd `LFT1.END.LFT1D` port of the second `LStem` alternative. -/
theorem lft_lo_lstem (p : Parity) (s : State) (n : Nat) :
    LStem (northPortSpell (.lo p s n)) := by
  (dsimp only
      [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName]; try simp only [])
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases p <;> rcases m with c | _ | (_ | _ | _) <;>
    (dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
        Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]; try
        simp only [← String.append_assoc]) <;>
    first
      | (np_lstem_tac; done)
      | (refine Or.inr ⟨"," ++ toString n ++ "]" ++ "]]", ?_⟩
         simp only [← String.append_assoc]
         repeat (first | rfl | decide | congr 1))

theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g
  case lo p s n => exact lft_lo_lstem p s n
  all_goals
    (dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc])
    np_lstem_tac

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> np_lstem_tac

theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  (dsimp only [resetStartSpell]; try simp only []); np_lstem_tac

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only []); np_lstem_tac

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  simp only [tailEdge, routeLabel, keyed]; np_lstem_tac

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  simp only [tailFork, routeLabel, keyed]; np_lstem_tac

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  simp only [lowerStart, routeLabel, keyed]; np_lstem_tac

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  simp only [lowerEdge, routeLabel, keyed]; np_lstem_tac

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  simp only [westIn, routeLabel, keyed]; np_lstem_tac

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  simp only [westEdge, routeLabel, keyed]; np_lstem_tac

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  simp only [westArrive, routeLabel, keyed]; np_lstem_tac

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  simp only [upperStart, routeLabel, keyed]; np_lstem_tac

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  simp only [headEdge, routeLabel, keyed]; np_lstem_tac

theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  cases p <;> (dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]; try
                  simp only []) <;> np_lstem_tac

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  (dsimp only [shearLabel]; try simp only []); np_lstem_tac

/-! ## Face predicates on tiles and placed lists -/

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic
variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

/-! ### The +7 shear -/

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

/-! ## LIFT_1 stations -/

/-- Close a `TileIn LStem` goal for a two-face tile of north17 ports. -/
macro "np_north2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | np_north2_tac
      | (intro i _; np_north2_tac)

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; np_north2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; np_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by np_north2_tac)

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-! ## LIFT_1 keyed routes -/

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn LStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : LStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : LStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

/-! ## LFT.2/3 copy passes -/

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn Stem (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                        t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_stem (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        Stem (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · cases p <;> simp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell] <;> np_stem_tac
  · simp only [Tile.Construction.Travel.TrvRoute.trvLaunch]
    exact trv_lo_stem _ _ _

theorem allIn_copyOrderedPass (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _ (allIn_stationPiece p _ b)
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _ (allIn_routePieceN p .D _))
      (copy_nextLaunch_stem p j mu)

/-! ## The headline -/

/-- **LFT stems.** Every present face of every generator tile of the R5 LFT
String family — the sheared LIFT_1 stations and keyed routes, and the
sheared LFT.2/3 copy passes — carries a label that begins with a separating
literal stem.  LIFT_1 labels have rename-stable literal heads
(`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`,
`c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the
mode suffix only appends, the receiver launch is a north17 port, and the
shear adds only `c43-r1-shear[` bridge labels. -/
theorem lft_stem :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h


end FLCLft


/-! ### Component `TDM` (separating stems on every face) -/
/-!
# Separating stems on every face of the TDM component

Every nonblank face label of every physical tile of
`Tile.Construction.Passes.Tdm.PassFamily.componentFamily` (stations with their north17 and
outer-shear bridges, the 63-tile guide, the decision fork, and the sheared
keyed return route) begins with a separating literal stem in the sense of
`Stem`.  The proof is structural: each label constructor of the TDM source
grammar is shown to begin with one of the literals
`c43-r1-north[`, `c43-r1-guide-in[`, `c43-r1-edge[`, `c43-r1-guide-fork[`,
`c43-r1-shear[`, `c43-r1-reset-…`, and each tile constructor is shown to
place only such labels on its faces.  No stock or index type is enumerated.
-/


namespace FLCTdm

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-! ## Label constructors -/

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

/-- A station label stems as soon as its `north17[base,<family>` head separates (every
station family other than `lo` does at the family name). -/
theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.North.rawLab
  apply modeSpell_stem
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  baseLab_stem _ _ _ h

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ h

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := tdm_lo_stem _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdm.North.sa j μ p b) := localLab_stem _ _ _ _ _ (by decide)

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  np_stem_tac

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> np_stem_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  np_stem_tac

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  np_stem_tac

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact dly_lo_stem _ _ _ _

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, Stem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- Discharge a label-stem goal produced by the station grammar. -/
macro "np_lab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by decide)
    | exact transitionLab_stem _ _ _ _ _ _ (by decide)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "np_tile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | np_lab_tac))

/-- Peel a list of placed tiles. -/
macro "np_moves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; np_tile_tac)))

/-! ## Station -/

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · np_moves_tac
    · dsimp only; np_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · np_lab_tac
  · split <;> np_lab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  np_tile_tac

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; np_tile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  np_tile_tac

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    np_stem_tac

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "np_route_lab" : tactic =>
  `(tactic| first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend]
       apply modeSpell_stem
       np_stem_tac))

private theorem role_stem_tail (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p (.tail i)) := by
  intro i
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

private theorem role_stem_tailFork (j : Pass) (μ : Mode) (p : Parity) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p .tailFork) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
    Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
  split_ifs at h <;> cases h <;> np_route_lab

private theorem role_stem_lowerFirst (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p (.lowerFirst i)) := by
  intro i
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

private theorem role_stem_lowerMiddle (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p (.lowerMiddle i)) := by
  intro i
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

private theorem role_stem_west (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p (.west i)) := by
  intro i
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
    Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
  split_ifs at h <;> cases h <;> np_route_lab

private theorem role_stem_middleFork (j : Pass) (μ : Mode) (p : Parity) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p .middleFork) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
    Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
  split_ifs at h <;> cases h <;> np_route_lab

private theorem role_stem_head (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p (.head i)) := by
  intro i
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.headTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i => exact role_stem_tail j μ p i
  | tailFork => exact role_stem_tailFork j μ p
  | lowerFirst i => exact role_stem_lowerFirst j μ p i
  | lowerMiddle i => exact role_stem_lowerMiddle j μ p i
  | west i => exact role_stem_west j μ p i
  | middleFork => exact role_stem_middleFork j μ p
  | head i => exact role_stem_head j μ p i

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h


end FLCTdm


/-! ### Component `TDN` (separating stems on every face) -/
/-! # Separating stems for the R5 F0 TDN component

Every face label of every tile of the F0 TDN component
(`Tile.Construction.Family.F0Tdn.componentFamily`: the sheared copy stations, the
63-cell guide, the decision fork and the keyed return route) begins with a
separating literal stem in the sense of `Sep`.

All TDN spellings are source formulas whose head is one of the literals
`c43-r1-north[north17[base,` (the `northBase` wrapping of every station
label, including `lo` launches and the pass-12 `Q6SER` launch),
`c43-r1-north[north17[bridge,` (cut bridges), `c43-r1-shear[tdn,` (outer
shear chains), `c43-r1-guide-in[`, `c43-r1-edge[guide,`, `c43-r1-guide-fork[`,
`c43-r1-reset-start[`, and `c43-r1-<family>` for the keyed route families
`edge`, `reset-tail-fork`, `reset-lower`, `reset-west-in`, `reset-arrive`,
`reset-upper`.  In this file `Sep` is incomparability with `portLabel`: the
`lo` ports separate at the parity or at the key `kTDN.` (against `kQ6SER`), and
the one non-separated label is the pass-twelve `+z` launch (`TSz` below).

The proof is structural: a tile predicate `TS` ("every present face is
`Stem`") is closed under the tile constructors (`tile2`, `tile3`, `withFace`,
`serialTile`, `if`), and each source generator is walked by its definition.
-/


namespace FLCTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-! ## Tile-level closure -/

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-! ## Label stems -/

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  cases p <;>
    (dsimp only [Tile.Construction.Passes.Tdn.Core.lo, northBase, stateName, passName]; try
        simp only [← String.append_assoc]) <;> np_stem_tac

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; np_stem_tac

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  unfold guideIn; np_stem_tac

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  unfold guideEdge; np_stem_tac

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  unfold guideFork; np_stem_tac

theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  unfold resetStart; np_stem_tac

/-- A station label stems as soon as its `north17[base,<family>` head separates (every
station family other than `lo` does at the family name). -/
theorem baseLab_stem (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  (dsimp only [Tile.Construction.Passes.Tdn.Station.baseLab, northBase,
      Tile.Construction.Passes.Tdn.Station.rawLab]; try simp only [← String.append_assoc])
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _ h

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _ h

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _ (by decide)

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; np_stem_tac

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Sep ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

/-- Close every `Stem`/`TS`/`OS` goal built from the TDN constructors. -/
macro "np_ts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by decide)
      | exact transitionLab_stem _ _ _ _ _ (by decide)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Stations -/

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> np_ts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    np_ts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ (by decide)
  · split
    · exact transitionLab_stem _ _ _ _ _ (by decide)
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac
  · subst hm; (try dsimp only); np_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  np_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; np_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; np_ts_tac

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; np_ts_tac)

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  np_ts_tac

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> np_ts_tac

/-! ## Guide and fork -/

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> np_ts_tac

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  np_ts_tac

/-! ## Keyed return route -/

/-- Every present face **other than `+z`** carries a separated label: the route head's
final `+z` launch is `nextLaunch j p`, which is `q6serLaunch (!p)` on pass twelve. -/
def TSz (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → e ≠ zp → Stem l

theorem TS.tsz {t : PhysicalTile 3 String} (h : TS t) : TSz t := fun e l hl _ => h e l hl

theorem withFace_TSz {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TSz t) (hv : OS v) : TSz (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h hz
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h hz

theorem ite_TSz {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TSz a) (hb : TSz b) : TSz (if c then a else b) := by
  split <;> assumption

/-- The serial route tile off `+z`: the final port counts only if it is not on `+z`. -/
theorem serialTile_TSz (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → d ≠ zp → Stem g) :
    TSz (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h hz
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · rename_i hed
        cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg (by rw [← hed]; exact hz)
      · cases h
    · cases h

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TSz (j : Pass) (p : Parity) (r : Role) : TSz (roleTile j p r) := by
  cases r with
  | tail i =>
      exact (serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)).tsz
  | tailFork =>
      apply TS.tsz
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> np_ts_tac
  | lowerFirst i =>
      exact (serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)).tsz
  | lowerMiddle i =>
      exact (serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)).tsz
  | west i =>
      apply TS.tsz
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> np_ts_tac
  | middleFork =>
      apply TS.tsz
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> np_ts_tac
  | head i =>
      exact serialTile_TSz _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h hd => by cases h; exact absurd rfl hd)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TSz (j : Pass) (p : Parity) (r : Role) : TSz (baseTile j p r) := by
  have hl : ∀ f i, TSz (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TSz j p (.lowerMiddle i)
    · exact roleTile_TSz j p (.lowerFirst i)
  have hh : ∀ i, TSz (headTile j p i) := fun i => roleTile_TSz j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TSz j p _
      | (repeat (with_reducible first
          | apply ite_TSz
          | apply withFace_TSz
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TSz (i : shearedRouteFamily.Index) : TSz (shearedRouteFamily.gen i) := by
  change TSz (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TSz _ _ r
  | bridge c k =>
      apply TS.tsz
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> np_ts_tac

/-! ## Assembly -/

theorem stock_TSz_of_gen {F : Family String} (h : ∀ i, TSz (F.gen i)) :
    ∀ t ∈ F.stock, TSz t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TSz :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TSz t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TSz_of_gen (fun i => (stationBase_TS i).tsz) t hb
    · exact stock_TSz_of_gen (fun i => (stationBridge_TS i).tsz) t hb
  · exact stock_TSz_of_gen (fun i => (guide_TS i).tsz) t hg
  · exact stock_TSz_of_gen (fun i => (fork_TS i).tsz) t hf
  · exact stock_TSz_of_gen route_TSz t hr

end TdnStem

/-- **TDN stems off `+z`.** Every face label other than a `+z` face of every tile of the
R5 F0 TDN component (stations with their bridges and outer shear, guide, fork, keyed
return route) begins with a literal separated from `portLabel`.  The `+z` exception is
genuine: the pass-twelve route head launches `q6serLaunch (!p)` there. -/
theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun e ℓ => e ≠ Tile.Checker.TreeStock.zp → Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TSz _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end FLCTdn

/-! ## `F` (`.f`): assembly on the `−z` face -/

section F

open Tile.Construction.Family.F0TaggedCore

/-- The per-component facts the `.f` `−z` field is assembled from: four components are
separated on every face, TDN on every face but `+z`. -/
structure FComponentStems : Prop where
  trv : Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  delay : Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
    (fun _ a => Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1)
  lft : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  tdm : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  tdn : Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
    (fun e ℓ => e ≠ Tile.Checker.TreeStock.zp → Stem ℓ)

/-- Rendering a frame-tagged label only appends to its String part. -/
theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- Frames turn about the `z` axis: the installed `−z` face reads the source `−z` face. -/
theorem rot_zDown (j : Fin 4) :
    ((FrameAction.standard String).rotDir j).symm Tile.Construction.Seed.Rooted.zDown =
      Tile.Checker.TreeStock.zm := by
  rw [FrameAction.standard_rotDir_symm_apply]
  fin_cases j <;> decide

/-- The same `−z` fact with a single inverse: Lean 4.33 presents the unfolded
`rotateTile` image of the odd-frame runtime in this form. -/
theorem runtime_zDown' (j : Fin 4) :
    (Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection
      Tile.Construction.Seed.Rooted.zDown = Tile.Checker.TreeStock.zm := by
  fin_cases j <;> decide

set_option backward.isDefEq.respectTransparency false in
/-- **Every `−z` label of `.f j` is separated from `portLabel`**, from the five component
facts. -/
theorem f_zDown_stem_of (hc : FComponentStems) (j : Fin 4)
    (i : (r5Inventory.family (.f j)).Index) (l : String)
    (hl : (r5Inventory.family (.f j)).gen i Tile.Construction.Seed.Rooted.zDown = some l) :
        Stem l := by
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i _ l hl with
      ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rw [rot_zDown] at hsrc
    rcases hsrc with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
        ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
    · exact hc.trv k _ s hs
    · exact hc.delay k _ a ha
    · exact hc.lft k _ s hs
    · exact hc.tdm k _ s hs
    · exact hc.tdn k _ s hs (by decide)
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    rw [runtime_zDown'] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j)) (hc.tdn i' _ a (by rw [hi']; exact ha) (by decide))

/-- The five component facts, all proved structurally above. -/
theorem fComponentStems : FComponentStems where
  trv := FLCTrv.trv_stem
  delay := FLCTrv.delay_stem
  lft := FLCLft.lft_stem
  tdm := FLCTdm.tdm_stem
  tdn := FLCTdn.tdn_stem

/-- **No `−z` face of `.f j` carries a framed Q6SER port.** -/
theorem f_zDown_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index) (l : String)
    (hl : (r5Inventory.family (.f j)).gen i Tile.Construction.Seed.Rooted.zDown = some l) :
        Stem l :=
  f_zDown_stem_of fComponentStems j i l hl

end F

end NP

/-! ## (c) The OUT/TDN family -/

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Labels.Inventory (r5Inventory)
open Tile.Construction.Seed.RootedNative (seedClosure)

end Tile.Construction.Family.AlphabetPresenter

#print axioms Tile.Construction.Family.AlphabetPresenter.NP.f_zDown_stem

/-! # Part (d): the Q6SER intake alphabet `.z10b`, `.q6eStitch`, `.q6e` -/

/-!
# Presenters by family alphabet: the Q6SER intake (`.z10b`, `.q6eStitch`, `.q6e`)

Companion of `Tile.Construction.Family.AlphabetPresenter.lean`, part (d): which tiles of the Q6SER
intake families can carry a `ZLabel` (the `+z` grammar of `seedClosure`), and hence
which can be presenters.

## `.z10b`: the only `ZLabel` is the framed Q6SER port

`ZLabel ℓ` is `XLabel ℓ` (a `SEED:` bond or a `c43-r1-DRP:` label) or a framed
`tdnLaunch` or a framed `portLabel`.  The census `z10b_foreign` already excludes
`XLabel` on every face.  It remains to exclude a framed `tdnLaunch`
(`c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]`).  Every face of the Z10B source
base begins with a literal stem prefix-incomparable with `tdnLaunch` (`TSep`):
the non-north stems separate at character 7 or 0, the Q6 and PROBE north ports at
the port tag (`ln[`, `bi[`, …), at the parity (`lo[o`), or at the state key
(`kQ6SER.` / `kPROBE6.` against `kTDN.`).  So every `ZLabel` on any `.z10b` face is
`label k portLabel` (`z10b_ZLabel`).  This is a genuine possibility: the odd Q6
HEAD LU reader of the installed odd stations, and the private DROP7 writer, both
carry `portLabel` (no claim is made about which face; the statement is face-wide).

## `.q6eStitch`: no `ZLabel` at all

Every splice face begins `c43-r1-r` or `c43-r1-Q` (`q6eStitch_source_prefix`), both
separating from all four `ZLabel` heads (`q6eStitch_noZFace`).

## `.q6e`: no `ZLabel`, given the codebook

The installed Q6E faces are entries of the generated codebook
`Tile.Construction.Prefix.EvenLabelData.labelAt`, followed by `""`/`#side0` and the frame suffix.
Under `Q6ECodebookZStem` (every entry begins with a `ZSep` stem, or is the lookup default
`""`), no face carries a `ZLabel` (`q6e_noZFace`).  This is the exact `ZLabel`
analogue of the census certificate `Q6ECodebookStem`; it is not proved here (the
codebook is a 102,405-leaf literal tree with no generating function).  An off-line
scan of the literal codebook source found every non-empty entry
prefix-incomparable with all four `zStems` (in particular no entry is `portLabel`:
the Q6E codebook is even and contains no odd Q6SER HEAD `lo3` key).

In all three cases the presenter corollary follows: a presenter's `−z` label is a
framed `portLabel` (for `.q6eStitch` and `.q6e`: there is no presenter).
-/

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Labels.Inventory (r5Inventory)
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Seed.RootedNative
  (seedClosure seedLabel drpLabel XLabel)
open Tile.Construction.Seed.ClosureZLabels (ZLabel)

/-! ## 1. Stems separated from `tdnLaunch` -/

/-- A literal stem **separates from `tdnLaunch`**: the two are prefix-incomparable. -/
def TSep (p : String) : Prop :=
  ¬ Tile.Construction.Family.SeedFrozenRoots.tdnLaunch.toList <+: p.toList ∧ ¬ p.toList <+:
      Tile.Construction.Family.SeedFrozenRoots.tdnLaunch.toList

instance (p : String) : Decidable (TSep p) := by unfold TSep; infer_instance

/-- `ℓ` begins with a literal stem that separates from `tdnLaunch`. -/
def TStem (ℓ : String) : Prop := ∃ p rest, TSep p ∧ ℓ = p ++ rest

theorem TStem.lit {ℓ : String} (h : TSep ℓ) : TStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem TStem.append {ℓ : String} (h : TStem ℓ) (x : String) : TStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- Peel a left-associated spelling down to a head literal that separates from
`tdnLaunch`. -/
macro "tstem_tac" : tactic =>
  `(tactic| repeat (first | exact TStem.lit (by decide) | apply TStem.append))

/-- `ℓ` literally begins with `P` (local copy of the census `Pre`). -/
def Pre (P ℓ : String) : Prop := ∃ rest, ℓ = P ++ rest

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

macro "pre_tac'" : tactic =>
  `(tactic| repeat (first | apply Pre.append | exact Pre.lit (by decide)))

/-! ## 2. `.z10b`: every source-base face separates from `tdnLaunch` -/

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-! ### Seed block -/

/-! ### DROP block -/

/-! ### Core -/

theorem q6_sourceName_pre (s : Tile.Construction.Prefix.State.State) :
    Pre "Q6SER." (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> simp only [Tile.Construction.Prefix.State.sourceName] <;> pre_tac'

theorem probe_sourceName_pre (s : Tile.Construction.Prefix.ProbeState.State) :
    Pre "PROBE6." (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> (dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]; try
                  simp only []) <;> pre_tac'

end Z10BT

/-! ## 3. `.q6eStitch`: no `ZLabel` -/

/-- **`.q6eStitch`**: every face begins `c43-r1-r` or `c43-r1-Q`, both `ZSep`. -/
theorem q6eStitch_noZFace (j : Fin 4) : NoZFace (r5Inventory.family (.q6eStitch j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl, Tile.Construction.Frames.Frozen.label]
  rcases Tile.Construction.Seed.RootedNative.q6eStitch_source_prefix _ s hs with
      ⟨rest, rfl⟩ | ⟨rest, rfl⟩
  · exact (((ZStem.lit (by decide : ZSep "c43-r1-r")).append rest).append _).not_ZLabel
  · exact (((ZStem.lit (by decide : ZSep "c43-r1-Q")).append rest).append _).not_ZLabel

/-! ## 4. `.q6e`: no `ZLabel`, given the codebook -/

/-- **The codebook certificate for `.q6e`** (not proved here): every entry of the
generated Q6E codebook begins with a `ZSep` stem, or is the lookup default `""`. -/
def Q6ECodebookZStem : Prop :=
  ∀ k : Nat, ZStem (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

/-- The literal stems of the structural Q6E source separate from `ZLabel`. -/
theorem q6eStems_zsep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    ZSep (String.ofList p) := by decide

set_option linter.unusedVariables false in
/-- **`.q6e` has no `ZLabel` face**, every frame: every face label of the structural
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` begins with a stem of
`Tile.Construction.Prefix.EvenSourceLabels.stemsC`.  The codebook argument `hcb` of the former
literal family is no longer read. -/
theorem q6e_noZFace (hcb : Q6ECodebookZStem) (j : Fin 4) :
    NoZFace (r5Inventory.family (.q6e j)) := by
  intro i e l h
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
  obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
  exact ((ZStem.lit (q6eStems_zsep p hp)).append rest).not_ZLabel

end Tile.Construction.Family.AlphabetPresenter

#print axioms Tile.Construction.Family.AlphabetPresenter.q6eStitch_noZFace
#print axioms Tile.Construction.Family.AlphabetPresenter.q6e_noZFace
