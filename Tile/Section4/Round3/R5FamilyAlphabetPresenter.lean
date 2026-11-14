/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedClosureZLabels
public import Tile.Section4.Round3.R5ForeignLabelCensusZ10B
public import Tile.Section4.U4.Q6ESourceLabels
import all Init.Data.Repr

@[expose] public section


/-!
# Presenters by family alphabet (board input 3, per-slot `ParentSafe`)

`R5PresenterClassify.ParentSafe F (presenter S seedClosure)` for a slot family `F` follows
from `NoPresenter` (no advertised tile is a presenter) or from `OverEntry` (every advertised
presenter sits over the entry need).  Both only need to know *which tiles of the alphabet
can be presenters at all*.  This file answers that question at the level of the installed
inventory families (`R5Inventory.r5Inventory.family f`, built by `R5PartialCatalog`),
independently of the open slot data `fam`, using the `+z` grammar `ZLabel` of
`seedClosure` (`R5SeedClosureZLabels`).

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

namespace Tile.Section4.Round3.R5FamilyAlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory (r5Inventory)
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5SeedRootedNative
  (seedClosure presenter seedLabel drpLabel XLabel replace_keep replace_hit NoStartIn)
open Tile.Section4.Round3.R5SeedClosureZLabels
  (ZLabel not_presenter_of_not_ZLabel presenter_zDown_ZLabel tdnLaunch_eq portLabel_eq)

/-! ## 1. Separating stems for `ZLabel` -/

/-- The four literal heads of `ZLabel`. -/
def zStems : List String :=
  ["SEED:", "c43-r1-DRP:", FamilySeedV7g.tdnLaunch, DRPString.portLabel]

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

/-- **No tile of a `NoZFace` family is a presenter of `seedClosure`.** -/
theorem not_presenter_of_noZFace {F : Family String} (h : NoZFace F) (S : System 3 String)
    (t : TileType 3 (GluePort String)) (ht : t ∈ F.stock) : ¬ presenter S seedClosure t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact not_presenter_of_not_ZLabel S _ (fun ℓ hℓ => h i _ ℓ hℓ)

/-- Every `ZLabel` on a face of `F` satisfies `P`. -/
def ZFaceIn (F : Family String) (P : String → Prop) : Prop :=
  F.FaceLabelsIn (fun _ ℓ => ZLabel ℓ → P ℓ)

/-- **A presenter of a `ZFaceIn F P` family has its `−z` label in `P`.** -/
theorem presenter_zDown_of_zFaceIn {F : Family String} {P : String → Prop}
    (h : ZFaceIn F P) (S : System 3 String) (t : TileType 3 (GluePort String))
    (ht : t ∈ F.stock) (hp : presenter S seedClosure t) :
    ∃ ℓ, t R5SeedRooted.zDown = some ℓ ∧ P ℓ := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨ℓ, hℓ, hz⟩ := presenter_zDown_ZLabel S _ hp
  exact ⟨ℓ, hℓ, h i _ ℓ hℓ hz⟩

/-- Every `ZLabel` on a `−z` face of `F` satisfies `P` (other faces unconstrained). -/
def ZDownIn (F : Family String) (P : String → Prop) : Prop :=
  ∀ (i : F.Index) (ℓ : String), F.gen i R5SeedRooted.zDown = some ℓ → ZLabel ℓ → P ℓ

theorem ZFaceIn.zDownIn {F : Family String} {P : String → Prop} (h : ZFaceIn F P) :
    ZDownIn F P :=
  fun i ℓ hℓ => h i _ ℓ hℓ

/-- **A presenter of a `ZDownIn F P` family has its `−z` label in `P`.** -/
theorem presenter_zDown_of_zDownIn {F : Family String} {P : String → Prop}
    (h : ZDownIn F P) (S : System 3 String) (t : TileType 3 (GluePort String))
    (ht : t ∈ F.stock) (hp : presenter S seedClosure t) :
    ∃ ℓ, t R5SeedRooted.zDown = some ℓ ∧ P ℓ := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨ℓ, hℓ, hz⟩ := presenter_zDown_ZLabel S _ hp
  exact ⟨ℓ, hℓ, h i ℓ hℓ hz⟩

/-- A frame suffix keeps a stem. -/
theorem ZStem.label {s : String} (h : ZStem s) (j : Fin 4) : ZStem (FrozenFrames.label j s) :=
  h.append _

/-! ## 3. (b) Dispatch: FUP and FAN -/

set_option backward.isDefEq.respectTransparency false in
/-- **`.fup`**: every face is `c43-r1-F…` (`fup_labelName_prefix`), and `c43-r1-F` separates. -/
theorem fup_noZFace (side : Fin 4) : NoZFace (r5Inventory.family (.fup side)) := by
  change (FupString.family side).FaceLabelsIn (fun _ ℓ => ¬ ZLabel ℓ)
  rw [show FupString.family side =
      FrozenFrames.family (FupString.outerFrame side) (FupString.sourceFamily side) from rfl,
    show FupString.sourceFamily side =
      FupRestrict.fupFamily.map (GlueLift.liftTile (FupString.labelName side)) from rfl]
  intro i e l h
  simp only [FrozenFrames.family, Family.map, Function.comp_apply, FrozenFrames.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := R5SeedRootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ FrozenFrames.suffix (FupString.outerFrame side)) := by
    rw [← hk]
    unfold FrozenFrames.label
    rw [hrest, String.append_assoc]
  rw [hl']
  exact not_ZLabel_of_zsep (by decide)

section Fan

open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralSpelling

/-- Every side-renamed FAN label begins with `c43-r1-F` or `c43-r1-B`. -/
theorem fan_labelName_zstem (side : Fin 4) (g : Label) :
    ZStem (FanString.labelName side g) := by
  unfold FanString.labelName FanString.sideSpell
  rcases R5SeedRootedNative.fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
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
  change FrozenFrames.tile (FanString.outerFrame side)
    ((FanString.sourceFamily side).gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change (FanString.ownFamily.gen i _).map (FanString.labelName side) = some s at hs
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hs
  subst hl hg
  exact ((fan_labelName_zstem side g).label _).not_ZLabel

end Fan

theorem fup_not_presenter (side : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String)) (ht : t ∈ (r5Inventory.family (.fup side)).stock) :
    ¬ presenter S seedClosure t :=
  not_presenter_of_noZFace (fup_noZFace side) S t ht

theorem fan_not_presenter (side : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String)) (ht : t ∈ (r5Inventory.family (.fan side)).stock) :
    ¬ presenter S seedClosure t :=
  not_presenter_of_noZFace (fan_noZFace side) S t ht

/-! ## 4. (a) SELECT: CBP -/

section CBP

open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.R5SeedRootedNative (CBPCodebookNamespaced CBPNative cbpLft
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
    (l : Bool × Tile.Section4.Round3.PassDriverSelect.Label) :
    ZStem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_zstem d l.2.1
  | some x => exact cbp_sideSpell_zstem d x (cbp_native_class hcb l.1 l.2 x h)

/-- Keyed-return branch: `c43-r1-BFk:`/`c43-r1-FUPk:` stems, and the `bterm` launch
`…lo[q,q:kLFT1.H,3]]]`, separated from `tdnLaunch`/`portLabel` inside the key. -/
theorem cbp_route_zstem (d : Fin 4) (parity : Bool)
    (key : FamilySelectKeyedRouteStructural.Key)
    (p : FamilySelectKeyedRouteStructural.Port) :
    ZStem (FamilySelectKeyedRouteStructural.spell d parity key p) := by
  cases p
  case launch =>
    simp only [FamilySelectKeyedRouteStructural.spell,
      FamilySelectKeyedRouteStructural.launchSpell]
    cases key
    case bterm =>
      cases parity <;>
        exact ZStem.lit (by
          simp only [FamilySelectKeyedRouteStructural.parityName]; decide)
    all_goals
      simp only [R5SeedRootedNative.str_toString, ← String.append_assoc]
      zstem_tac
  all_goals
    simp only [FamilySelectKeyedRouteStructural.spell, R5SeedRootedNative.str_toString]
    zstem_tac

/-- **`.cbp` (SELECT)**: no face carries a `ZLabel`, given the codebook certificate. -/
theorem cbp_noZFace (hcb : CBPCodebookNamespaced) (side : Fin 4) :
    NoZFace (r5Inventory.family (.cbp side)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := R5LabelOwnershipCBP.installed_sound side i e l h
  subst hl
  apply ZStem.not_ZLabel
  apply ZStem.label
  rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · exact cbp_spell_zstem hcb side g
  · exact cbp_route_zstem side parity key p

theorem cbp_not_presenter (hcb : CBPCodebookNamespaced) (side : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String)) (ht : t ∈ (r5Inventory.family (.cbp side)).stock) :
    ¬ presenter S seedClosure t :=
  not_presenter_of_noZFace (cbp_noZFace hcb side) S t ht

end CBP

/-! ## 5. (d) The Q6SER landing pair: Q6D -/

section Q6D

open Tile.Section4.Round3.Q6StructuralSpelling

/-- **`.q6d`**: the only `ZLabel` on a Q6D face is the framed Q6SER port. -/
theorem q6d_ZLabel (j : Fin 4) :
    ZFaceIn (r5Inventory.family (.q6d j)) (fun ℓ => ℓ = FrozenFrames.label j DRPString.portLabel) := by
  intro i e l h hz
  obtain ⟨s, ⟨p, hp⟩, hl⟩ := R5LabelOwnershipR1Q6D.q6d_installed_sound j i e l h
  subst hl
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exfalso
    apply (ZStem.label _ j).not_ZLabel hz
    cases p <;> exact ZStem.lit (by
      (dsimp only [labelSpell, northPortSpell, northBase, paritySpell, stateSpell]; try simp only []); decide)
  · cases p
    · exfalso
      apply (ZStem.label _ j).not_ZLabel hz
      exact ZStem.lit (by
        (dsimp only [labelSpell, northPortSpell, northBase, paritySpell, stateSpell]; try simp only []); decide)
    · congr 1

theorem q6d_presenter_zDown (j : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String)) (ht : t ∈ (r5Inventory.family (.q6d j)).stock)
    (hp : presenter S seedClosure t) :
    t R5SeedRooted.zDown = some (FrozenFrames.label j DRPString.portLabel) := by
  obtain ⟨ℓ, hℓ, rfl⟩ := presenter_zDown_of_zFaceIn (q6d_ZLabel j) S t ht hp
  exact hℓ

end Q6D

end Tile.Section4.Round3.R5FamilyAlphabetPresenter

#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.not_presenter_of_noZFace
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.presenter_zDown_of_zFaceIn
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.fup_not_presenter
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.fan_not_presenter
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.cbp_not_presenter
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.q6d_presenter_zDown

/-! # Part (c): the OUT/TDN alphabet `.f j` -/

/-!
# Presenters by family alphabet (c): the OUT/TDN family `.f j`

The installed F frame family `r5Inventory.family (.f j)` (`FamilyF0Structural.family j`)
carries two `ZLabel` heads in its alphabet: the framed TDN.12/e launch
`label k tdnLaunch` (a TDN pass-11 `lo[e,e:kTDN.12,3]` port) and, on the `+z` launch face
of the TDN.12 route head, the framed Q6SER port `label k portLabel` (pass twelve launches
`q6serLaunch (!p)`, which is `portLabel` for the odd parity).  The second one is face-wide
present, so the statement must track directions.

## The one argument

`NP.Stem ℓ`: `ℓ` begins with a literal prefix-incomparable with `portLabel`.  Such a label is
never a framed `portLabel` (`Stem.not_port`).  We walk the five structural components
(TRV, DELAY, LFT, TDM, TDN) exactly as the foreign census `R5ForeignLabelCensusHard` does,
but with the separation now taken against `portLabel` (the north17 `lo` ports therefore need
their parity and key literal, which separates inside the key: `kTRV`, `kLFT`, `kTDM`,
`kTDN.` against `kQ6SER`).  Every face of TRV, DELAY, LFT, TDM is `Stem`; every face of the
TDN component other than `+z` is `Stem` (the only exception is the route head's final `+z`
launch `nextLaunch j p`).  Frames turn about the `z` axis, so the installed `−z` face reads
the source `−z` face, for both the base frame and the odd-frame TDN.12/e runtime image.

Then `f_ZDown`: every `ZLabel` on a `−z` face of `.f j` is a framed `tdnLaunch` — seed/DRP
labels are excluded by the census field `f_foreign`, framed `portLabel` by the walk.
Corollary `f_presenter_zDown`.

No `sorry`, `axiom` or `native_decide`; no `decide` over a stock or a generated table.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5FamilyAlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.R5SeedRootedNative (NoStartIn replace_keep replace_hit)

/-! ## Stems separated from the Q6SER port -/

/-- A literal stem `p` separates from the Q6SER port: `p` and `portLabel` are
prefix-incomparable. -/
def Sep (p : String) : Prop :=
  ¬ p.toList <+: DRPString.portLabel.toList ∧ ¬ DRPString.portLabel.toList <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a literal stem separated from `portLabel`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A separated label is never a framed Q6SER port.** -/
theorem Stem.not_port {ℓ : String} (h : Stem ℓ) (k : Fin 4) :
    ℓ ≠ FrozenFrames.label k DRPString.portLabel := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro he
  have hp : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  have hq : DRPString.portLabel.toList <+: (p ++ rest).toList := by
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
theorem trv_ssn (s : TravelTrvR5Control.State) :
    ∃ r, TravelTrvR5Control.sourceStateName s = "TRV" ++ r := by
  unfold TravelTrvR5Control.sourceStateName
  generalize TravelTrvR5Control.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    rw [← String.append_assoc, show ("TRV" ++ ".q" : String) = "TRV.q" by decide]
  | header m =>
    cases m
    all_goals first | exact ⟨".HD", by decide⟩ | exact ⟨".HT", by decide⟩
  | final k =>
    refine ⟨".END." ++ TravelTrvR5Control.renderFinalKey k, ?_⟩
    show "TRV.END." ++ TravelTrvR5Control.renderFinalKey k = _
    rw [← String.append_assoc, show ("TRV" ++ ".END." : String) = "TRV.END." by decide]

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (TravelTrvR5Spelling.northPortSpell (.lo p s n)) := by
  obtain ⟨r, hr⟩ := trv_ssn s
  cases p <;>
    (dsimp only [TravelTrvR5Spelling.northPortSpell, TravelTrvR5Spelling.northBase, TravelTrvR5Spelling.sourceStateName]; try simp only [hr, ← String.append_assoc]) <;> np_stem_tac

/-- Every DELAY state name begins with `DLY.`. -/
theorem dly_ssn (s : DelayStructuralControl.DState) :
    ∃ r, DelayStructuralControl.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    rw [← String.append_assoc, show ("DLY." ++ "I" : String) = "DLY.I" by decide]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      DelayStructuralControl.bitName held ++ "s" ++ DelayStructuralControl.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      DelayStructuralControl.bitName held ++ "s" ++ DelayStructuralControl.bitName seen = _
    simp only [String.append_assoc]
    rw [show ("DLY.O" : String) = "DLY." ++ "O" by decide, String.append_assoc]

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (DelayStructuralNorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨r, hr⟩ := dly_ssn s
  cases p <;>
    (dsimp only [DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase, DelayStructuralControl.sourceStateName]; try simp only [hr, ← String.append_assoc]) <;> np_stem_tac

theorem tdm_lo_stem (j : TdmStructuralCore.Pass) (μ : TdmStructuralCore.Mode)
    (p : TdmStructuralCore.Parity) (k : Nat) : Stem (TdmStructuralNorth.lo j μ p k) := by
  unfold TdmStructuralNorth.lo TdmStructuralNorth.localLab TdmStructuralNorth.baseLab
    TdmStructuralNorth.rawLab TdmStructuralCore.modeSpell
  apply Stem.append
  cases p <;>
    simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      TdmStructuralNorth.stateName, TdmStructuralCore.passName, ← String.append_assoc] <;>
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
open Tile.Section4.U4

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

/-- A stem for `"c43-r1-" ++ family ++ …` from a separating literal
`"c43-r1-" ++ family`. -/
theorem stem_c43 {family : String} (h : Sep ("c43-r1-" ++ family)) (rest : String) :
    Stem ("c43-r1-" ++ family ++ rest) :=
  Stem.append (Stem.lit h) rest

/-! ## TRAVEL label spellings -/

section TRV

open TravelTrvR5Spelling TravelTrvR5Route

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g
  case lo p s n => exact trv_lo_stem p s n
  all_goals ((dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc]); np_stem_tac)

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
theorem trv_guidePort_stem (p : Parity) (next : TravelTrvR5Control.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac

theorem trv_resetStartSpell_stem (p : Parity) (s : TravelTrvR5Control.State) :
    Stem (resetStartSpell p s) := by
  (dsimp only [resetStartSpell]; try simp only [← String.append_assoc]); np_stem_tac

theorem trv_resetStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only [← String.append_assoc]); np_stem_tac

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : TravelTrvR5Key.Key) (family : String)
    (fields : List String) (h : Sep ("c43-r1-" ++ family)) :
    Stem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem trv_tailEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (tailEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_tailFork_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerStart_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) :
    Stem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) (i : Nat) :
    Stem (lowerEdge p k b i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westIn_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (westEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westArrive_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_upperStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_headEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (headEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : TravelTrvR5Key.Key) :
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

open TravelTrvR5Spelling TravelTrvR5Control TravelTrvR5Reader TravelTrvR5Store
  TravelTrvR5Return TravelTrvR5Guide TravelTrvR5Station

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

open TravelTrvR5Spelling TravelTrvR5Route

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

theorem trv_westTile_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Fin 30) :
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
theorem trv_routePiece_stem (p : Parity) (k : TravelTrvR5Key.Key) (n0 : Fin 5) :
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
    Tile.Section4.U4.TravelTrvR5Family.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have ht : Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i ∈
      Tile.Section4.U4.TravelTrvR5Family.trvFamily.stock := Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i = t at ht h
  rcases (TravelTrvR5Family.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (TravelTrvR5Station.mem_stationFamily_stock_iff t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

/-! ## DELAY labels -/

section DLY

open DelayStructuralCore

/-- Every DELAY label is spelled (after frame tagging) with a separating
literal head: north17 station ports, guide ports, reset starts, west-chain
and route ports, the unused excursion fallback, and the TRV gate base. -/
theorem delay_taggedSpell_stem (a : DelayStructuralCore.Label) :
    Stem (FamilyF0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port
    case lo p s n =>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell]; try simp only [])
      exact dly_lo_stem _ _ _ _
    all_goals
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase]; try simp only [← String.append_assoc])
      np_stem_tac
  | guide μ p next port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.guidePortSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac
  | excursion μ p k port =>
    (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell]; try simp only [])
    exact Stem.lit (by decide)
  | resetStart μ p token =>
    (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.resetStartSpell]; try simp only [← String.append_assoc])
    np_stem_tac
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralWestSpelling.spell, DelayStructuralWestSpelling.portSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac
  | route μ p k port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralSpelling.routeSpell, DelayStructuralSpelling.routePortSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac
  | gate μ p =>
    cases p <;> (dsimp only [FamilyF0DelayTagged.taggedSpell, FamilyF0DelayTagged.gateBase, DelayStructuralWestSpelling.paritySpell]; try simp only [← String.append_assoc]) <;>
    np_stem_tac

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Section4.U4.DelayStructuralInventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Section4.U4.FamilyF0DelayTagged.taggedSpell a).1) :=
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
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Spelling
open Tile.Section4.U4.LiftLft1R5Reader
open Tile.Section4.U4.LiftLft1R5Store
open Tile.Section4.U4.LiftLft1R5Return
open Tile.Section4.U4.LiftLft1R5Guide
open Tile.Section4.U4.LiftLft1R5Station
open Tile.Section4.U4.LiftLft1R5Route
open Tile.Section4.U4.LiftLft1R5Shear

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
theorem copySpell_stem (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (LiftCopyR5Family.copySpell j mu ℓ) := by
  rcases h with h | ⟨rest, rfl⟩
  swap
  · have hk1 : ∀ j : LiftCopyR5Family.Pass,
        NoStartIn (lftOddHead ++ LiftCopyR5Family.passName j) "LFT1D" := by decide
    have hk2 : ∀ j : LiftCopyR5Family.Pass,
        Sep (lftOddHead ++ LiftCopyR5Family.passName j) := by decide
    unfold LiftCopyR5Family.copySpell LiftCopyR5Family.modeSpell
      LiftCopyR5Family.copyBaseSpell
    have e : ("LFT1.END." ++ ("LFT1D" ++ rest) : String) = "LFT1.END.LFT1D" ++ rest := by
      rw [← String.append_assoc,
        show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" by decide]
    rw [e]
    obtain ⟨t1, ht1⟩ := replace_hit lftOddHead rest "LFT1.END.LFT1D"
      (LiftCopyR5Family.passName j) (by decide) (by decide)
    rw [ht1, ← String.append_assoc]
    obtain ⟨t2, ht2⟩ := replace_keep (lftOddHead ++ LiftCopyR5Family.passName j) t1 "LFT1D"
      (LiftCopyR5Family.passKey j) (by decide) (hk1 j)
    rw [ht2]
    exact (((Stem.lit (hk2 j)).append _).append _).append _
  obtain ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ := h
  obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
    (LiftCopyR5Family.passName j) (by decide) h1
  obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (LiftCopyR5Family.passKey j) (by decide) h2
  refine ⟨p, t2 ++ "~" ++ LiftCopyR5Family.modeName mu, hs, ?_⟩
  simp only [LiftCopyR5Family.copySpell, LiftCopyR5Family.modeSpell,
    LiftCopyR5Family.copyBaseSpell, ht1, ht2, String.append_assoc]

/-! ## LIFT_1 source labels -/

/-- A LIFT_1 `lo` port: separated at the parity (even), at the state name (odd), or the
odd `LFT1.END.LFT1D` port of the second `LStem` alternative. -/
theorem lft_lo_lstem (p : Parity) (s : State) (n : Nat) :
    LStem (northPortSpell (.lo p s n)) := by
  (dsimp only [northPortSpell, northBase, LiftLft1R5Spelling.sourceStateName, LiftLft1R5Control.sourceStateName]; try simp only [])
  generalize LiftLft1R5Control.stateName s = m
  cases p <;> rcases m with c | _ | (_ | _ | _) <;>
    (dsimp only [LiftLft1R5Control.renderStateName, LiftLft1R5Control.renderFinalKey]; try simp only [← String.append_assoc]) <;>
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
    LStem (LiftLft1R5Route.nextLaunch p k) := by
  cases p <;> (dsimp only [LiftLft1R5Route.nextLaunch]; try simp only []) <;> np_lstem_tac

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

theorem tileIn_none : TileIn P (fun _ => none) := by intro e l h; cases h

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
theorem tileIn_serialTile {P : String → Prop} (xs : List FanStructuralGuide.Pt) (producer : FanStructuralGuide.Pt)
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

theorem allIn_serialPiece {P : String → Prop} (xs : List FanStructuralGuide.Pt) (producer : FanStructuralGuide.Pt)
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

theorem tileIn_copyTile (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn Stem (LiftCopyR5Family.copyTile j mu t) := by
  intro e l h
  simp only [LiftCopyR5Family.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn Stem (xs.map fun (q, t) => (q, LiftCopyR5Family.copyTile j mu t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (LiftCopyR5Family.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [LiftCopyR5Family.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [LiftCopyR5Family.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_stem (p : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) : Stem (LiftCopyR5Family.nextLaunch p j mu) := by
  unfold LiftCopyR5Family.nextLaunch
  split
  · cases p <;> simp only [LiftCopyR5Family.modeSpell] <;> np_stem_tac
  · simp only [TravelTrvR5Route.trvLaunch]
    exact trv_lo_stem _ _ _

theorem allIn_copyOrderedPass (p : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (bits : List Bool) :
    AllIn Stem (LiftCopyR5Family.orderedPass p j mu bits) := by
  simp only [LiftCopyR5Family.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Stem (LiftCopyR5Family.copyStationPiece p j mu b) :=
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
    Tile.Section4.U4.LiftCopyR5Family.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [LiftCopyR5Family.lftFamily, lift1Family, Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [LiftCopyR5Family.lftFamily, lift1Family, Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [LiftCopyR5Family.lftFamily, Family.union, Sum.elim_inr,
      LiftCopyR5Family.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h


end FLCLft


/-! ### Component `TDM` (separating stems on every face) -/
/-!
# Separating stems on every face of the TDM component

Every nonblank face label of every physical tile of
`TdmStructuralPassFamily.componentFamily` (stations with their north17 and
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
open Tile.Section4.U4
open Tile.Section4.U4.TdmStructuralCore

namespace TdmHard

/-! ## Label constructors -/

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

/-- A station label stems as soon as its `north17[base,<family>` head separates (every
station family other than `lo` does at the family name). -/
theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdmStructuralNorth.baseLab μ family fields) := by
  unfold TdmStructuralNorth.baseLab TdmStructuralNorth.rawLab
  apply modeSpell_stem
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdmStructuralNorth.localLab j μ p family fields) :=
  baseLab_stem _ _ _ h

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdmStructuralNorth.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ h

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (TdmStructuralNorth.lo j μ p k) := tdm_lo_stem _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (TdmStructuralNorth.sa j μ p b) := localLab_stem _ _ _ _ _ (by decide)

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (TdmStructuralNorth.bridgeLab j μ p b n o) := by
  unfold TdmStructuralNorth.bridgeLab
  apply modeSpell_stem
  np_stem_tac

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> np_stem_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (FamilyF0TdmStructural.shearSpelling c k) := by
  unfold FamilyF0TdmStructural.shearSpelling
  np_stem_tac

/-- A keyed route label `c43-r1-<family>[…]#TDMj~μ` has a separating stem as
soon as `c43-r1-<family>` does. -/
theorem routeLabel_stem (j : Pass) (μ : Mode) (family : String)
    (fields : List String) (hf : Sep ("c43-r1-" ++ family)) :
    Stem (TdmStructuralRouteFamily.routeLabel j μ family fields) := by
  unfold TdmStructuralRouteFamily.routeLabel TdmStructuralRouteFamily.keyed
  apply modeSpell_stem
  exact ((((Stem.lit hf).append _).append _).append _).append _ |>.append _

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (TdmStructuralRouteFamily.resetStart j μ p) := by
  unfold TdmStructuralRouteFamily.resetStart
  apply modeSpell_stem
  np_stem_tac

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (TdmStructuralRouteFamily.nextLaunch j μ p) := by
  unfold TdmStructuralRouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact dly_lo_stem _ _ _ _

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (FamilyF0TdmStructural.withFace t f (some g)) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (FamilyF0TdmStructural.withFace t f none) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (FamilyF0TdmStructural.shearBridgeTile c k i o) := by
  intro e l h
  simp only [FamilyF0TdmStructural.shearBridgeTile] at h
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

theorem serialTile_stem (xs : List TdmStructuralRouteFamily.Pt)
    (producer : TdmStructuralRouteFamily.Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
    TileStem (TdmStructuralRouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List TdmStructuralNorth.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : TdmStructuralNorth.Move} {L : List TdmStructuralNorth.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List TdmStructuralNorth.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → TdmStructuralNorth.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α → List TdmStructuralNorth.Move)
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
    MovesStem (TdmStructuralNorth.reader j μ p b) := by
  unfold TdmStructuralNorth.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.store j μ p b) := by
  unfold TdmStructuralNorth.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · np_moves_tac
    · dsimp only; np_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.returning j μ p b) := by
  unfold TdmStructuralNorth.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold TdmStructuralNorth.returnTile
  dsimp only
  apply tile2_stem
  · np_lab_tac
  · split <;> np_lab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (TdmStructuralNorth.loTail j μ p) := by
  unfold TdmStructuralNorth.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.rawNative j μ p b) := by
  unfold TdmStructuralNorth.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (TdmStructuralNorth.patchLo3 j μ p q t) := by
  unfold TdmStructuralNorth.patchLo3
  np_tile_tac

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.nativeStation j μ p b) := by
  unfold TdmStructuralNorth.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (TdmStructuralNorth.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (TdmStructuralNorth.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (TdmStructuralNorth.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; np_tile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralStationShear.outerBaseMoves j μ p b) := by
  unfold TdmStructuralStationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [TdmStructuralStationShear.outerBaseMove]
  np_tile_tac

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralStationShear.shearedStationFamily.stock) : TileStem t := by
  rw [TdmStructuralStationShear.shearedStationFamily, Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem ((TdmStructuralStationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem (TdmStructuralStationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold TdmStructuralStationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (TdmStructuralPassFamily.Guide.relabel q)
    (TdmStructuralGuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold TdmStructuralForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold TdmStructuralForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    np_stem_tac

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "np_route_lab" : tactic =>
  `(tactic| first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [TdmStructuralRouteFamily.tailEdge, TdmStructuralRouteFamily.tailFork,
        TdmStructuralRouteFamily.lowerStart, TdmStructuralRouteFamily.lowerEdge,
        TdmStructuralRouteFamily.westIn, TdmStructuralRouteFamily.westEdge,
        TdmStructuralRouteFamily.westArrive, TdmStructuralRouteFamily.upperStart,
        TdmStructuralRouteFamily.headEdge, TdmStructuralRouteFamily.routeLabel,
        TdmStructuralRouteFamily.keyed, String.reduceAppend]
       apply modeSpell_stem
       np_stem_tac))

private theorem role_stem_tail (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (TdmStructuralRouteFamily.roleTile j μ p (.tail i)) := by
  intro i
  simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.tailTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

private theorem role_stem_tailFork (j : Pass) (μ : Mode) (p : Parity) :
    TileStem (TdmStructuralRouteFamily.roleTile j μ p .tailFork) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.roleTile,
    TdmStructuralRouteFamily.tailForkTile] at h
  split_ifs at h <;> cases h <;> np_route_lab

private theorem role_stem_lowerFirst (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (TdmStructuralRouteFamily.roleTile j μ p (.lowerFirst i)) := by
  intro i
  simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

private theorem role_stem_lowerMiddle (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (TdmStructuralRouteFamily.roleTile j μ p (.lowerMiddle i)) := by
  intro i
  simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

private theorem role_stem_west (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (TdmStructuralRouteFamily.roleTile j μ p (.west i)) := by
  intro i
  intro e l h
  simp only [TdmStructuralRouteFamily.roleTile,
    TdmStructuralRouteFamily.westTile] at h
  split_ifs at h <;> cases h <;> np_route_lab

private theorem role_stem_middleFork (j : Pass) (μ : Mode) (p : Parity) :
    TileStem (TdmStructuralRouteFamily.roleTile j μ p .middleFork) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.roleTile,
    TdmStructuralRouteFamily.middleForkTile] at h
  split_ifs at h <;> cases h <;> np_route_lab

private theorem role_stem_head (j : Pass) (μ : Mode) (p : Parity) :
    ∀ i, TileStem (TdmStructuralRouteFamily.roleTile j μ p (.head i)) := by
  intro i
  simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.headTile]
  with_reducible apply serialTile_stem
  all_goals first | intro; np_route_lab | np_route_lab

theorem role_stem (j : Pass) (μ : Mode) (p : Parity) (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i => exact role_stem_tail j μ p i
  | tailFork => exact role_stem_tailFork j μ p
  | lowerFirst i => exact role_stem_lowerFirst j μ p i
  | lowerMiddle i => exact role_stem_lowerMiddle j μ p i
  | west i => exact role_stem_west j μ p i
  | middleFork => exact role_stem_middleFork j μ p
  | head i => exact role_stem_head j μ p i

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (TdmStructuralRouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [TdmStructuralRouteShear.baseTile,
    TdmStructuralRouteShear.clearAndSet, TdmStructuralRouteShear.shearLabel] <;>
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
    (ht : t ∈ TdmStructuralRouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralRouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2 i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [TdmStructuralRouteShear.shearedRoleTile]
      unfold TdmStructuralRouteShear.bridgeTile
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
    Tile.Section4.U4.TdmStructuralPassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have hs : TdmStructuralPassFamily.componentFamily.gen i ∈
      TdmStructuralPassFamily.componentFamily.stock := Family.mem_stock.mpr ⟨i, rfl⟩
  rw [TdmStructuralPassFamily.component_stock] at hs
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
(`FamilyF0TdnStructural.componentFamily`: the sheared copy stations, the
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
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore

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
    TS (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (FamilyF0TdmStructural.withFace t f v) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List TdmStructuralRouteFamily.Pt) (producer : TdmStructuralRouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (TdmStructuralRouteFamily.serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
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
    (dsimp only [TdnStructuralCore.lo, northBase, stateName, passName]; try simp only [← String.append_assoc]) <;> np_stem_tac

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
    Stem (TdnStructuralStation.baseLab family fields) := by
  (dsimp only [TdnStructuralStation.baseLab, northBase, TdnStructuralStation.rawLab]; try simp only [← String.append_assoc])
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdnStructuralStation.localLab j p family fields) := by
  unfold TdnStructuralStation.localLab; exact baseLab_stem _ _ h

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdnStructuralStation.transitionLab j p b family fields) := by
  unfold TdnStructuralStation.transitionLab; exact baseLab_stem _ _ h

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (TdnStructuralStation.sa j p b) := by
  unfold TdnStructuralStation.sa; exact localLab_stem _ _ _ _ (by decide)

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (TdnStructuralStation.bridgeLab j p b n o) := by
  unfold TdnStructuralStation.bridgeLab; np_stem_tac

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Sep ("c43-r1-" ++ family)) :
    Stem (TdnStructuralRoute.routeLabel j family fields) := by
  unfold TdnStructuralRoute.routeLabel TdnStructuralRoute.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.tailEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (TdnStructuralRoute.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (TdnStructuralRoute.lowerEdge j p f i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.westEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.headEdge j p i) :=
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

open TdnStructuralStation in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac

open TdnStructuralStation in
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

open TdnStructuralStation in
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

open TdnStructuralStation in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac
  · subst hm; (try dsimp only); np_ts_tac

open TdnStructuralStation in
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

open TdnStructuralStation in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  np_ts_tac

open TdnStructuralStation in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; np_ts_tac

open TdnStructuralStation in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; np_ts_tac

open TdnStructuralStation in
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

open TdnStructuralStation in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool) (m : TdmStructuralNorth.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  np_ts_tac

theorem stationBase_TS (i : TdnStructuralStation.stationBaseFamily.Index) :
    TS (TdnStructuralStation.stationBaseFamily.gen i) := by
  change TS ((TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold TdnStructuralStation.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : TdnStructuralStation.stationBridgeFamily.Index) :
    TS (TdnStructuralStation.stationBridgeFamily.gen i) := by
  change TS (TdnStructuralStation.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold TdnStructuralStation.bridgeTile
  split <;> split <;> simp only [TdnStructuralStation.shearBridgeTile] <;> np_ts_tac

/-! ## Guide and fork -/

theorem guide_TS (i : TdnStructuralGuideFork.guideFamily.Index) :
    TS (TdnStructuralGuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (TdnStructuralGuideFork.guideRelabel q)
      (TdmStructuralGuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : TdmStructuralGuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [TdnStructuralGuideFork.guideRelabel] <;> np_ts_tac

theorem fork_TS (i : TdnStructuralGuideFork.forkFamily.Index) :
    TS (TdnStructuralGuideFork.forkFamily.gen i) := by
  change TS (TdnStructuralGuideFork.forkTile i.1 i.2)
  unfold TdnStructuralGuideFork.forkTile
  np_ts_tac

/-! ## Keyed return route -/

/-- Every present face **other than `+z`** carries a separated label: the route head's
final `+z` launch is `nextLaunch j p`, which is `q6serLaunch (!p)` on pass twelve. -/
def TSz (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → e ≠ zp → Stem l

theorem TS.tsz {t : PhysicalTile 3 String} (h : TS t) : TSz t := fun e l hl _ => h e l hl

theorem withFace_TSz {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TSz t) (hv : OS v) : TSz (FamilyF0TdmStructural.withFace t f v) := by
  intro e l h hz
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h hz

theorem ite_TSz {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TSz a) (hb : TSz b) : TSz (if c then a else b) := by
  split <;> assumption

/-- The serial route tile off `+z`: the final port counts only if it is not on `+z`. -/
theorem serialTile_TSz (xs : List TdmStructuralRouteFamily.Pt)
    (producer : TdmStructuralRouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → d ≠ zp → Stem g) :
    TSz (TdmStructuralRouteFamily.serialTile xs producer incoming edge finalPort i) := by
  intro e l h hz
  simp only [TdmStructuralRouteFamily.serialTile] at h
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

open TdnStructuralRoute in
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

open TdnStructuralRoute in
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

open TdnStructuralRoute in
theorem route_TSz (i : shearedRouteFamily.Index) : TSz (shearedRouteFamily.gen i) := by
  change TSz (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TSz _ _ r
  | bridge c k =>
      apply TS.tsz
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [TdnStructuralStation.shearBridgeTile] <;> np_ts_tac

/-! ## Assembly -/

theorem stock_TSz_of_gen {F : Family String} (h : ∀ i, TSz (F.gen i)) :
    ∀ t ∈ F.stock, TSz t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact h i

theorem component_stock_TSz :
    ∀ t ∈ FamilyF0TdnStructural.componentFamily.stock, TSz t := by
  intro t ht
  rw [FamilyF0TdnStructural.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [TdnStructuralStation.shearedStationFamily, Family.stock_union,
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
    Tile.Section4.U4.FamilyF0TdnStructural.componentFamily.FaceLabelsIn
      (fun e ℓ => e ≠ Tile.Checker.TreeStock.zp → Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TSz _ (Family.gen_mem_stock _ i) e l h

end FLCTdn

/-! ## `F` (`.f`): assembly on the `−z` face -/

section F

open Tile.Section4.U4.FamilyF0TaggedCore

/-- The per-component facts the `.f` `−z` field is assembled from: four components are
separated on every face, TDN on every face but `+z`. -/
structure FComponentStems : Prop where
  trv : TravelTrvR5Family.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  delay : DelayStructuralInventory.delayFamily.FaceLabelsIn
    (fun _ a => Stem (FamilyF0DelayTagged.taggedSpell a).1)
  lft : LiftCopyR5Family.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  tdm : TdmStructuralPassFamily.componentFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ)
  tdn : FamilyF0TdnStructural.componentFamily.FaceLabelsIn
    (fun e ℓ => e ≠ Tile.Checker.TreeStock.zp → Stem ℓ)

/-- Rendering a frame-tagged label only appends to its String part. -/
theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- Frames turn about the `z` axis: the installed `−z` face reads the source `−z` face. -/
theorem rot_zDown (j : Fin 4) :
    ((FrameAction.standard String).rotDir j).symm R5SeedRooted.zDown =
      Tile.Checker.TreeStock.zm := by
  rw [FrameAction.standard_rotDir_symm_apply]
  fin_cases j <;> decide

/-- The odd-frame runtime image also reads the source `−z` face on its `−z` face. -/
theorem runtime_zDown (j : Fin 4) :
    (Tile.Section4.Round3.QT.rhoPow j.val).inverse.inverse.rotateDirection
      R5SeedRooted.zDown = Tile.Checker.TreeStock.zm := by
  fin_cases j <;> decide

/-- The same `−z` fact with a single inverse: Lean 4.33 presents the unfolded
`rotateTile` image of the odd-frame runtime in this form. -/
theorem runtime_zDown' (j : Fin 4) :
    (Tile.Section4.Round3.QT.rhoPow j.val).inverse.rotateDirection
      R5SeedRooted.zDown = Tile.Checker.TreeStock.zm := by
  fin_cases j <;> decide

set_option backward.isDefEq.respectTransparency false in
/-- **Every `−z` label of `.f j` is separated from `portLabel`**, from the five component
facts. -/
theorem f_zDown_stem_of (hc : FComponentStems) (j : Fin 4)
    (i : (r5Inventory.family (.f j)).Index) (l : String)
    (hl : (r5Inventory.family (.f j)).gen i R5SeedRooted.zDown = some l) : Stem l := by
  rcases R5LabelOwnershipR1F.installed_sound j i _ l hl with ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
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
  · simp only [FamilyF0Structural.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    rw [runtime_zDown'] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Family.mem_stock.mp (FamilySeedTdn12Runtime.sourceTile_mem_component r)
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
    (hl : (r5Inventory.family (.f j)).gen i R5SeedRooted.zDown = some l) : Stem l :=
  f_zDown_stem_of fComponentStems j i l hl

end F

end NP

/-! ## (c) The OUT/TDN family -/

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.U4.R5Inventory (r5Inventory)
open Tile.Section4.Round3.R5SeedRootedNative (seedClosure presenter)

/-- **`.f`**: the only `ZLabel` on a `−z` face of an installed F frame tile is a framed
TDN.12/e launch `label k tdnLaunch`.  SEED/DRP labels are excluded on every face by the
census field `f_foreign`; a framed `portLabel` is excluded on `−z` faces by
`NP.f_zDown_stem` (it does occur face-wide, on the pass-twelve route head's `+z` launch). -/
theorem f_ZDown (j : Fin 4) :
    ZDownIn (r5Inventory.family (.f j))
      (fun ℓ => ∃ k : Fin 4, ℓ = FrozenFrames.label k FamilySeedV7g.tdnLaunch) := by
  intro i ℓ hℓ hz
  have hx := R5SeedRootedNative.f_foreign j i _ ℓ hℓ
  rcases hz with hx' | ⟨k, h | h⟩
  · exact absurd hx' hx
  · exact ⟨k, h⟩
  · exact absurd h ((NP.f_zDown_stem j i ℓ hℓ).not_port k)

/-- **A presenter in `.f j` is a TDN.12 first-LU receiver**: its `−z` label is a framed
`tdnLaunch`. -/
theorem f_presenter_zDown (j : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String))
    (ht : t ∈ (r5Inventory.family (.f j)).stock) (hp : presenter S seedClosure t) :
    ∃ k : Fin 4, t R5SeedRooted.zDown = some (FrozenFrames.label k FamilySeedV7g.tdnLaunch) := by
  obtain ⟨ℓ, hℓ, k, rfl⟩ := presenter_zDown_of_zDownIn (f_ZDown j) S t ht hp
  exact ⟨k, hℓ⟩

end Tile.Section4.Round3.R5FamilyAlphabetPresenter

#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.NP.f_zDown_stem
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.f_ZDown
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.f_presenter_zDown

/-! # Part (d): the Q6SER intake alphabet `.z10b`, `.q6eStitch`, `.q6e` -/

/-!
# Presenters by family alphabet: the Q6SER intake (`.z10b`, `.q6eStitch`, `.q6e`)

Companion of `R5FamilyAlphabetPresenter.lean`, part (d): which tiles of the Q6SER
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
`Q6EvenLabelData.labelAt`, followed by `""`/`#side0` and the frame suffix.  Under
`Q6ECodebookZStem` (every entry begins with a `ZSep` stem, or is the lookup default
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

namespace Tile.Section4.Round3.R5FamilyAlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory (r5Inventory)
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5SeedRootedNative
  (seedClosure presenter seedLabel drpLabel XLabel)
open Tile.Section4.Round3.R5SeedClosureZLabels (ZLabel)

/-! ## 1. Stems separated from `tdnLaunch` -/

/-- A literal stem **separates from `tdnLaunch`**: the two are prefix-incomparable. -/
def TSep (p : String) : Prop :=
  ¬ FamilySeedV7g.tdnLaunch.toList <+: p.toList ∧ ¬ p.toList <+: FamilySeedV7g.tdnLaunch.toList

instance (p : String) : Decidable (TSep p) := by unfold TSep; infer_instance

/-- `ℓ` begins with a literal stem that separates from `tdnLaunch`. -/
def TStem (ℓ : String) : Prop := ∃ p rest, TSep p ∧ ℓ = p ++ rest

theorem TStem.lit {ℓ : String} (h : TSep ℓ) : TStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem TStem.append {ℓ : String} (h : TStem ℓ) (x : String) : TStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A `TStem` label is not a framed `tdnLaunch`**: both the stem and `tdnLaunch`
would be prefixes of the same label. -/
theorem TStem.ne_tdn {ℓ : String} (h : TStem ℓ) (k : Fin 4) :
    ℓ ≠ FrozenFrames.label k FamilySeedV7g.tdnLaunch := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro he
  have hp : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  have ht : FamilySeedV7g.tdnLaunch.toList <+: (p ++ rest).toList := by
    rw [he]; exact prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hp ht with h' | h'
  · exact h2 h'
  · exact h1 h'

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

/-- Face labels of a family all separate from `tdnLaunch`. -/
abbrev FaceT (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => TStem ℓ)

theorem faceT_union {F G : Family String} (hF : FaceT F) (hG : FaceT G) :
    FaceT (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceT_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → TStem l) :
    FaceT F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

/-! ## 2. `.z10b`: every source-base face separates from `tdnLaunch` -/

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3

/-! ### Seed block -/

theorem leg_t (l : LegStructuralSource.Label) : TStem (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only [LegStructuralSource.spell] <;>
    tstem_tac

theorem root_t : TStem Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  tstem_tac

theorem seed_t : FaceT Z10BStructuralSeed.family := by
  apply faceT_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      TStem l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_t m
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
    all_goals (subst hl; exact leg_t .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_t)

/-! ### DROP block -/

section Drop

open Q6StructuralDropSource

theorem prefix_t (g : String) : TStem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · tstem_tac
  · tstem_tac

theorem bridge_t (g : String) (k : Nat) : TStem (bridgeLabel g k) := by
  simp only [bridgeLabel]
  tstem_tac

theorem oldLaunch_t : TStem (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  exact TStem.lit (by decide)

/-- `portLabel` itself separates from `tdnLaunch` (parity `o` against `e`). -/
theorem portLabel_t : TStem DRPString.portLabel := by
  simp only [DRPString.portLabel]
  exact TStem.lit (by decide)

theorem private_prefix_t (g : String) : TStem ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  tstem_tac

theorem old_t : FaceT Z10BStructuralDrop.oldFamily := by
  apply faceT_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

theorem private_t : FaceT Z10BStructuralDrop.privateFamily := by
  apply faceT_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_t : FaceT Z10BStructuralDrop.family :=
  faceT_union old_t private_t

end Drop

/-! ### Core -/

theorem q6_sourceName_pre (s : Q6StructuralState.State) :
    Pre "Q6SER." (Q6StructuralState.sourceName s) := by
  cases s <;> simp only [Q6StructuralState.sourceName] <;> pre_tac'

theorem probe_sourceName_pre (s : Q6StructuralProbeState.State) :
    Pre "PROBE6." (Q6StructuralProbeState.sourceName s) := by
  cases s <;> (dsimp only [Q6StructuralProbeState.sourceName]; try simp only []) <;> pre_tac'

/-- Q6 north ports: separated at the port tag, the parity, or the `kQ6SER.` key. -/
theorem q6_north_t (g : Q6StructuralReader.NorthPort) :
    TStem (Q6StructuralSpelling.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := q6_sourceName_pre s
    cases p <;>
      (dsimp only [Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase, Q6StructuralSpelling.stateSpell, Q6StructuralSpelling.paritySpell]; try simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc]) <;>
      tstem_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase]; try simp only [← String.append_assoc])
    tstem_tac

theorem probe_north_t (g : Q6StructuralProbeReader.NorthPort) :
    TStem (Q6StructuralProbeReader.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := probe_sourceName_pre s
    cases p <;>
      (dsimp only [Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase, Q6StructuralProbeReader.stateSpell, Q6StructuralProbeReader.paritySpell]; try simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc]) <;>
      tstem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase]; try simp only [← String.append_assoc])
    tstem_tac

theorem q6_label_t (l : Q6StructuralReader.Label) :
    TStem (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_t port
  | downDown l =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    tstem_tac
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.guidePortSpell]; try simp only []) <;> tstem_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    tstem_tac

theorem probe_label_t (l : Q6StructuralProbeReader.Label) :
    TStem (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_t port
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> tstem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.labelSpell]; try simp only [])
    tstem_tac

theorem reset_namespace_t (l : String) :
    TStem (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  tstem_tac

theorem reset_first_t (a : Q6StructuralStitch.ResetPhase) :
    TStem (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.firstLabel, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> tstem_tac

theorem reset_final_t (a : Q6StructuralStitch.ResetPhase) :
    TStem (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.finalLabel, Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> tstem_tac

theorem reset_edge_t (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    TStem (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  tstem_tac

theorem reset_role_t (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : TStem l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

theorem return_port_t (a : Q6StructuralReturn.Port) :
    TStem (Q6StructuralReturn.spell a) := by
  cases a <;> (dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab]; try simp only []) <;> tstem_tac

theorem probe_reset_port_t (a : Q6StructuralProbeResetLN.Port) :
    TStem (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_t (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Q6StructuralProbeResetLN.spell]; try simp only []); tstem_tac

theorem seal_port_t (a : Q6StructuralSealLN.Port) :
    TStem (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ => (dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; try simp only []); tstem_tac

theorem core_t : FaceT Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_t m
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Q6StructuralProbeFamily.stringFamily.gen i) f = some m → TStem m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_t a
    unfold Z10BStructuralProbe.repair at h
    split at h
    · simp only [Q6InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Q6StructuralProbeResetLN.typedFaces i.val e).map
      Q6StructuralProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_t m

/-- **Every face of the Z10B source base separates from `tdnLaunch`.** -/
theorem base_t : FaceT Z10BStructural.base :=
  faceT_union seed_t (faceT_union drop_t core_t)

end Z10BT

/-- **`.z10b`: the only `ZLabel` on any face is a framed Q6SER port.**  `XLabel` is
excluded by the census `z10b_foreign`, a framed `tdnLaunch` by `Z10BT.base_t`
(every installed face is a source-base label followed by the frame suffix). -/
theorem z10b_ZLabel (j : Fin 4) :
    ZFaceIn (r5Inventory.family (.z10b j))
      (fun ℓ => ∃ k : Fin 4, ℓ = FrozenFrames.label k DRPString.portLabel) := by
  intro i e l h hz
  have hx := R5SeedRootedNative.z10b_foreign j i e l h
  obtain ⟨a, ha, rfl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e l h
  have ht : TStem a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Z10BT.seed_t k _ a hk
    · exact Z10BT.drop_t k _ a hk
    · exact Z10BT.core_t k _ a hk
  rcases hz with hX | ⟨k, h1 | h2⟩
  · exact absurd hX hx
  · exact absurd h1 ((ht.append (FrozenFrames.suffix j)).ne_tdn k)
  · exact ⟨k, h2⟩

theorem z10b_ZDown (j : Fin 4) :
    ZDownIn (r5Inventory.family (.z10b j))
      (fun ℓ => ∃ k : Fin 4, ℓ = FrozenFrames.label k DRPString.portLabel) :=
  (z10b_ZLabel j).zDownIn

/-- **A `.z10b` presenter has `−z` label a framed Q6SER port.** -/
theorem z10b_presenter_zDown (j : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String)) (ht : t ∈ (r5Inventory.family (.z10b j)).stock)
    (hp : presenter S seedClosure t) :
    ∃ ℓ, t R5SeedRooted.zDown = some ℓ ∧
      ∃ k : Fin 4, ℓ = FrozenFrames.label k DRPString.portLabel :=
  presenter_zDown_of_zFaceIn (z10b_ZLabel j) S t ht hp

/-! ## 3. `.q6eStitch`: no `ZLabel` -/

/-- **`.q6eStitch`**: every face begins `c43-r1-r` or `c43-r1-Q`, both `ZSep`. -/
theorem q6eStitch_noZFace (j : Fin 4) : NoZFace (r5Inventory.family (.q6eStitch j)) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := R5LabelOwnershipR1Q6EStitch.installed_sound j i e l h
  rw [hl, FrozenFrames.label]
  rcases R5SeedRootedNative.q6eStitch_source_prefix _ s hs with ⟨rest, rfl⟩ | ⟨rest, rfl⟩
  · exact (((ZStem.lit (by decide : ZSep "c43-r1-r")).append rest).append _).not_ZLabel
  · exact (((ZStem.lit (by decide : ZSep "c43-r1-Q")).append rest).append _).not_ZLabel

theorem q6eStitch_ZLabel (j : Fin 4) :
    ZFaceIn (r5Inventory.family (.q6eStitch j))
      (fun ℓ => ∃ k : Fin 4, ℓ = FrozenFrames.label k DRPString.portLabel) :=
  fun i e ℓ h hz => absurd hz (q6eStitch_noZFace j i e ℓ h)

theorem q6eStitch_not_presenter (j : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String))
    (ht : t ∈ (r5Inventory.family (.q6eStitch j)).stock) :
    ¬ presenter S seedClosure t :=
  not_presenter_of_noZFace (q6eStitch_noZFace j) S t ht

/-! ## 4. `.q6e`: no `ZLabel`, given the codebook -/

/-- **The codebook certificate for `.q6e`** (not proved here): every entry of the
generated Q6E codebook begins with a `ZSep` stem, or is the lookup default `""`. -/
def Q6ECodebookZStem : Prop :=
  ∀ k : Nat, ZStem (Q6EvenLabelData.labelAt k) ∨ Q6EvenLabelData.labelAt k = ""

/-- The empty label is not a `ZLabel` (all four heads are nonempty). -/
theorem not_ZLabel_empty : ¬ ZLabel "" := by
  intro h
  obtain ⟨q, hq, hpre⟩ := ZLabel_pre _ h
  have hq0 : q.toList ≠ [] := by
    simp only [zStems, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  exact hq0 (List.prefix_nil.mp hpre)

/-- The literal stems of the structural Q6E source separate from `ZLabel`. -/
theorem q6eStems_zsep : ∀ p ∈ Q6ESourceLabels.stemsC, ZSep (String.ofList p) := by decide

set_option linter.unusedVariables false in
/-- **`.q6e` has no `ZLabel` face**, every frame: every face label of the structural
`R5Q6Lo3Q6EStructural.sourceFamily j` begins with a stem of `Q6ESourceLabels.stemsC`.  The
codebook argument `hcb` of the former literal family is no longer read. -/
theorem q6e_noZFace (hcb : Q6ECodebookZStem) (j : Fin 4) :
    NoZFace (r5Inventory.family (.q6e j)) := by
  intro i e l h
  change (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e = some l at h
  obtain ⟨p, hp, rest, rfl⟩ := Q6ESourceLabels.family_stem j i e l h
  exact ((ZStem.lit (q6eStems_zsep p hp)).append rest).not_ZLabel

theorem q6e_ZLabel (hcb : Q6ECodebookZStem) (j : Fin 4) :
    ZFaceIn (r5Inventory.family (.q6e j))
      (fun ℓ => ∃ k : Fin 4, ℓ = FrozenFrames.label k DRPString.portLabel) :=
  fun i e ℓ h hz => absurd hz (q6e_noZFace hcb j i e ℓ h)

theorem q6e_not_presenter (hcb : Q6ECodebookZStem) (j : Fin 4) (S : System 3 String)
    (t : TileType 3 (GluePort String))
    (ht : t ∈ (r5Inventory.family (.q6e j)).stock) :
    ¬ presenter S seedClosure t :=
  not_presenter_of_noZFace (q6e_noZFace hcb j) S t ht

end Tile.Section4.Round3.R5FamilyAlphabetPresenter

#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.z10b_ZLabel
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.z10b_presenter_zDown
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.q6eStitch_noZFace
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.q6eStitch_not_presenter
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.q6e_noZFace
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.q6e_not_presenter
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.z10b_ZDown
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.q6eStitch_ZLabel
#print axioms Tile.Section4.Round3.R5FamilyAlphabetPresenter.q6e_ZLabel
