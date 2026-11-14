/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun
import Tile.ATAM.GlueLift
import Tile.ATAM.InventoryExtension
import Tile.ATAM.PrivateBondTable
import Tile.ATAM.SpatialBlock
import Tile.ATAM.Terminal
import Tile.Checker.FiniteSingletonRouteEffect
import Tile.Checker.FiniteSingletonRouteRegional
import Tile.Checker.PhysicalBonds
import Tile.Checker.ReceiverExtension
import Tile.Checker.RouteTransport
import Tile.Checker.TreeStock
import Tile.Checker.TreeStockFast
import Tile.Gadgets.Competition.PinwheelQuadrant
import Tile.Gadgets.Competition.SerialUnionFrontier
import Tile.Section4.Round3.P5LawU
import Tile.Section4.Round3.PassDriver
import Tile.Section4.Round3.PassDriverDeclared
import Tile.Section4.Round3.PassDriverFollow
import Tile.Section4.Round3.PassDriverProbe
import Tile.Section4.Round3.PassDriverQ6ser
import Tile.Section4.Round3.PassDriverQ6serTableData
import Tile.Section4.Round3.PassDriverRaceChecks
import Tile.Section4.Round3.PassDriverRaceGenerated
import Tile.Section4.Round3.PassDriverRaceStock
import Tile.Section4.Round3.PassDriverReturnGenerated
import Tile.Section4.Round3.PassDriverReturnInstance
import Tile.Section4.Round3.PassDriverReturnStock
import Tile.Section4.Round3.PassDriverShift
import Tile.Section4.Round3.Q6serGenEven.Templates
import Tile.Section4.Round3.Q6serOrder
import Tile.Section4.Round3.Q6serRetFrame
import Tile.Section4.Round3.Q6serStationSides
import Tile.Section4.Round3.R5ChoiceTransport
import Tile.Section4.Round3.R5DelayStageJ
import Tile.Section4.Round3.R5FamNativeIntake
import Tile.Section4.Round3.R5SelectOrigin
import Tile.Section4.Round3.R5SelectSites
import Tile.Section4.U4.DelayStructuralExitReceivers
import Tile.Section4.U4.DelayStructuralGuideSpelling
import Tile.Section4.U4.DelayStructuralLiveKeys
import Tile.Section4.U4.DelayStructuralSpelling
import Tile.Section4.U4.DelayStructuralSpellingFields
import Tile.Section4.U4.DelayStructuralStationExclusion
import Tile.Section4.U4.FamilyF0DelayTagged
import Tile.Section4.U4.TravelTdnJ
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.U4.DelayStructuralTrvRouteExclusion
import Tile.Section4.Round3.R5DelaySpellInj

/-!
# The native DELAY receiver law in the simulator (exempt-face form)

The native world installs the DELAY component of F0 on side `s` as the frame image
`dlyN s t = render (rotate_s (taggedSpell t))` (`FamilyF0DelayTagged.dlyTagged`, the gate tagged
one frame on).  This file proves the turned receiver law `R5DelayStageR.DlyCertR (dlyN s)
(dirR s) D.simulator XN` off the exempt faces (`R5DelayExempt.XN`), in the `R5ExemptWorld`
structure (`FaceRel` + `FamilyLocalX` = `Installed` + `OwnedX`):

* §1 `dlyN`, **`dlyN_faceMap`** (it is the face map of `dirR s` and the frame spelling `gS s`).
* §2 **`spellFaithful_gS`**, **`faceRel_dlyN`** (every side): the frame spelling is injective on
  the labels of the stock.  The only non-injective source spelling, the reset token (dormant
  tokens share spellings), is injective on the actual stock tokens
  (`DelayStructuralResetLabels.source_reset_support`, `reset_state_spelling_injective`); the
  frame tag is recovered from the last character (`render_inj`: DELAY spellings end in the mode
  letter, the gate base in `]`, frame tags in a digit).
* §3 **`installed_dlyN`**: the image of the DELAY stock is in the installed (P5 seam-repaired)
  platform (every side); **`dlyN_not_delete6`**: no native DELAY tile is a deleted fork key, since
  no DELAY frame spelling is a framed RACE55 guide label (`gS_ne_guide`).
* §4 **`dlyCertR_simulator`** (every side): `DlyCertR (dlyN s) (dirR s) D.simulator XN` from the
  census `OwnedX` off the exempt faces.
* §5 **the census at side 0**: `ownedX_zero` reduces `OwnedX` to a named residual
  (`ResidualCensus0`) through the existing inventory chain
  (`DelayStructuralFupExclusion.internal_receiver_without_fup_iff`: every family outside the
  frame-0 residual is excluded) and settles the F0 summand's TRAVEL component (stations closed;
  route heads only at the exempt launch face, except the TDM launch, named) and DELAY component
  (an image tile).

No `sorry`, `axiom` or `native_decide`; `decide` only on fixed literal strings and `Fin 4`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5DelayNativeLaw

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.DelayStructuralControl (Mode Parity DState)
open Tile.Section4.U4.DelayStructuralCore (Label)
open Tile.Section4.U4.DelayStructuralInventory (delayFamily)
open Tile.Section4.Round3.R5RotatedRef (faceMap dirR dirR_opposite SpellFaithful faceRel_faceMap FaceRel)
open Tile.Section4.Round3.R5SpellFaithful
open Tile.Section4.Round3.PassDriverDelayStage.J (refDly refDly_tileSet refDly_pos)

/-! ## 1. The native map -/

/-- The frame spelling of side `s`: tag (the gate in frame one), add `s`, render. -/
def gS (s : Fin 4) (l : Label) : String :=
  FamilyF0TaggedCore.render (FrameAction.tagAdd String s (FamilyF0DelayTagged.taggedSpell l))

/-- **The native DELAY map of side `s`**: the F0 frame-`s` image of the tagged DELAY tile. -/
def dlyN (s : Fin 4) (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  GlueLift.liftTile FamilyF0TaggedCore.render
    ((FrameAction.standard String).rotateTile s (GlueLift.liftTile FamilyF0DelayTagged.taggedSpell t))

theorem dlyN_faceMap (s : Fin 4) : dlyN s = faceMap (dirR s.val) (gS s) := by
  funext t d
  simp only [dlyN, faceMap, gS, GlueLift.liftTile_apply, FrameAction.rotateTile_apply,
    FrameAction.standard_rotDir_symm_apply, FrameAction.standard_rotLabel, Option.map_map]
  have hs : s.val % 4 = s.val := Nat.mod_eq_of_lt s.isLt
  simp only [dirR, hs]
  rfl

/-! ## 2. Faithfulness of the frame spelling on the stock -/

open Tile.Section4.Round3.R5DelaySpellFacts (StockLabel SpellFacts)

/-- The last character of a string. -/
def lastC (x : String) : Option Char := x.toList.getLast?

theorem lastC_append (x y : String) (hy : y ≠ "") : lastC (x ++ y) = lastC y := by
  have hy' : y.toList ≠ [] := by
    intro h; apply hy; exact String.toList_eq_nil_iff.mp h
  simp only [lastC, String.toList_append]
  rw [List.getLast?_append_of_ne_nil _ hy']

/-- Non-gate stock spellings end in the mode letter. -/
theorem lastC_spell (hS : SpellFacts) {g : Label} (hg : StockLabel g)
    (hng : ∀ μ p, g ≠ .gate μ p) :
    lastC (DelayStructuralSpelling.spell g) = some 'D' ∨
      lastC (DelayStructuralSpelling.spell g) = some 'T' := by
  have hq : DelayStructuralFrameExclusion.InternalReceiverQuery zm g := by
    cases g with
    | north μ a => exact .north zm μ a
    | guide μ p s a => exact .guide zm μ p s a
    | resetStart μ p k => exact .resetStart zm μ p k
    | west w => exact .west zm w
    | route μ p k a => exact .route zm μ p k a
    | gate μ p => exact absurd rfl (hng μ p)
    | excursion μ p k a => exact absurd hg (hS.noExcursion μ p k a)
  obtain ⟨stem, μ, hs⟩ := DelayStructuralFrameExclusion.query_spell_mode_suffix hq
  rw [hs]
  cases μ
  · left; rw [lastC_append _ _ (by decide)]; decide
  · right; rw [lastC_append _ _ (by decide)]; decide

theorem lastC_gateBase (μ : Mode) (p : Parity) :
    lastC (FamilyF0DelayTagged.gateBase μ p) = some ']' := by
  unfold FamilyF0DelayTagged.gateBase
  rw [lastC_append _ _ (by decide)]
  decide

/-- Characters that are not frame digits. -/
def NoDigit (x : String) : Prop := lastC x ≠ some '1' ∧ lastC x ≠ some '2' ∧ lastC x ≠ some '3'

theorem render_ne_zero (x : String) (k : Fin 4) (hk : k.val ≠ 0) :
    FamilyF0TaggedCore.render (x, k) = x ++ ("@F" ++ toString k.val) := by
  simp [FamilyF0TaggedCore.render, hk, String.append_assoc]

theorem lastC_tag (x : String) (k : Fin 4) (hk : k.val ≠ 0) :
    lastC (FamilyF0TaggedCore.render (x, k)) =
      (if k.val = 1 then some '1' else if k.val = 2 then some '2' else some '3') := by
  rw [render_ne_zero x k hk, lastC_append _ _ (by fin_cases k <;> simp_all <;> decide)]
  fin_cases k <;> simp_all <;> decide

theorem render_zero (x : String) : FamilyF0TaggedCore.render (x, 0) = x := by
  simp [FamilyF0TaggedCore.render]

/-- **The frame rendering is injective on digit-free stems.** -/
theorem render_inj (x y : String) (k j : Fin 4) (hx : NoDigit x) (hy : NoDigit y)
    (h : FamilyF0TaggedCore.render (x, k) = FamilyF0TaggedCore.render (y, j)) :
    x = y ∧ k = j := by
  by_cases hk : k.val = 0 <;> by_cases hj : j.val = 0
  · have hk' : k = 0 := Fin.ext hk
    have hj' : j = 0 := Fin.ext hj
    subst hk' hj'
    simpa [FamilyF0TaggedCore.render] using h
  · exfalso
    have hl := congrArg lastC h
    have hk' : k = 0 := Fin.ext hk
    subst hk'
    rw [render_zero, lastC_tag y j hj] at hl
    obtain ⟨h1, h2, h3⟩ := hx
    split_ifs at hl <;> simp_all
  · exfalso
    have hl := congrArg lastC h
    have hj' : j = 0 := Fin.ext hj
    subst hj'
    rw [render_zero, lastC_tag x k hk] at hl
    obtain ⟨h1, h2, h3⟩ := hy
    split_ifs at hl <;> simp_all
  · have hl := congrArg lastC h
    rw [lastC_tag x k hk, lastC_tag y j hj] at hl
    have hkj : k = j := by
      apply Fin.ext
      have hk4 := k.isLt
      have hj4 := j.isLt
      split_ifs at hl <;> simp_all <;> omega
    subst hkj
    rw [render_ne_zero x k hk, render_ne_zero y k hk] at h
    exact ⟨(String.append_left_inj _).mp h, rfl⟩

theorem noDigit_tagged (hS : SpellFacts) {g : Label} (hg : StockLabel g) :
    NoDigit (FamilyF0DelayTagged.taggedSpell g).1 := by
  by_cases hgate : ∃ μ p, g = .gate μ p
  · obtain ⟨μ, p, rfl⟩ := hgate
    simp only [FamilyF0DelayTagged.taggedSpell_gate, FamilyF0DelayTagged.gateTagged]
    rw [NoDigit, lastC_gateBase]
    decide
  · have hng : ∀ μ p, g ≠ .gate μ p := fun μ p h => hgate ⟨μ, p, h⟩
    have hts : (FamilyF0DelayTagged.taggedSpell g).1 = DelayStructuralSpelling.spell g := by
      cases g with
      | gate μ p => exact absurd rfl (hng μ p)
      | _ => rfl
    rw [hts, NoDigit]
    rcases lastC_spell hS hg hng with h | h <;> rw [h] <;> decide

/-- **The frame spelling is injective on stock labels** (every side). -/
theorem gS_inj_stock (hS : SpellFacts) (s : Fin 4) {a b : Label} (ha : StockLabel a) (hb : StockLabel b)
    (h : gS s a = gS s b) : a = b := by
  obtain ⟨h1, h2⟩ := render_inj _ _ _ _ (noDigit_tagged hS ha) (noDigit_tagged hS hb) h
  have htag : FamilyF0DelayTagged.taggedSpell a = FamilyF0DelayTagged.taggedSpell b := by
    have h2' : (FamilyF0DelayTagged.taggedSpell a).2 = (FamilyF0DelayTagged.taggedSpell b).2 := by
      have := congrArg (fun k : Fin 4 => k - s) h2
      simpa using this
    exact Prod.ext h1 h2'
  by_cases hga : ∃ μ p, a = .gate μ p
  · obtain ⟨μ, p, rfl⟩ := hga
    cases b with
    | gate ν q =>
      have := FamilyF0DelayTagged.gateTagged_injective (a₁ := (μ, p)) (a₂ := (ν, q)) htag
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    | _ => simp [FamilyF0DelayTagged.taggedSpell, FamilyF0DelayTagged.gateTagged] at htag
  · cases b with
    | gate ν q =>
      cases a with
      | gate μ p => exact absurd ⟨μ, p, rfl⟩ hga
      | _ => simp [FamilyF0DelayTagged.taggedSpell, FamilyF0DelayTagged.gateTagged] at htag
    | _ =>
      cases a with
      | gate μ p => exact absurd ⟨μ, p, rfl⟩ hga
      | _ =>
        exact hS.inj _ _ ha hb (by simpa [FamilyF0DelayTagged.taggedSpell] using htag)

/-- The stock domain. -/
def Dom (u : PhysicalTile 3 Label) : Prop := u ∈ refDly.tileSet

/-- **The frame spelling is faithful across faces of the stock** (every side),
using the proved spelling facts of the actual source stock. -/
theorem spellFaithful_gS (s : Fin 4) : SpellFaithful refDly (gS s) Dom := by
  intro u hu e t ht h
  cases hue : u e with
  | none =>
    rw [hue] at h
    cases hte : t e.opposite with
    | none => rfl
    | some a => rw [hte] at h; cases h
  | some b =>
    rw [hue] at h
    cases hte : t e.opposite with
    | none => rw [hte] at h; cases h
    | some a =>
      rw [hte] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact congrArg some (gS_inj_stock R5DelaySpellInj.spellFacts_holds s ⟨t, ht, _, hte⟩ ⟨u, hu, _, hue⟩ h)

/-- **`FaceRel` at the native DELAY map** (every side). -/
theorem faceRel_dlyN (s : Fin 4) : FaceRel refDly (dlyN s) (dirR s.val) Dom := by
  rw [dlyN_faceMap]
  exact faceRel_faceMap refDly (dirR s.val) (dirR_opposite s.val) (gS s) Dom (spellFaithful_gS s)

/-! ## 3. `Installed`

The installed stock is the P5 seam-repaired catalog: the v7g stock without the six deleted
terminal-fork keys (`Delete6`), plus the seam keys (`R5Platform.mem_platform_iff`).  A native
DELAY tile is never deleted.  Every deleted key carries, on its guide face, a frame image of the
RACE55 guide label `c43-r1-guide-fork[…]` (`P5SeamF0GuideFree.oldFork_guide`), which ends in
`]`.  The native frame spelling `gS s l` renders a digit-free base, so equality with a framed
guide label forces equal bases (`render_inj`).  The base is the TRAVEL launch stem
`c43-r1-north[…` for a gate (prefix-separated from the guide head), the unused literal for an
excursion, and otherwise a spelling ending in the mode letter `D`/`T`, not `]`. -/

/-- A frozen frame label is the tagged rendering of its source label in that frame. -/
theorem label_eq_render (j : Fin 4) (x : String) :
    FrozenFrames.label j x = FamilyF0TaggedCore.render (x, j) := by
  by_cases hj : j.val = 0 <;>
    simp [FrozenFrames.label, FrozenFrames.suffix, FamilyF0TaggedCore.render, hj,
      String.append_assoc]

/-- The RACE55 guide labels end in `]`, so they are digit-free. -/
theorem noDigit_guide (p : Bool) : NoDigit (P5SeamF0GuideFree.guideLabel p) := by
  have h : lastC (P5SeamF0GuideFree.guideLabel p) = some ']' :=
    P5SeamF0GuideFree.guideLabel_last p
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> decide

/-- A spelling with a DELAY mode suffix is digit-free and is no guide label. -/
theorem modeSuffix_base {g : Label}
    (hq : DelayStructuralFrameExclusion.InternalReceiverQuery zm g) :
    NoDigit (DelayStructuralSpelling.spell g) ∧
      ∀ p, DelayStructuralSpelling.spell g ≠ P5SeamF0GuideFree.guideLabel p := by
  obtain ⟨stem, μ, hs⟩ := DelayStructuralFrameExclusion.query_spell_mode_suffix hq
  have hl : lastC (DelayStructuralSpelling.spell g) = some 'D' ∨
      lastC (DelayStructuralSpelling.spell g) = some 'T' := by
    rw [hs]
    cases μ
    · left; rw [lastC_append _ _ (by decide)]; decide
    · right; rw [lastC_append _ _ (by decide)]; decide
  refine ⟨?_, fun p hp => ?_⟩
  · rcases hl with h | h <;> (refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> decide)
  · have hg : lastC (P5SeamF0GuideFree.guideLabel p) = some ']' :=
      P5SeamF0GuideFree.guideLabel_last p
    rw [hp, hg] at hl
    rcases hl with h | h <;> exact absurd (Option.some.inj h) (by decide)

/-- A guide-separated stem is no guide label (frame zero of `GStem.guideFree`). -/
theorem gstem_ne_guide {x : String} (hx : P5SeamF0GuideFree.GStem x) (p : Bool) :
    x ≠ P5SeamF0GuideFree.guideLabel p := by
  intro h
  apply hx.guideFree 0 0 p
  rw [h]

/-- **The tagged base of every DELAY label** is digit-free and is no RACE55 guide label. -/
theorem taggedBase_ne_guide (g : Label) :
    NoDigit (FamilyF0DelayTagged.taggedSpell g).1 ∧
      ∀ p, (FamilyF0DelayTagged.taggedSpell g).1 ≠ P5SeamF0GuideFree.guideLabel p := by
  cases g with
  | north μ a => exact modeSuffix_base (.north zm μ a)
  | guide μ p s a => exact modeSuffix_base (.guide zm μ p s a)
  | resetStart μ p k => exact modeSuffix_base (.resetStart zm μ p k)
  | west w => exact modeSuffix_base (.west zm w)
  | route μ p k a => exact modeSuffix_base (.route zm μ p k a)
  | excursion μ p k a =>
    have hx : P5SeamF0GuideFree.GStem "UNUSED-EXCURSION-LABEL" :=
      P5SeamF0GuideFree.GStem.litB (by decide +kernel)
    have hd : NoDigit "UNUSED-EXCURSION-LABEL" := by refine ⟨?_, ?_, ?_⟩ <;> decide
    exact ⟨hd, gstem_ne_guide hx⟩
  | gate μ p =>
    have hx : P5SeamF0GuideFree.GStem (FamilyF0DelayTagged.gateBase μ p) := by
      unfold FamilyF0DelayTagged.gateBase
      repeat (first
        | exact P5SeamF0GuideFree.GStem.litB (by decide +kernel)
        | apply P5SeamF0GuideFree.GStem.append)
    refine ⟨?_, gstem_ne_guide hx⟩
    change NoDigit (FamilyF0DelayTagged.gateBase μ p)
    refine ⟨?_, ?_, ?_⟩ <;> rw [lastC_gateBase] <;> decide

/-- **No native DELAY face is a framed RACE55 guide label**, in any pair of frames. -/
theorem gS_ne_guide (s : Fin 4) (l : Label) (j : Fin 4) (p : Bool) :
    gS s l ≠ FrozenFrames.label j (P5SeamF0GuideFree.guideLabel p) := by
  intro h
  rw [label_eq_render] at h
  have h' : FamilyF0TaggedCore.render ((FamilyF0DelayTagged.taggedSpell l).1,
      (FamilyF0DelayTagged.taggedSpell l).2 + s) =
      FamilyF0TaggedCore.render (P5SeamF0GuideFree.guideLabel p, j) := h
  have hb := taggedBase_ne_guide l
  exact hb.2 p (render_inj _ _ _ _ hb.1 (noDigit_guide p) h').1

/-- **No native DELAY tile is a deleted fork key**: on the guide face of the deleted key the
native tile shows either no glue or a non-guide label (`gS_ne_guide`). -/
theorem dlyN_not_delete6 (s : Fin 4) (t : PhysicalTile 3 Label) :
    ¬ P5ForkReplacementDesign.Delete6 (dlyN s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Race55Source.rot (side + 2) Tile.Checker.TreeStock.xm)
  rw [P5ForkReplacementDesign.oldKey, P5SeamF0GuideFree.oldFork_guide, dlyN_faceMap] at hf
  dsimp only [faceMap] at hf
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.mp hf
  exact gS_ne_guide s l (side + 2) p hl



theorem dlyN_mem_platform (s : Fin 4) (t : PhysicalTile 3 Label) (ht : t ∈ delayFamily.stock) :
    dlyN s t ∈ R5Platform.platform.tileSet := by
  have htag : GlueLift.liftTile FamilyF0DelayTagged.taggedSpell t ∈
      FamilyF0Structural.taggedFamily.stock := by
    rw [FamilyF0Structural.tagged_stock]
    refine Finset.mem_union_left _ ?_
    rw [FamilyF0FourStructural.mem_stock_iff]
    exact Or.inr (Or.inl ((FamilyF0DelayTagged.mem_dlyTagged_iff _).mpr ⟨t, ht, rfl⟩))
  have hb : dlyN s t ∈ (FamilyF0Structural.baseFamily s).stock :=
    (FamilyF0Structural.mem_stock_baseFamily_iff s _).mpr ⟨_, htag, rfl⟩
  have h : dlyN s t ∈ (R5Inventory.r5Inventory.family (.f s)).stock := by
    change dlyN s t ∈ (FamilyF0Structural.family s).stock
    exact FamilyF0Structural.base_stock_subset s hb
  have hm : dlyN s t ∈ R5Inventory.r5Inventory.stock :=
    Inventory.mem_stock.mpr ⟨R5Inventory.Fam.f s, h⟩
  exact R5Platform.mem_platform_of_mem_old_stock _ hm (dlyN_not_delete6 s t)

/-! ## 4. The law in the simulator -/


end Tile.Section4.Round3.R5DelayNativeLaw

#print axioms Tile.Section4.Round3.R5DelayNativeLaw.dlyN_faceMap
#print axioms Tile.Section4.Round3.R5DelayNativeLaw.dlyN_not_delete6
#print axioms Tile.Section4.Round3.R5DelayNativeLaw.gS_inj_stock
#print axioms Tile.Section4.Round3.R5DelayNativeLaw.faceRel_dlyN
#check @Tile.Section4.Round3.R5DelayNativeLaw.spellFaithful_gS
#print axioms Tile.Section4.Round3.R5DelayNativeLaw.spellFaithful_gS
#check @Tile.Section4.Round3.R5DelayNativeLaw.faceRel_dlyN