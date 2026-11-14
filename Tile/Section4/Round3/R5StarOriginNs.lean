/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFRootFree
import Tile.Section4.Round3.R5StarOriginZ10B
import Tile.Section4.Round3.R5StarRaceLabels

/-!
# Only the four ORIGIN families carry an ORIGIN-tagged label, in the whole U* stock

`FamilyOriginE` tags every native face of the probe/race and RET/CD′ products with the literal
`WRITER_ORIGIN_E:`; the seal and the four gates carry it on one face each.  This module shows
that **no other tile of U\*** (`DelayDepositRepairStock.starInventory.stock`) carries a label
in that namespace (`WNs`), on any face (`origin_owner`).

* **Catalogue families** (`foreign_free`).  The seventeen non-ORIGIN families of the v7g
  inventory: fourteen by their literal stem grammars (`OwnedFam*`, `P5TOwnForeign`;
  each stem separates from `WRITER_ORIGIN_E:` by a literal comparison), `.f` by the rooted walk
  `R5StarFRoot.f_free_of` (six coarse roots), `.q6e` by the structural source stems
  (`Q6ESourceLabels.family_stem`), `.z10b` by the first-character walk
  `R5StarOriginZ10B.z10b_wfree`.
* **U\* → U0** (`star_mem_U0`).  U\* = ((U0 \ D6) ∪ S6 \ E) ∪ N; an ORIGIN label has `W` at
  position 0 and `O` at position 7, so it is neither a fresh deposit label nor a seam fork
  label (`R5StarRaceLabels.N_foreign`, `seamFork_foreign`).

No `sorry`, `axiom` or `native_decide`; only literal stems are compared, no stock or generated
table is inspected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOriginNs

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamGroupA
open Tile.Section4.Round3.OwnedFamGroupB
open Tile.Section4.Round3.OwnedFamRet
open Tile.Section4.Round3.OwnedFamCbp
open Tile.Section4.Round3.P5TOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)
open DelayDepositRepairStock

/-- The ORIGIN tag. -/
abbrev W : List String := R5StarOriginZ10B.wHeads

/-- A label in the ORIGIN tag namespace. -/
abbrev WNs (l : String) : Prop := HeadIn W l

/-! ## 1. The catalogue families -/

private theorem gateStems_sep : ∀ p ∈ gateStems, Sep p W := by decide
private theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p W := by decide
private theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p W := by decide
private theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p W := by decide
private theorem fanStems_sep : ∀ p ∈ fanStems, Sep p W := by decide
private theorem fupStems_sep : ∀ p ∈ fupStems, Sep p W := by decide
private theorem legStems_sep : ∀ p ∈ legStems, Sep p W := by decide
private theorem stitchStems_sep : ∀ p ∈ stitchStems, Sep p W := by decide
private theorem retStems_sep : ∀ p ∈ retStems, Sep p W := by decide
private theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p W := by decide
private theorem seedStems_sep : ∀ p ∈ seedStems, Sep p W := by decide
private theorem drpStems_sep : ∀ p ∈ drpStems, Sep p W := by decide
private theorem q6dStems_sep : ∀ p ∈ q6dStems, Sep p W := by decide
private theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p W := by decide

/-- The six coarse F roots separate from the ORIGIN tag. -/
theorem fRoots_sep : ∀ p ∈ R5StarFRoot.fRoots, Sep p W := by decide

/-- The literal stems of the structural Q6E source separate from the ORIGIN tag. -/
theorem q6eStems_sep : ∀ p ∈ Q6ESourceLabels.stemsC, Sep (String.ofList p) W := by decide

/-- The four ORIGIN catalogue families. -/
def Origin : Fam → Prop
  | .originGate _ | .originProbeRace _ | .originRetCd _ | .originSeal _ => True
  | _ => False

theorem free_of_faceLabelsIn {F : Family String}
    (h : F.FaceLabelsIn (fun _ l => ¬ WNs l)) : Free WNs F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx
  exact h i d ℓ hℓ

/-- **The seventeen non-ORIGIN families carry no ORIGIN-tagged label**, every frame and side. -/
theorem foreign_free (k : Fam) (hk : ¬ Origin k) : Free WNs (Inv.family k) := by
  cases k with
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact free_of_stemGrammar (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact free_of_stemGrammar (cbp_grammar s) cbpStems_sep
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact free_of_stemGrammar (drp_grammar j) drpStems_sep
  | f j => exact R5StarFRoot.f_free_of fRoots_sep j
  | fan s => exact free_of_stemGrammar (fan_grammar s) fanStems_sep
  | fup s => exact free_of_stemGrammar (fup_grammar s) fupStems_sep
  | leg j => exact free_of_stemGrammar (leg_grammar j) legStems_sep
  | originGate j => exact (hk trivial).elim
  | originProbeRace j => exact (hk trivial).elim
  | originRetCd j => exact (hk trivial).elim
  | originSeal j => exact (hk trivial).elim
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) q6dStems_sep
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) stitchStems_sep
  | q6e j =>
    apply free_of_faceLabelsIn
    intro i e l h
    change (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e = some l at h
    obtain ⟨p, hp, rest, rfl⟩ := Q6ESourceLabels.family_stem j i e l h
    exact not_headIn_of_sep (q6eStems_sep p hp)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) race55Stems_sep
  | ret j => exact free_of_stemGrammar (ret_grammar j) retStems_sep
  | retSide s j => exact free_of_stemGrammar (retSide_grammar s j) strippedStems_sep
  | seed => exact free_of_stemGrammar seed_grammar seedStems_sep
  | z10b j => exact free_of_faceLabelsIn (R5StarOriginZ10B.z10b_wfree j)

/-! ## 2. From U* to U0 -/

section Star

attribute [local irreducible] R5Inventory.r5Inventory P5SeamRepair.r5InventorySeam
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] E N starInventory

theorem prefix_char {p l : String} (h : p.toList <+: l.toList) (n : Nat) (c : Char)
    (hc : p.toList[n]? = some c) : l.toList[n]? = some c := by
  obtain ⟨t, ht⟩ := h
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

/-- An ORIGIN label has `W` first and `O` at position 7. -/
theorem wNs_chars {l : String} (h : WNs l) :
    l.toList[0]? = some 'W' ∧ l.toList[7]? = some 'O' := by
  obtain ⟨p, hp, hpre⟩ := h
  simp only [W, R5StarOriginZ10B.wHeads, List.mem_singleton] at hp
  subst hp
  exact ⟨prefix_char hpre 0 'W' (by decide), prefix_char hpre 7 'O' (by decide)⟩

/-- An ORIGIN label is not a fresh-deposit or seam-fork label. -/
theorem not_foreignHead {l : String} (h : WNs l) : ¬ R5StarRaceLabels.ForeignHead l := by
  obtain ⟨h0, h7⟩ := wNs_chars h
  rintro (h' | h' | h' | ⟨h', -⟩)
  · rw [h0] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)

/-- **A U\* tile presenting an ORIGIN label is a U0 tile.** -/
theorem star_mem_U0 (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : WNs L) :
    B ∈ r5Inventory.stock := by
  have hseam := R5StarStarTransfer.star_fibre_subset_seam e L
    (fun u hu he => not_foreignHead hL (R5StarRaceLabels.N_foreign u hu e L he))
    (Inventory.mem_fibre.mpr ⟨hB, hBe⟩)
  obtain ⟨hs, hface⟩ := Inventory.mem_fibre.mp hseam
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff B).mp hs with ⟨h0, -⟩ | ⟨j, p, -, rfl⟩
  · exact h0
  · exfalso
    have hl := R5StarRaceLabels.seamFork_foreign j p e L (by rw [hface]; simp)
    obtain ⟨-, h7⟩ := wNs_chars hL
    rcases hl with h | h | ⟨h, -⟩ <;> rw [h7] at h <;> exact absurd (Option.some.inj h) (by decide)

end Star

/-! ## 3. The owners -/

attribute [local irreducible] E N starInventory Inventory.stock

/-- **Every U\* tile presenting an ORIGIN label, on any face, is an ORIGIN tile**: a probe/race
or RET/CD′ tile of some frame, the seal of some frame, or the gate of some frame. -/
theorem origin_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : WNs L) :
    ∃ j : Fin 4, B ∈ (FamilyOriginE.probeRace j).stock ∨ B ∈ (FamilyOriginE.retCd j).stock ∨
      B = FamilyOriginE.rotate j FamilyOriginE.seal0 ∨ B = FamilyOriginE.gateTile j := by
  obtain ⟨k, i, rfl⟩ := Inventory.mem_stock_iff_gen.mp (star_mem_U0 _ hB e L hBe hL)
  have hk := Family.gen_mem_stock _ i
  by_cases ho : Origin k
  · cases k with
    | originGate j =>
      refine ⟨j, Or.inr (Or.inr (Or.inr ?_))⟩
      change _ ∈ (FamilyOriginE.gate j).stock at hk
      simpa [FamilyOriginE.gate, Family.stock_ofList] using hk
    | originProbeRace j => exact ⟨j, Or.inl hk⟩
    | originRetCd j => exact ⟨j, Or.inr (Or.inl hk)⟩
    | originSeal j =>
      refine ⟨j, Or.inr (Or.inr (Or.inl ?_))⟩
      change _ ∈ (FamilyOriginE.sealFamily j).stock at hk
      simpa [FamilyOriginE.sealFamily, Family.stock_ofList] using hk
    | _ => exact ho.elim
  · exact (foreign_free k ho _ hk e L hBe hL).elim

end Tile.Section4.Round3.R5StarOriginNs

#print axioms Tile.Section4.Round3.R5StarOriginNs.foreign_free
#print axioms Tile.Section4.Round3.R5StarOriginNs.star_mem_U0
#print axioms Tile.Section4.Round3.R5StarOriginNs.origin_owner
