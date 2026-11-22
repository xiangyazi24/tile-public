/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FRootFree
import Tile.Construction.Origin.FrameZero
import Tile.Construction.Race.Labels

/-!
# Only the four ORIGIN families carry an ORIGIN-tagged label, in the whole U* stock

`Tile.Construction.Family.OriginE` tags every native face of the probe/race and RET/CD′ products
with the literal `WRITER_ORIGIN_E:`; the seal and the four gates carry it on one face each.  This
module shows that **no other tile of U\***
(`Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock`) carries a label in that
namespace (`WNs`), on any face (`origin_owner`).

* **Catalogue families** (`foreign_free`).  The seventeen non-ORIGIN families of the v7g
  inventory: fourteen by their literal stem grammars (`OwnedFam*`,
  `Tile.Construction.Family.ProbeTailOwnForeign`; each stem separates from `WRITER_ORIGIN_E:` by a
  literal comparison), `.f` by the rooted walk `Tile.Construction.Family.FRoot.f_free_of` (six
  coarse roots), `.q6e` by the structural source stems
  (`Tile.Construction.Prefix.EvenSourceLabels.family_stem`), `.z10b` by the first-character walk
  `Tile.Construction.Origin.FrameZero.z10b_wfree`.
* **U\* → U0** (`star_mem_U0`).  U\* = ((U0 \ D6) ∪ S6 \ E) ∪ N; an ORIGIN label has `W` at
  position 0 and `O` at position 7, so it is neither a fresh deposit label nor a seam fork
  label (`Tile.Construction.Race.Labels.N_foreign`, `seamFork_foreign`).

No `sorry`, `axiom` or `native_decide`; only literal stems are compared, no stock or generated
table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Origin.Ns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA
open Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet
open Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)
open Tile.Construction.Passes.Delay.DepositRepairStock

/-- The ORIGIN tag. -/
abbrev W : List String := Tile.Construction.Origin.FrameZero.wHeads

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
theorem fRoots_sep : ∀ p ∈ Tile.Construction.Family.FRoot.fRoots, Sep p W := by decide

/-- The literal stems of the structural Q6E source separate from the ORIGIN tag. -/
theorem q6eStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    Sep (String.ofList p) W := by decide

/-- The four ORIGIN catalogue families. -/
def Origin : Fam → Prop
  | .originGate _ | .originProbeRace _ | .originRetCd _ | .originSeal _ => True
  | _ => False

theorem free_of_faceLabelsIn {F : Tile.Construction.Family.Family String}
    (h : F.FaceLabelsIn (fun _ l => ¬ WNs l)) : Free WNs F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

/-- **The seventeen non-ORIGIN families carry no ORIGIN-tagged label**, every frame and side. -/
theorem foreign_free (k : Fam) (hk : ¬ Origin k) : Free WNs (Inv.family k) := by
  cases k with
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact free_of_stemGrammar (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact free_of_stemGrammar (cbp_grammar s) cbpStems_sep
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact free_of_stemGrammar (drp_grammar j) drpStems_sep
  | f j => exact Tile.Construction.Family.FRoot.f_free_of fRoots_sep j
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
    change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
    obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
    exact not_headIn_of_sep (q6eStems_sep p hp)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) race55Stems_sep
  | ret j => exact free_of_stemGrammar (ret_grammar j) retStems_sep
  | retSide s j => exact free_of_stemGrammar (retSide_grammar s j) strippedStems_sep
  | seed => exact free_of_stemGrammar seed_grammar seedStems_sep
  | z10b j => exact free_of_faceLabelsIn (Tile.Construction.Origin.FrameZero.z10b_wfree j)

/-! ## 2. From U* to U0 -/

section Star

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

theorem prefix_char {p l : String} (h : p.toList <+: l.toList) (n : Nat) (c : Char)
    (hc : p.toList[n]? = some c) : l.toList[n]? = some c := by
  obtain ⟨t, ht⟩ := h
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

/-- An ORIGIN label has `W` first and `O` at position 7. -/
theorem wNs_chars {l : String} (h : WNs l) :
    l.toList[0]? = some 'W' ∧ l.toList[7]? = some 'O' := by
  obtain ⟨p, hp, hpre⟩ := h
  simp only [W, Tile.Construction.Origin.FrameZero.wHeads, List.mem_singleton] at hp
  subst hp
  exact ⟨prefix_char hpre 0 'W' (by decide), prefix_char hpre 7 'O' (by decide)⟩

/-- An ORIGIN label is not a fresh-deposit or seam-fork label. -/
theorem not_foreignHead {l : String} (h : WNs l) : ¬ Tile.Construction.Race.Labels.ForeignHead
    l := by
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
  have hseam := Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam e L
    (fun u hu he => not_foreignHead hL (Tile.Construction.Race.Labels.N_foreign u hu e L he))
    (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hB, hBe⟩)
  obtain ⟨hs, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hseam
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff B).mp hs with
      ⟨h0, -⟩ | ⟨j, p, -, rfl⟩
  · exact h0
  · exfalso
    have hl := Tile.Construction.Race.Labels.seamFork_foreign j p e L (by rw [hface]; simp)
    obtain ⟨-, h7⟩ := wNs_chars hL
    rcases hl with h | h | ⟨h, -⟩ <;> rw [h7] at h <;> exact absurd (Option.some.inj h) (by decide)

end Star

/-! ## 3. The owners -/

attribute [local irreducible] E N starInventory Tile.Construction.Family.Inventory.stock

/-- **Every U\* tile presenting an ORIGIN label, on any face, is an ORIGIN tile**: a probe/race
or RET/CD′ tile of some frame, the seal of some frame, or the gate of some frame. -/
theorem origin_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : WNs L) :
    ∃ j : Fin 4, B ∈ (Tile.Construction.Family.OriginE.probeRace j).stock ∨ B ∈
        (Tile.Construction.Family.OriginE.retCd j).stock ∨
      B = Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 ∨ B =
          Tile.Construction.Family.OriginE.gateTile j := by
  obtain ⟨k, i, rfl⟩ := Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp
      (star_mem_U0 _ hB e L hBe hL)
  have hk := Tile.Construction.Family.Family.gen_mem_stock _ i
  by_cases ho : Origin k
  · cases k with
    | originGate j =>
      refine ⟨j, Or.inr (Or.inr (Or.inr ?_))⟩
      change _ ∈ (Tile.Construction.Family.OriginE.gate j).stock at hk
      simpa [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList]
          using hk
    | originProbeRace j => exact ⟨j, Or.inl hk⟩
    | originRetCd j => exact ⟨j, Or.inr (Or.inl hk)⟩
    | originSeal j =>
      refine ⟨j, Or.inr (Or.inr (Or.inl ?_))⟩
      change _ ∈ (Tile.Construction.Family.OriginE.sealFamily j).stock at hk
      simpa [Tile.Construction.Family.OriginE.sealFamily,
          Tile.Construction.Family.Family.stock_ofList] using hk
    | _ => exact ho.elim
  · exact (foreign_free k ho _ hk e L hBe hL).elim

end Tile.Construction.Origin.Ns

#print axioms Tile.Construction.Origin.Ns.foreign_free
#print axioms Tile.Construction.Origin.Ns.star_mem_U0
#print axioms Tile.Construction.Origin.Ns.origin_owner
